import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s36329 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 107762877497400) (lf 57349)) (node (lf 106113677910161) (lf 116557896908816) (lf 106113677910161) (lf 106113677910161)) (node (lf 69823350956091) (lf 1144024264971190318) (lf 69823350956091) (lf 69823350956091)) (node (lf 1925349) (lf 1062924286098341896) (lf 1925349) (lf 1925349))) (node (node (lf 110511187370119) (lf 3162479) (lf 8560136017098110894116) (lf 110511187370119)) (node (lf 97318121824421) (lf 123155503644696) (lf 97318121824421) (lf 97318121824421)) (node (lf 13490512007) (lf 123158187999296) (lf 13490512007) (lf 13490512007)) (node (lf 1117020816129425608) (lf 8707628891700623392780) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 44533509398541) (lf 1144021518340046878) (lf 8707709972986590625834) (lf 44533509398541)) (node (lf 61027123585063) (lf 756691601904173086) (lf 61027123585063) (lf 61027123585063)) (node (lf 113813078204559) (lf 129756533358700) (lf 113813078204559) (lf 113813078204559)) (node (lf 1117027414004498644) (lf 7010564466812788293646) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10268893319) (lf 16644333688) (lf 1062953972912341048) (lf 10268893319)) (node (lf 65424767508519) (lf 9371810772940340330536) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288981) (lf 134155384815672) (lf 6510288981) (lf 6510288981)) (node (lf 8523817025) (lf 1071938082557067284) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 1597587) (lf 3178821) (lf 1062977066146562152) (lf 1597587)) (node (lf 417827) (lf 1143997876691763224) (lf 417827) (lf 417827)) (node (lf 69823216607263) (lf 12214288438) (lf 69823216607263) (lf 69823216607263)) (node (lf 7047258181) (lf 720657313635139596) (lf 7047258181) (lf 7047258181))) (node (node (lf 2885787659) (lf 3473791) (lf 8781415882289246978086) (lf 2885787659)) (node (lf 1400875) (lf 864783491727163420) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 136353669906516) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846250155) (lf 9002812825677532119052) (lf 16846250155) (lf 16846250155))) (node (node (lf 114910844559503) (lf 10939220014) (lf 855780690384846896) (lf 114910844559503)) (node (lf 11215841098488869093392) (lf 86865311285278) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709085573321) (lf 1062965521542905892) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577781943) (lf 765699907515662356) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520954929301) (lf 756683904920027152) (lf 8707746011679214305340) (lf 88520954929301)) (node (lf 1107986125593821334) (lf 376876) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101272217) (lf 720654014831771656) (lf 15101272217) (lf 15101272217)) (node (lf 3293455) (lf 801730904363253796) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221601413) (lf 3375445) (lf 7674611236765148987428) (lf 13221601413)) (node (lf 88858040197222780681601030) (lf 83566776385560) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115691421857) (lf 136351656640566) (lf 106115691421857) (lf 106115691421857)) (node (lf 15369543845) (lf 846764700271607820) (lf 15369543845) (lf 15369543845))) (node (node (lf 24740957921293) (lf 954870333587488792) (lf 8560136018197622521894) (lf 24740957921293)) (node (lf 33538124898317) (lf 113254932529180) (lf 33538124898317) (lf 33538124898317)) (node (lf 1925323) (lf 1004399483322499084) (lf 1925323) (lf 1925323)) (node (lf 13503584176538450182190) (lf 8781713105571002810380) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 7674638256168252833928) (lf 1008906383028650038) (lf 8707746005082144538672) (lf 7674638256168252833928)) (node (lf 133052920774802) (lf 109961766567966) (lf 133052920774802) (lf 133052920774802)) (node (lf 102762974726248130400632900) (lf 116009885696042) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1121531563521933528) (lf 7010501419716539875348) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1946378251) (lf 8264898028930557345808) (lf 1946378251) (lf 1946378251)) (node (lf 8120639529) (lf 1144024264971190316) (lf 8120639529) (lf 8120639529)) (node (lf 1826971) (lf 1062937482117349384) (lf 1826971) (lf 1826971)) (node (lf 3473693) (lf 882796797167697958) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 6936777502612443775012) (lf 11208417415)) (node (lf 31339370061863) (lf 9150404799263056248856) (lf 31339370061863) (lf 31339370061863)) (node (lf 46734143692805) (lf 1008922871206674490) (lf 46734143692805) (lf 46734143692805)) (node (lf 9076870068535266164902) (lf 8560027917512914272268) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113810124955783) (lf 109964249595932) (lf 7010564482205951082538) (lf 113810124955783)) (node (lf 26941189349415) (lf 136347495383068) (lf 26941189349415) (lf 26941189349415)) (node (lf 129755929673868) (lf 1004407180038225934) (lf 129755929673868) (lf 129755929673868)) (node (lf 16577880243) (lf 6272631653468280750094) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108257235091) (lf 136352529055802) (lf 9002857882564526833714) (lf 117108257235091)) (node (lf 7852204069) (lf 954855485616799784) (lf 7852204069) (lf 7852204069)) (node (lf 1777875) (lf 1044957720908464176) (lf 1777875) (lf 1777875)) (node (lf 16779215036) (lf 792714902036152340) (lf 16779215036) (lf 16779215036))) (node (node (lf 10551960982613777367054) (lf 819734300911386640) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1548349) (lf 1008906378532012078) (lf 1548349) (lf 1548349)) (node (lf 1827023) (lf 6567806576947399835656) (lf 1827023) (lf 1827023)) (node (lf 3162411) (lf 801737501433020464) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 882808891795603516) (lf 1138821)) (node (lf 123705863905425) (lf 136349106503696) (lf 123705863905425) (lf 123705863905425)) (node (lf 35738356146207) (lf 1008922871206674478) (lf 35738356146207) (lf 35738356146207)) (node (lf 1925351) (lf 7674692286165279014920) (lf 1925351) (lf 1925351))) (node (node (lf 92919001325701) (lf 3195253) (lf 8707718976887310499876) (lf 92919001325701)) (node (lf 128104984289447) (lf 9372062965723380514840) (lf 128104984289447) (lf 128104984289447)) (node (lf 8486430125394151096454) (lf 116561655005256) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020815994978472) (lf 792710503989641228) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 10035389090457605750796) (lf 11275624488) (lf 9002866885365735079978) (lf 10035389090457605750796)) (node (lf 1450033) (lf 8264898036627138740254) (lf 1450033) (lf 1450033)) (node (lf 8191291231262545068174) (lf 950356289404665892) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7986896951) (lf 846754799298215950) (lf 7986896951) (lf 7986896951))) (node (node (lf 10671546503) (lf 684626310076760080) (lf 1071971067906097208) (lf 10671546503)) (node (lf 93694038668630720082395158) (lf 116559507521576) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510288969) (lf 1062972120357503038) (lf 6510288969) (lf 6510288969)) (node (lf 3162371) (lf 8707709960891962720276) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 6494001601647080685604) (lf 1409359877)) (node (lf 1466531) (lf 711652307900809240) (lf 1466531) (lf 1466531)) (node (lf 140200551833759) (lf 105565330604086) (lf 140200551833759) (lf 140200551833759)) (node (lf 7315693605) (lf 6567707499954620760076) (lf 7315693605) (lf 7315693605))) (node (node (lf 10403029131) (lf 734170311808974864) (lf 8560081975002093977638) (lf 10403029131)) (node (lf 11476942986) (lf 1116985074618007580) (lf 11476942986) (lf 11476942986)) (node (lf 128107668971721) (lf 139653010145376) (lf 128107668971721) (lf 128107668971721)) (node (lf 200118431989860) (lf 1062926485121597452) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 97317584773261) (lf 113260637044782) (lf 1071953475719856176) (lf 97317584773261)) (node (lf 106114751733905) (lf 819741997492781086) (lf 106114751733905) (lf 106114751733905)) (node (lf 14027399313) (lf 1098994318561935396) (lf 14027399313) (lf 14027399313)) (node (lf 8121147449) (lf 846764700808478740) (lf 8121147449) (lf 8121147449))) (node (node (lf 119307817394325) (lf 1008885487810871312) (lf 8781587031169715273788) (lf 119307817394325)) (node (lf 3825655849) (lf 1008906378532012076) (lf 3825655849) (lf 3825655849)) (node (lf 761939) (lf 6272559592575707807752) (lf 761939) (lf 761939)) (node (lf 3457297) (lf 882795697656070180) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7231862348606289805445) (lf 3490133) (lf 9002776810074652622884) (lf 7231862348606289805445)) (node (lf 127005875314855) (lf 1116976278525018136) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115624304816) (lf 1008911876090232890) (lf 106115624304816) (lf 106115624304816)) (node (lf 7449927751) (lf 1062937482385784844) (lf 7449927751) (lf 7449927751))) (node (node (lf 1171471) (lf 13087473688) (lf 8560226090190170095654) (lf 1171471)) (node (lf 26941055082509) (lf 136347495284764) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027415749) (lf 1004406080392364044) (lf 14027415749) (lf 14027415749)) (node (lf 140203773485263) (lf 6272559595874242691086) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10134659219) (lf 12214362166) (lf 8781713125362212110384) (lf 10134659219)) (node (lf 3825623061) (lf 9371900839435329765406) (lf 3825623061) (lf 3825623061)) (node (lf 134704470204565) (lf 1071979318270083114) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523833403) (lf 8781388850795878055956) (lf 8523833403) (lf 8523833403))) (node (node (lf 10671579275) (lf 819734300642869264) (lf 10671579275) (lf 10671579275)) (node (lf 94300641436780481776779288) (lf 1008922871206674476) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 2056395) (lf 6493992579054663139336) (lf 2056395) (lf 2056395)) (node (lf 3408159) (lf 1098969579281874982) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40133852274697) (lf 3490145) (lf 8781451909986754379812) (lf 40133852274697)) (node (lf 57728185999399) (lf 10201022488) (lf 57728185999399) (lf 57728185999399)) (node (lf 11953940565910645915652) (lf 15033172026) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196222757368004648) (lf 6494001588452941152268) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 927828394321764490) (lf 286748) (lf 8781451913285289263146) (lf 927828394321764490)) (node (lf 26941189316623) (lf 1116998268757737500) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028331806735) (lf 116009215361044) (lf 61028331806735) (lf 61028331806735)) (node (lf 66528306159701) (lf 8781388847497343172622) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 116558434312338) (lf 12885450816) (lf 9002866889763781591090) (lf 116558434312338)) (node (lf 7852236821) (lf 1144006672784932904) (lf 7852236821) (lf 7852236821)) (node (lf 1777815) (lf 1099000916437008432) (lf 1777815) (lf 1777815)) (node (lf 8523800687) (lf 9002803822876323872788) (lf 8523800687) (lf 8523800687))) (node (node (lf 105014166282391) (lf 9371765723749927010320) (lf 105014166282391) (lf 105014166282391)) (node (lf 4094124077) (lf 109955995090990) (lf 4094124077) (lf 4094124077)) (node (lf 12986944728738600517712) (lf 792708304966385672) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457325) (lf 936845490254381104) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 1071960076145508412) (lf 1138823)) (node (lf 1008894837821472912) (lf 756688302966538264) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 34638576148511) (lf 15033172014) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990891) (lf 8781505937789120135176) (lf 1990891) (lf 1990891))) (node (node (lf 110512261243017) (lf 3187075) (lf 9003056033251550101540) (lf 110512261243017)) (node (lf 128104447385737) (lf 819741997224149020) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120437257) (lf 9372062992111659581512) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960491) (lf 8560081960708442816524) (lf 7449960491) (lf 7449960491))) (node (node (lf 88520417992845) (lf 10939220012) (lf 9003074050948594499626) (lf 88520417992845)) (node (lf 35737416622121) (lf 86864505962526) (lf 35737416622121) (lf 35737416622121)) (node (lf 1712209) (lf 116009483042852) (lf 1712209) (lf 1712209)) (node (lf 16712130803) (lf 7674692289463813898254) (lf 16712130803) (lf 16712130803))) (node (node (lf 31337759301641) (lf 6715299469142098378768) (lf 1099009158747635768) (lf 31337759301641)) (node (lf 105015642841255) (lf 9150593959243499175976) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973286937) (lf 1099009165928333422) (lf 5973286937) (lf 5973286937)) (node (lf 3293443) (lf 9002866873271107174420) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3424585) (lf 8560036937906308562980) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 9371657641756916432920) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139650863194270) (lf 9150512902146787754038) (lf 139650863194270) (lf 139650863194270)) (node (lf 16443580645) (lf 8707529812508821061644) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476787339) (lf 107212047745040) (lf 7674647266661679644710) (lf 11476787339)) (node (lf 128654337392778) (lf 3892674588) (lf 128654337392778) (lf 128654337392778)) (node (lf 8560226109437932765320) (lf 1004392885984198664) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 200118431940652) (lf 7674692288364302270476) (lf 200118431940652) (lf 200118431940652))) (node (node (lf 114909770817673) (lf 123156241842222) (lf 7674692308155511570480) (lf 114909770817673)) (node (lf 105564995911824) (lf 954849988058759198) (lf 105564995911824) (lf 105564995911824)) (node (lf 696403) (lf 122606687027238) (lf 696403) (lf 696403)) (node (lf 66528306077753) (lf 1062937482922655764) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7969714099905612644488) (lf 711647909048991760) (lf 9003074060844199149628) (lf 7969714099905612644488)) (node (lf 66524816023607) (lf 109955995090988) (lf 66524816023607) (lf 66524816023607)) (node (lf 680011) (lf 747685508200841224) (lf 680011) (lf 680011)) (node (lf 3408153) (lf 1071946882005975076) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4765048839) (lf 3473751) (lf 7010555471708161441828) (lf 4765048839)) (node (lf 1035920284480454790) (lf 954846689523777560) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 106115489988768) (lf 1008916274136809530) (lf 106115489988768) (lf 106115489988768)) (node (lf 16577798375) (lf 6272631652368769122316) (lf 16577798375) (lf 16577798375))) (node (node (lf 43433863667727) (lf 107213658325020) (lf 6936768498711723900970) (lf 43433863667727)) (node (lf 59926672416781) (lf 1008906378532012060) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906463885) (lf 1098994316951322636) (lf 15906463885) (lf 15906463885)) (node (lf 131407344877774) (lf 765699907113009166) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 12013723795) (lf 1144014371850010678) (lf 936846584397103154) (lf 12013723795)) (node (lf 7852236851) (lf 136350046027806) (lf 7852236851) (lf 7852236851)) (node (lf 9002984002601856041108) (lf 116010288349232) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056427) (lf 6494019607249497178132) (lf 2056427) (lf 2056427))) (node (node (lf 10478164998020038606868) (lf 1116971880478507024) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 34638576115755) (lf 1117015860944044076) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321749) (lf 8707601867903835865096) (lf 6510321749) (lf 6510321749)) (node (lf 3522847) (lf 846770199171924010) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79791760533807327459983364) (lf 3309923) (lf 936838887815708708) (lf 79791760533807327459983364)) (node (lf 57727649128485) (lf 9150449835259330035736) (lf 57727649128485) (lf 57727649128485)) (node (lf 117111478853765) (lf 17046683706) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282196222757233557544) (lf 6494019602851450667020) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 9346855575561) (lf 139651063988252) (lf 1044928579018096682) (lf 9346855575561)) (node (lf 61026184060943) (lf 13825064988) (lf 61026184060943) (lf 61026184060943)) (node (lf 100948774286038799349235726) (lf 1004392886789505044) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13724918087124272316500) (lf 6936741461720796839950) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1237015) (lf 1144024269602144328) (lf 855787287454646328) (lf 1237015)) (node (lf 11363716799950563344404) (lf 9371765736944066543656) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 1827015) (lf 1062965522482430002) (lf 1827015) (lf 1827015)) (node (lf 140204578824383) (lf 7674647256766074994708) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8191075032088930599054) (lf 1116971880478621712) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362575901) (lf 475182) (lf 4362575901) (lf 4362575901)) (node (lf 123709958062240) (lf 8707655911099364409352) (lf 123709958062240) (lf 123709958062240)) (node (lf 3211569) (lf 97867272749106) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204363) (lf 3408193) (lf 936856485370658884) (lf 1204363)) (node (lf 1008911880453030032) (lf 83566776254488) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 69823216705567) (lf 17046683694) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990819) (lf 6272532573176966791180) (lf 1990819) (lf 1990819))) (node (node (lf 7379454317793297612932) (lf 3359103) (lf 6567806593440074252326) (lf 7379454317793297612932)) (node (lf 8560081976655523119240) (lf 10603446300) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135754527527676485877768) (lf 136353267253326) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906726059) (lf 801717703244398604) (lf 15906726059) (lf 15906726059))) (node (node (lf 97316511015049) (lf 136352529055788) (lf 8707664940288851722288) (lf 97316511015049)) (node (lf 26941055115281) (lf 10603560990) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750363153) (lf 950363985986175012) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114783987) (lf 8781505941087655018510) (lf 17114783987) (lf 17114783987))) (node (node (lf 10330573028832560988180) (lf 83572547584016) (lf 8781505966376422457404) (lf 10330573028832560988180)) (node (lf 135802505322663) (lf 9372062974519473537064) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885013) (lf 6493884492663606050824) (lf 16711885013) (lf 16711885013)) (node (lf 3178761) (lf 9003083046053221351444) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074084997) (lf 3408207) (lf 6567806592340562624548) (lf 11074084997)) (node (lf 1026913085091496068) (lf 92369177608216) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 4362575929) (lf 9371900852629469298742) (lf 4362575929) (lf 4362575929)) (node (lf 15906676933) (lf 765699906978791436) (lf 15906676933) (lf 15906676933))) (node (node (lf 7453250302387237781643) (lf 878288798956634136) (lf 1062940778772758566) (lf 7453250302387237781643)) (node (lf 59926672416811) (lf 139646432804892) (lf 59926672416811) (lf 59926672416811)) (node (lf 1663051) (lf 1044957718224109576) (lf 1663051) (lf 1663051)) (node (lf 61030076637231) (lf 8560145011103226118156) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 7674566190327676371080) (lf 136350381572142) (lf 9002857881465015205936) (lf 7674566190327676371080)) (node (lf 32439284424723) (lf 1144001175226892318) (lf 32439284424723) (lf 32439284424723)) (node (lf 1990867) (lf 1044957720237375526) (lf 1990867) (lf 1990867)) (node (lf 136905641238745) (lf 6493992585651732906004) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 972865490711117960) (lf 86871082516496) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4362543145) (lf 139646432919596) (lf 4362543145) (lf 4362543145)) (node (lf 1007643) (lf 846764700003172360) (lf 1007643) (lf 1007643)) (node (lf 3522841) (lf 801732003874881574) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355786375) (lf 3440987) (lf 8707655926492527198244) (lf 13355786375)) (node (lf 26940786663461) (lf 1143997876691910680) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630403) (lf 954876376337989690) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 6936714439023520940044) (lf 16040911047) (lf 16040911047))) (node (node (lf 87420906365063) (lf 107214597963804) (lf 8707655929791062081578) (lf 87420906365063)) (node (lf 59927477723149) (lf 105557411708956) (lf 59927477723149) (lf 59927477723149)) (node (lf 15906414733) (lf 1004396184921784334) (lf 15906414733) (lf 15906414733)) (node (lf 1990771) (lf 882793497424855054) (lf 1990771) (lf 1990771))) (node (node (lf 1946361877) (lf 1335354) (lf 1098976173398360114) (lf 1946361877)) (node (lf 4094107685) (lf 819747494782418984) (lf 4094107685) (lf 4094107685)) (node (lf 729111) (lf 846773493344731184) (lf 729111) (lf 729111)) (node (lf 16846332093) (lf 7010528441314304147476) (lf 16846332093) (lf 16846332093))) (node (node (lf 1302559) (lf 1008885487811018768) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550665754) (lf 100059450884142) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 6936723444023752441864) (lf 778319) (lf 778319)) (node (lf 3227943) (lf 1044928582776586282) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79791760605869320014209028) (lf 3309929) (lf 1098968476816965668) (lf 79791760605869320014209028)) (node (lf 31339370061833) (lf 113259898847256) (lf 31339370061833) (lf 31339370061833)) (node (lf 1630279) (lf 113262583201856) (lf 1630279) (lf 1630279)) (node (lf 136904835899593) (lf 7010528436916257636364) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 44531361898505) (lf 89620801339422) (lf 7010609518202224869418) (lf 44531361898505)) (node (lf 34637770743823) (lf 1117015860944044060) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912858300559) (lf 122606553661476) (lf 114912858300559) (lf 114912858300559)) (node (lf 16712114405) (lf 8707655914397899292686) (lf 16712114405) (lf 16712114405))) (node (node (lf 3691192343) (lf 1144030866671910996) (lf 1062952873400696888) (lf 3691192343)) (node (lf 31339772796967) (lf 1144006672785031208) (lf 31339772796967) (lf 31339772796967)) (node (lf 1630359) (lf 116011093688376) (lf 1630359) (lf 1630359)) (node (lf 1148555359906676926) (lf 855765297222058004) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 8191210140077751713934) (lf 9150449830861283524624) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564735) (lf 12885426222) (lf 1564735) (lf 1564735)) (node (lf 876645) (lf 7674647250169005228040) (lf 876645) (lf 876645)) (node (lf 3506485) (lf 1062947379332612146) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 90119) (lf 3506487) (lf 127554087092280) (lf 90119)) (node (lf 123705863954577) (lf 123154966773776) (lf 123705863954577) (lf 123705863954577)) (node (lf 35738356211759) (lf 954876376337989678) (lf 35738356211759) (lf 35738356211759)) (node (lf 1990885) (lf 1098953083654176776) (lf 1990885) (lf 1990885))) (node (node (lf 84122371432581) (lf 3285391) (lf 8707709969688055742500) (lf 84122371432581)) (node (lf 92919941079177) (lf 9371954879332323426328) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503843527) (lf 136352327729216) (lf 15503843527) (lf 15503843527)) (node (lf 1117020816129425576) (lf 8781415867995595816972) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 44533509398537) (lf 92369915854888) (lf 8781496949281563050026) (lf 44533509398537)) (node (lf 61026049777679) (lf 6715371534432717832222) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532717199) (lf 1004393987374891044) (lf 131405532717199) (lf 131405532717199)) (node (lf 2023543) (lf 8560090969007209201678) (lf 2023543) (lf 2023543))) (node (node (lf 12282175639) (lf 16644595832) (lf 1098982770468175928) (lf 12282175639)) (node (lf 34638307680295) (lf 109962437656616) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973385289) (lf 1062965523153518652) (lf 5973385289) (lf 5973385289)) (node (lf 8523620417) (lf 1098959680723943444) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 1099005863165591656) (lf 7158066364012550996100)) (node (lf 1351843) (lf 6198817661073102192664) (lf 1351843) (lf 1351843)) (node (lf 106115691372703) (lf 1116992771199549494) (lf 106115691372703) (lf 106115691372703)) (node (lf 7047258149) (lf 6051198665889813790732) (lf 7047258149) (lf 7047258149))) (node (node (lf 1812062219) (lf 3506559) (lf 792724797640802342) (lf 1812062219)) (node (lf 32438747504683) (lf 954855485616750620) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107132035269) (lf 139652204838996) (lf 128107132035269) (lf 128107132035269)) (node (lf 15772246187) (lf 846753699786588172) (lf 15772246187) (lf 15772246187))) (node (node (lf 88520417976457) (lf 13086703662) (lf 936845484885475376) (lf 88520417976457)) (node (lf 11215908654132681342992) (lf 1008893184392413214) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 114912858284177) (lf 1062972118612672548) (lf 114912858284177) (lf 114912858284177)) (node (lf 9372063017957968363702) (lf 792721505279934484) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 84122774184073) (lf 819734300642738192) (lf 8781532987974186729532) (lf 84122774184073)) (node (lf 1107989974220062870) (lf 136347495284780) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711885001) (lf 6936615357632695353352) (lf 16711885001) (lf 16711885001)) (node (lf 3375377) (lf 90170691354660) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074183301) (lf 3391829) (lf 8560054952304818077732) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 954846689523761176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115691323553) (lf 139650191573046) (lf 106115691323553) (lf 106115691323553)) (node (lf 7449944167) (lf 855771899526365196) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731940491) (lf 1008895936929988632) (lf 8707709970787567370278) (lf 9731940491)) (node (lf 59927477723179) (lf 116553870065692) (lf 59927477723179) (lf 59927477723179)) (node (lf 1663115) (lf 116007872430092) (lf 1663115) (lf 1663115)) (node (lf 13503516619794991923246) (lf 9003074034455920082956) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1204243) (lf 1008913531129298998) (lf 8560226095687728234544) (lf 1204243)) (node (lf 1089971177395601554) (lf 113260301500446) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762089264516544363790356) (lf 122606955462698) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905708339416) (lf 7231862348601457147924) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 3959660571) (lf 92368640737296) (lf 3959660571) (lf 3959660571)) (node (lf 8120639513) (lf 1008919572671741996) (lf 8120639513) (lf 8120639513)) (node (lf 1728715) (lf 1098966279136378888) (lf 1728715) (lf 1728715)) (node (lf 3490077) (lf 1044926383753330726) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 7010564478907416199204) (lf 13356032135)) (node (lf 26940786663433) (lf 9371765728147973521432) (lf 26940786663433) (lf 26940786663433)) (node (lf 11953940565910847266882) (lf 14227767354) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1908841) (lf 8707601870102859120652) (lf 1908841) (lf 1908841))) (node (node (lf 711647915559436422) (lf 116559171977244) (lf 7231925411090868355114) (lf 711647915559436422)) (node (lf 34637904994347) (lf 139646432919580) (lf 34637904994347) (lf 34637904994347)) (node (lf 129756332327052) (lf 1004417075643023374) (lf 129756332327052) (lf 129756332327052)) (node (lf 16846315699) (lf 6493992582353198022670) (lf 16846315699) (lf 16846315699))) (node (node (lf 117108257235077) (lf 139646432919587) (lf 7231979458684443410482) (lf 117108257235077)) (node (lf 7852204053) (lf 1008898681950552104) (lf 7852204053) (lf 7852204053)) (node (lf 1827033) (lf 1062972119417978928) (lf 1827033) (lf 1827033)) (node (lf 16779149500) (lf 6936768486617095995412) (lf 16779149500) (lf 16779149500))) (node (node (lf 86441664369572064459407374) (lf 7084369458605781860368) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575931) (lf 12214255662) (lf 4362575931) (lf 4362575931)) (node (lf 2089183) (lf 6936741458422261956616) (lf 2089183) (lf 2089183)) (node (lf 3195179) (lf 96767761121328) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 936852087324147772) (lf 1204357)) (node (lf 123708011454617) (lf 139647641436176) (lf 123708011454617) (lf 123708011454617)) (node (lf 69823350956079) (lf 14227767342) (lf 69823350956079) (lf 69823350956079)) (node (lf 1990887) (lf 8560136001704948105224) (lf 1990887) (lf 1990887))) (node (node (lf 92919001391241) (lf 3211639) (lf 9002866882067200196644) (lf 92919001391241)) (node (lf 128104447402121) (lf 756691601501437980) (lf 128104447402121) (lf 128104447402121)) (node (lf 1646665) (lf 123158724870216) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 6936768482219049484300) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389090457605750792) (lf 13087604776) (lf 8707746001783609655338) (lf 10035389090457605750792)) (node (lf 26941189365801) (lf 92369580261406) (lf 26941189365801) (lf 26941189365801)) (node (lf 8781650092566125297806) (lf 1004399484933111844) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523800631) (lf 1044913185855307790) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282224791) (lf 5829855753602429288464) (lf 1071984262045827128) (lf 12282224791)) (node (lf 93696104730989123407855654) (lf 9150539916047970631720) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120967257) (lf 1071979319612260414) (lf 8120967257) (lf 8120967257)) (node (lf 3219847) (lf 8781496937186935144468) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 747687701855387684) (lf 2483101701)) (node (lf 1351717) (lf 7822131139562495524888) (lf 1351717) (lf 1351717)) (node (lf 105565935550622) (lf 9150449851752004452406) (lf 105565935550622) (lf 105565935550622)) (node (lf 7852564549) (lf 666609714423037964) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476770955) (lf 878285499884830736) (lf 8707655927592038826022) (lf 11476770955)) (node (lf 15704875170) (lf 1144006672784883740) (lf 15704875170) (lf 15704875170)) (node (lf 128107132035209) (lf 9372063005305799114848) (lf 128107132035209) (lf 128107132035209)) (node (lf 1639370194860933164) (lf 1098955282677432332) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 114909770817677) (lf 113262784528430) (lf 1098975073886732336) (lf 114909770817677)) (node (lf 12886352040) (lf 8264961087021922041886) (lf 12886352040) (lf 12886352040)) (node (lf 15101206673) (lf 1099000915631702052) (lf 15101206673) (lf 15101206673)) (node (lf 66528440295481) (lf 855771900063236116) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 119307280490633) (lf 9663905808) (lf 8707908141265799938108) (lf 119307280490633)) (node (lf 3825655833) (lf 12214255660) (lf 3825655833) (lf 3825655833)) (node (lf 761931) (lf 6936642379230459625480) (lf 761931) (lf 761931)) (node (lf 3522833) (lf 936838893184614436) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1006706695) (lf 3539285) (lf 6567833613938326896676) (lf 1006706695)) (node (lf 127005875298439) (lf 1143997876691894296) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115624304800) (lf 12885426234) (lf 106115624304800) (lf 106115624304800)) (node (lf 7449927719) (lf 1071944681640542220) (lf 7449927719) (lf 7449927719))) (node (node (lf 25840603766799) (lf 1144021517937393688) (lf 8781587019075087368230) (lf 25840603766799)) (node (lf 59926672416805) (lf 139646432821276) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906513099) (lf 950363984375562252) (lf 15906513099) (lf 15906513099)) (node (lf 140203773452495) (lf 6936642382528994508814) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10403094675) (lf 13087719478) (lf 9003074054247129382960) (lf 10403094675)) (node (lf 7852204083) (lf 123155906297886) (lf 7852204083) (lf 7852204083)) (node (lf 1098997070630109380) (lf 1099000916034355242) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13946306040905086091322) (lf 9002749779680795328532) (lf 13946306040905086091322) (lf 13946306040905086091322))) (node (node (lf 86871821664394) (lf 79168729874448) (lf 86871821664394) (lf 86871821664394)) (node (lf 34638710399027) (lf 14227767340) (lf 34638710399027) (lf 34638710399027)) (node (lf 1663131) (lf 738665109437841416) (lf 1663131) (lf 1663131)) (node (lf 3440927) (lf 792727003643379754) (lf 3440927) (lf 3440927)))) (node (node (node (lf 40134926016521) (lf 3514795) (lf 9002812838871671652388) (lf 40134926016521)) (node (lf 57727112241161) (lf 1116976278525132824) (lf 57727112241161) (lf 57727112241161)) (node (lf 14295834821) (lf 1117015860944044090) (lf 14295834821) (lf 14295834821)) (node (lf 13282128667113555558440) (lf 747674507715854348) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 927828394321764486) (lf 1335324) (lf 9002812842170206535722) (lf 927828394321764486)) (node (lf 61026184060967) (lf 13422362652) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028197556239) (lf 122606285127700) (lf 61028197556239) (lf 61028197556239)) (node (lf 7852679253) (lf 6936723447322287325198) (lf 7852679253) (lf 7852679253))) (node (node (lf 954846693886673028) (lf 13087801408) (lf 9003056040948131495986) (lf 954846693886673028)) (node (lf 7852040213) (lf 819747495050919976) (lf 7852040213) (lf 7852040213)) (node (lf 1728711) (lf 116010422566962) (lf 1728711) (lf 1728711)) (node (lf 8523735103) (lf 801722101290909716) (lf 8523735103) (lf 8523735103))) (node (node (lf 105014166282383) (lf 864770297587777552) (lf 105014166282383) (lf 105014166282383)) (node (lf 4094124061) (lf 113254932627502) (lf 4094124061) (lf 4094124061)) (node (lf 123709622460577) (lf 6936768480020026228744) (lf 123709622460577) (lf 123709622460577)) (node (lf 3506477) (lf 1044931881311469616) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 1098981673909780540) (lf 1204359)) (node (lf 1008911880453079192) (lf 83565836730392) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 69823216705591) (lf 1117015860944044078) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925315) (lf 9002947931467330224136) (lf 1925315) (lf 1925315))) (node (node (lf 6198790635083801870468) (lf 3195259) (lf 8781713118765142343716) (lf 6198790635083801870468)) (node (lf 128104984289417) (lf 86865311154204) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729259970569) (lf 116562057658446) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 8707655913298387664908) (lf 16040960235) (lf 16040960235))) (node (node (lf 97316511015053) (lf 1335340) (lf 801737494453698608) (lf 97316511015053)) (node (lf 26941189333009) (lf 819741997224263710) (lf 26941189333009) (lf 26941189333009)) (node (lf 53331750412361) (lf 122606552809508) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114800375) (lf 8560136005003482988558) (lf 17114800375) (lf 17114800375))) (node (node (lf 31337759285257) (lf 684626312090026000) (lf 7674701321951836094524) (lf 31337759285257)) (node (lf 100617327796375) (lf 9371954888128416448552) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901657) (lf 720652915320127496) (lf 8120901657) (lf 8120901657)) (node (lf 3326211) (lf 8560226080294565445652) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630814725) (lf 3457353) (lf 8707610890496253411364) (lf 4630814725)) (node (lf 125905424130181) (lf 756688303369289752) (lf 125905424130181) (lf 125905424130181)) (node (lf 1144019871287656606) (lf 8265096208204882935862) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15638241477) (lf 9002677717688710758412) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624270987) (lf 13087408144) (lf 846767993437749286) (lf 13624270987)) (node (lf 26941055131685) (lf 123151745122332) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262138234951729288) (lf 1004393985495842824) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1941739) (lf 8560136003903971360780) (lf 1941739) (lf 1941739))) (node (node (lf 114910844559497) (lf 123158389325870) (lf 8560136023695180660784) (lf 114910844559497)) (node (lf 1466419) (lf 1008893184392511518) (lf 1466419) (lf 1466419)) (node (lf 679955) (lf 950362886608748582) (lf 679955) (lf 679955)) (node (lf 8121032761) (lf 1071944682177413140) (lf 8121032761) (lf 8121032761))) (node (node (lf 972865490711134356) (lf 6715326490739862650896) (lf 9003074061943710777406) (lf 972865490711134356)) (node (lf 31339772715033) (lf 123151745237036) (lf 31339772715033) (lf 31339772715033)) (node (lf 679963) (lf 765699906710355976) (lf 679963) (lf 679963)) (node (lf 3424537) (lf 1098968479770247204) (lf 3424537) (lf 3424537)))) (node (node (node (lf 79187223900077411688054791) (lf 3490135) (lf 7231916400593078714404) (lf 79187223900077411688054791)) (node (lf 8486322021408760414342) (lf 1008889885857529880) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1597507) (lf 13422362682) (lf 1597507) (lf 1597507)) (node (lf 15638257863) (lf 6493992581253686394892) (lf 15638257863) (lf 15638257863))) (node (node (lf 81604190059559036492267526) (lf 10939105308) (lf 7010555475006696325162) (lf 81604190059559036492267526)) (node (lf 33538124849165) (lf 12214255644) (lf 33538124849165) (lf 33538124849165)) (node (lf 15906513093) (lf 950340894765252622) (lf 15906513093) (lf 15906513093)) (node (lf 139654017663182) (lf 792721504877281294) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 12013756563) (lf 1144021519950659638) (lf 1044932977064607794) (lf 12013756563)) (node (lf 3422855189) (lf 139648580960286) (lf 3422855189) (lf 3422855189)) (node (lf 1098995421161226388) (lf 122607358115888) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114816755) (lf 6567806583544469602324) (lf 17114816755) (lf 17114816755))) (node (node (lf 10478164998020038606860) (lf 1143993478645383184) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 67624193450027) (lf 1144037459110920236) (lf 67624193450027) (lf 67624193450027)) (node (lf 6510321693) (lf 9002749773083725561864) (lf 6510321693) (lf 6510321693)) (node (lf 3326245) (lf 855777398426681386) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79791760605864921497911300) (lf 3178857) (lf 1044925280483213348) (lf 79791760605864921497911300)) (node (lf 31338833158153) (lf 109961363914776) (lf 31338833158153) (lf 31338833158153)) (node (lf 15369674949) (lf 1144050653250650170) (lf 15369674949) (lf 15369674949)) (node (lf 136904835915977) (lf 6567806579146423091212) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 26939175854093) (lf 89620801224734) (lf 1062942977796014122) (lf 26939175854093)) (node (lf 34637770743847) (lf 14227767324) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929465358) (lf 950352989795991572) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712114419) (lf 8781415869095107444750) (lf 16712114419) (lf 16712114419))) (node (node (lf 1677910035) (lf 13826023502) (lf 882808885621522488) (lf 1677910035)) (node (lf 11363716799950965997588) (lf 1008898681950650408) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 2023647) (lf 1062972119552196658) (lf 2023647) (lf 2023647)) (node (lf 140204310388927) (lf 8707664924895688933396) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8191210140627843104918) (lf 1143993478645497872) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738221912093) (lf 136347495383086) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709957996704) (lf 8781442887394336833544) (lf 123709957996704) (lf 123709957996704)) (node (lf 3244337) (lf 846774597218435122) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335435) (lf 3440961) (lf 1044942876427747396) (lf 1335435)) (node (lf 303139) (lf 1008889885857382424) (lf 303139) (lf 303139)) (node (lf 34638307647519) (lf 1144050653250650158) (lf 34638307647519) (lf 34638307647519)) (node (lf 8929278100447367282850) (lf 6493893502061884063756) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7379454317793767399558) (lf 3383707) (lf 765703199876530214) (lf 7379454317793767399558)) (node (lf 1044928033423917192) (lf 1116979577059786780) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99135754527527676485861384) (lf 139651802185806) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16846282987) (lf 6936777489418304241676) (lf 16846282987) (lf 16846282987))) (node (node (lf 114908697059465) (lf 139648916504620) (lf 8781451916583824146480) (lf 114908697059465)) (node (lf 35737416605713) (lf 1116979577059901470) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027448521) (lf 1004407181514620964) (lf 14027448521) (lf 14027448521)) (node (lf 16577880247) (lf 9003056021156922195982) (lf 16577880247) (lf 16577880247))) (node (node (lf 84628054252196339615170568) (lf 9150269686876188377104) (lf 9002866895261339729980) (lf 84628054252196339615170568)) (node (lf 855784546461073558) (lf 3892690988) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564368537) (lf 630578718380752904) (lf 14564368537) (lf 14564368537)) (node (lf 3293449) (lf 747687708834709540) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3440975) (lf 765702100364902436) (lf 13221568645)) (node (lf 125355399856260) (lf 9371702677753190219800) (lf 125355399856260) (lf 125355399856260)) (node (lf 4362543153) (lf 123157516910646) (lf 4362543153) (lf 4362543153)) (node (lf 15906676901) (lf 792721504743063564) (lf 15906676901) (lf 15906676901))) (node (node (lf 1155085) (lf 107212584615960) (lf 7010609516003201613862) (lf 1155085)) (node (lf 33538124898341) (lf 100059182383132) (lf 33538124898341) (lf 33538124898341)) (node (lf 7181295691) (lf 1004384090159480844) (lf 7181295691) (lf 7181295691)) (node (lf 61029808201775) (lf 8707718963693170966540) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 7674638247921714299016) (lf 136352529055790) (lf 8560145030894435418160) (lf 7674638247921714299016)) (node (lf 100067571941522) (lf 7822284265248361283614) (lf 100067571941522) (lf 100067571941522)) (node (lf 1728659) (lf 1004399485335765034) (lf 1728659) (lf 1728659)) (node (lf 1121531563521933528) (lf 6567779561946705330196) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1269787) (lf 9150296708473952649232) (lf 1269787) (lf 1269787)) (node (lf 4362543129) (lf 12885426220) (lf 4362543129) (lf 4362543129)) (node (lf 104576584825608356753915930) (lf 882793497022201864) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3375389) (lf 91270202982438) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10134610055) (lf 3490139) (lf 8781442902787499622436) (lf 10134610055)) (node (lf 31338833174565) (lf 819738698957897752) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663171) (lf 1008919572671742010) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 7010501415318493364236) (lf 16040911015) (lf 16040911015))) (node (node (lf 113809185431687) (lf 10939219996) (lf 9002803834970951778346) (lf 113809185431687)) (node (lf 90671650296583557193433100) (lf 116553870163996) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 129756332376260) (lf 1004399483456716814) (lf 129756332376260) (lf 129756332376260)) (node (lf 8255348851) (lf 1044923084010487822) (lf 8255348851) (lf 8255348851))) (node (node (lf 46731190542357) (lf 548922) (lf 7010609522600271380530) (lf 46731190542357)) (node (lf 4094107669) (lf 92362869424168) (lf 4094107669) (lf 4094107669)) (node (lf 581655) (lf 1004406082808283184) (lf 581655) (lf 581655)) (node (lf 16846266557) (lf 8707628896098669903892) (lf 16846266557) (lf 16846266557))) (node (node (lf 10551960965571011592206) (lf 9664053264) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 94905178124558541550600218) (lf 900819985864507438) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1040479) (lf 8560036922513145774088) (lf 1040479) (lf 1040479)) (node (lf 3260711) (lf 1062942981286101034) (lf 3260711) (lf 3260711)))) (node (node (node (lf 84122371432583) (lf 3342697) (lf 7010609514903689986084) (lf 84122371432583)) (node (lf 57728186064937) (lf 8265096191712208519192) (lf 57728186064937) (lf 57728186064937)) (node (lf 5302198343) (lf 9150512907644345892928) (lf 5302198343) (lf 5302198343)) (node (lf 136904835899561) (lf 7231889365801174908940) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 44533509398543) (lf 900827138461597726) (lf 7231970447087142141994) (lf 44533509398543)) (node (lf 61027123585067) (lf 16643981340) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405666967751) (lf 116009886548010) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712114389) (lf 8781442890692871716878) (lf 16712114389) (lf 16712114389))) (node (node (lf 3691241495) (lf 15033720928) (lf 1071960072789655608) (lf 3691241495)) (node (lf 65424767508531) (lf 8265006128515753967656) (lf 65424767508531) (lf 65424767508531)) (node (lf 2023575) (lf 127558314950712) (lf 2023575) (lf 2023575)) (node (lf 1148553160883421374) (lf 936830091722686484) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 88521357598865) (lf 9371810759746200797200) (lf 88521357598865) (lf 88521357598865)) (node (lf 35738356244535) (lf 954873077803057198) (lf 35738356244535) (lf 35738356244535)) (node (lf 876647) (lf 846751500763332616) (lf 876647) (lf 876647)) (node (lf 3522869) (lf 1098976176351641650) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211577) (lf 129753110380600) (lf 77978150488493595035746308)) (node (lf 123708011454623) (lf 9150593946049359642640) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738356211743) (lf 13825065006) (lf 35738356211743) (lf 35738356211743)) (node (lf 1876163) (lf 7010609499510527197192) (lf 1876163) (lf 1876163))) (node (node (lf 92918464454789) (lf 3342703) (lf 8781496945983028166692) (lf 92918464454789)) (node (lf 128104447402149) (lf 136349643374616) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893165191) (lf 139650862661696) (lf 13893165191) (lf 13893165191)) (node (lf 1049465172316979368) (lf 9002776796880513089548) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10035244958226898321416) (lf 819747502097350696) (lf 8707718980185845383210) (lf 10035244958226898321416)) (node (lf 61027123585039) (lf 756691602709479454) (lf 61027123585039) (lf 61027123585039)) (node (lf 131405532684431) (lf 950352990869733412) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523817079) (lf 8781451897892126474254) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671546515) (lf 17046986878) (lf 1098986069003108408) (lf 10671546515)) (node (lf 34638307680279) (lf 9371846801737359360040) (lf 34638307680279) (lf 34638307680279)) (node (lf 8120901717) (lf 1062972120223285308) (lf 8120901717) (lf 8120901717)) (node (lf 8120967233) (lf 7010609506107596963860) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 1089541) (lf 3227973) (lf 1099008062188847212) (lf 1089541)) (node (lf 1368227) (lf 711652306961285144) (lf 1368227) (lf 1368227)) (node (lf 140200686117047) (lf 1144014369366425654) (lf 140200686117047) (lf 140200686117047)) (node (lf 7852630117) (lf 6272559594774731063308) (lf 7852630117) (lf 7852630117))) (node (node (lf 2885804043) (lf 3178881) (lf 6936768496512700645414) (lf 2885804043)) (node (lf 58827831877675) (lf 1008898681950502940) (lf 58827831877675) (lf 58827831877675)) (node (lf 128107668906181) (lf 9372062998708729348180) (lf 128107668906181) (lf 128107668906181)) (node (lf 9224444023324234301610) (lf 855760899175546892) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 97316510998665) (lf 109962102112302) (lf 1044931877552980016) (lf 97316510998665)) (node (lf 11215908654132681310224) (lf 10603577374) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 123709085573265) (lf 1071972720797663268) (lf 123709085573265) (lf 123709085573265)) (node (lf 2039929) (lf 801728704534691860) (lf 2039929) (lf 2039929))) (node (node (lf 88520954929289) (lf 79168729743376) (lf 8560226102284798001212) (lf 88520954929289)) (node (lf 9076653868811560468630) (lf 900819985864507436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564270233) (lf 720657313366704136) (lf 14564270233) (lf 14564270233)) (node (lf 3408145) (lf 846766900637040676) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221666949) (lf 3424597) (lf 8707628904894762926116) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 1008889885857513496) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115557105825) (lf 9372062982216054931510) (lf 106115557105825) (lf 106115557105825)) (node (lf 7047274535) (lf 882793497290637324) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731940485) (lf 1008913529116033048) (lf 8781496947082539794470) (lf 9731940485)) (node (lf 59926403964941) (lf 123151745138716) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893197963) (lf 122604942196748) (lf 13893197963) (lf 13893197963)) (node (lf 13503584176538449985582) (lf 9003083041655174840332) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 3422724115) (lf 12214255651) (lf 8781587024572645507120) (lf 3422724115)) (node (lf 4094107699) (lf 116558836432926) (lf 4094107699) (lf 4094107699)) (node (lf 102762974726248130400632852) (lf 1004406082405629994) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905574121688) (lf 7674584206371291693076) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 3959676955) (lf 9371702673355143708688) (lf 3959676955) (lf 3959676955)) (node (lf 35737953443865) (lf 13825065004) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056403) (lf 6125057697579801018376) (lf 2056403) (lf 2056403)) (node (lf 3522845) (lf 1062940782262845478) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122313) (lf 3440993) (lf 7674647265562168016932) (lf 1122313)) (node (lf 57727649128487) (lf 954846689523875864) (lf 57727649128487) (lf 57727649128487)) (node (lf 11953940559313576148996) (lf 1117009263874179130) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500738633) (lf 8781388846397831544844) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7600770206283894702214) (lf 116561319460892) (lf 8560090984400371990570) (lf 7600770206283894702214)) (node (lf 26941189349391) (lf 954868679756480540) (lf 26941189349391) (lf 26941189349391)) (node (lf 1695823) (lf 1044957718626762766) (lf 1695823) (lf 1695823)) (node (lf 9224480056519836713138) (lf 6936714440123032567822) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83572884127876) (lf 12885426211) (lf 8560145031993947045938) (lf 83572884127876)) (node (lf 4093943829) (lf 11274666024) (lf 4093943829) (lf 4093943829)) (node (lf 1777863) (lf 1071979318672736304) (lf 1777863) (lf 1777863)) (node (lf 16376496316) (lf 7010555462912068419604) (lf 16376496316) (lf 16376496316))) (node (node (lf 88521357615247) (lf 100065222246416) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738222026797) (lf 1116992771199516718) (lf 35738222026797) (lf 35738222026797)) (node (lf 1826975) (lf 7010528434717234380808) (lf 1826975) (lf 1826975)) (node (lf 3326251) (lf 846773497706807344) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 1044938478381236284) (lf 1335429)) (node (lf 123708011454609) (lf 9372062961325334003728) (lf 123708011454609) (lf 123708011454609)) (node (lf 69823350956063) (lf 1117009263874179118) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892547) (lf 8707709954294892953608) (lf 1892547) (lf 1892547))) (node (node (lf 110511187435657) (lf 3252619) (lf 9002947946860493013028) (lf 110511187435657)) (node (lf 97318121808009) (lf 86864371630108) (lf 97318121808009) (lf 97318121808009)) (node (lf 40136939708425) (lf 136352864600136) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742763) (lf 7010555458514021908492) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035389090457605734408) (lf 1144006675268616232) (lf 9003056036550084984874) (lf 10035389090457605734408)) (node (lf 35737416622125) (lf 9150341752166807830558) (lf 35737416622125) (lf 35737416622125)) (node (lf 8781650092566125265038) (lf 950357388916310052) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986798647) (lf 7010609502809062080526) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159239) (lf 6198790635077291409424) (lf 1071986461069115448) (lf 12282159239)) (node (lf 93696104730989123407855638) (lf 9371900844932887904296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288921) (lf 1099000917376532542) (lf 6510288921) (lf 6510288921)) (node (lf 3227907) (lf 9002857866071852417044) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630585349) (lf 3375433) (lf 6936723459416915230756) (lf 4630585349)) (node (lf 3020234789) (lf 86871619387416) (lf 3020234789) (lf 3020234789)) (node (lf 139650863194294) (lf 109963377180726) (lf 139650863194294) (lf 139650863194294)) (node (lf 6778560549) (lf 6936642381429482881036) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624254603) (lf 107212047613968) (lf 801731996895559718) (lf 13624254603)) (node (lf 128654337392778) (lf 3087368220) (lf 128654337392778) (lf 128654337392778)) (node (lf 8560262142083443769540) (lf 139654620758136) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1639370194860933164) (lf 7010609501709550452748) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 114910844559501) (lf 116559171977262) (lf 7010609521500759752752) (lf 114910844559501)) (node (lf 11879645328) (lf 100066161770526) (lf 11879645328) (lf 11879645328)) (node (lf 123709085524113) (lf 1004396186532397094) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121131113) (lf 882793497827508244) (lf 8121131113) (lf 8121131113))) (node (node (lf 119307817394313) (lf 1116971880478375952) (lf 8781695117560772362300) (lf 119307817394313)) (node (lf 8120639543) (lf 1116992771199516716) (lf 8120639543) (lf 8120639543)) (node (lf 1007709) (lf 7674512142180183867400) (lf 1007709) (lf 1007709)) (node (lf 3424531) (lf 1044925284241702948) (lf 3424531) (lf 3424531)))) (node (node (node (lf 2617319431) (lf 3359063) (lf 792723698129174564) (lf 2617319431)) (node (lf 819747502366670982) (lf 819738698689396760) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 869299194305052832) (lf 1116998268757737530) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 6912794663) (lf 1098966279404814348) (lf 6912794663) (lf 6912794663))) (node (node (lf 43432789811215) (lf 89620801110044) (lf 6567833617236861780010) (lf 43432789811215)) (node (lf 33538393350157) (lf 100059450884124) (lf 33538393350157) (lf 33538393350157)) (node (lf 15906463941) (lf 1004407179904008204) (lf 15906463941) (lf 15906463941)) (node (lf 1144045712696983758) (lf 738678309348737038) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12013707411) (lf 1116992774085738550) (lf 846774590507515954) (lf 12013707411)) (node (lf 4094058533) (lf 9150593953745941037086) (lf 4094058533) (lf 4094058533)) (node (lf 972894631594852500) (lf 950357389721616432) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2089211) (lf 747678905762365460) (lf 2089211) (lf 2089211))) (node (node (lf 10478020865789331144716) (lf 927820693310373904) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 33539064487979) (lf 1144030862041055276) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056347) (lf 6936714436824497684488) (lf 2056347) (lf 2056347)) (node (lf 3473695) (lf 801734202898137130) (lf 3473695) (lf 3473695)))) (node (node (node (lf 40134926082057) (lf 3539297) (lf 846766893926121508) (lf 40134926082057)) (node (lf 31339370061861) (lf 1143997876692008984) (lf 31339370061861) (lf 31339370061861)) (node (lf 13490495621) (lf 1144037459110920250) (lf 13490495621) (lf 13490495621)) (node (lf 108807751456828358694338600) (lf 6936723446222775697420) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 927828394254614662) (lf 1597468) (lf 846770192461004842) (lf 927828394254614662)) (node (lf 34637904994319) (lf 1117002666804314140) (lf 34637904994319) (lf 34637904994319)) (node (lf 61028197523471) (lf 738671708319547412) (lf 61028197523471) (lf 61028197523471)) (node (lf 8121131093) (lf 8781397854696597929998) (lf 8121131093) (lf 8121131093))) (node (node (lf 116558232961156) (lf 954873083104755784) (lf 8781713126461723738162) (lf 116558232961156)) (node (lf 11363464596172407341076) (lf 8264961092519480180776) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 2023635) (lf 122607492333618) (lf 2023635) (lf 2023635)) (node (lf 69827243729007) (lf 6936777493816350752788) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 105014032031887) (lf 1008885487811117072) (lf 105014032031887) (lf 105014032031887)) (node (lf 33539064438813) (lf 116553870164014) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709958062288) (lf 7010555456314998652936) (lf 123709958062288) (lf 123709958062288)) (node (lf 3457327) (lf 1062946279820984368) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1062953976402378814) (lf 1335431)) (node (lf 1008911880453079184) (lf 83565970948120) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 34638576082975) (lf 1144037459110920238) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925283) (lf 720654015100207116) (lf 1925283) (lf 1925283))) (node (node (lf 7379382255801213173892) (lf 3219847) (lf 9003074047650059616292) (lf 7379382255801213173892)) (node (lf 792726454291169416) (lf 954849988058529820) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 57729796874249) (lf 9371900865823608832078) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846266603) (lf 8781442889593360089100) (lf 16846266603) (lf 16846266603))) (node (node (lf 114908697059469) (lf 1597484) (lf 6936777509209513541680) (lf 114908697059469)) (node (lf 35737416622097) (lf 86865311268894) (lf 35737416622097) (lf 35737416622097)) (node (lf 44535523123217) (lf 950362886474530852) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712130791) (lf 8707709957593427836942) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330428896601853558792) (lf 7084234350616960499728) (lf 8560145037491505184828) (lf 10330428896601853558792)) (node (lf 135801968418983) (lf 136350717116456) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101272277) (lf 6051162634893771505672) (lf 15101272277) (lf 15101272277)) (node (lf 3547567) (lf 9003056024455457079316) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3539273) (lf 8781397866791225835556) (lf 9463472261)) (node (lf 92370051022980) (lf 7822176175558769311768) (lf 92370051022980) (lf 92370051022980)) (node (lf 139650796011678) (lf 116560447045686) (lf 139650796011678) (lf 139650796011678)) (node (lf 15638241445) (lf 738678309214519308) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476885643) (lf 1144021517400522768) (lf 936839987327336486) (lf 11476885643)) (node (lf 33538393350187) (lf 360476) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560262142083443769480) (lf 1004399483054063624) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941733) (lf 8707709956493916209164) (lf 1941733) (lf 1941733))) (node (node (lf 114910844690577) (lf 1335342) (lf 8707709976285125509168) (lf 114910844690577)) (node (lf 3959873587) (lf 10603675678) (lf 3959873587) (lf 3959873587)) (node (lf 1745107) (lf 1004406082137194534) (lf 1745107) (lf 1745107)) (node (lf 8120901689) (lf 1098966279941685268) (lf 8120901689) (lf 8120901689))) (node (node (lf 972861642219094152) (lf 711647909854298128) (lf 9003074085033454960744) (lf 972861642219094152)) (node (lf 66524279136297) (lf 475180) (lf 66524279136297) (lf 66524279136297)) (node (lf 1007691) (lf 792721504474628104) (lf 1007691) (lf 1007691)) (node (lf 3473689) (lf 765703206855852070) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9597689991) (lf 3539287) (lf 7674638258362913259556) (lf 9597689991)) (node (lf 1035927981061849222) (lf 10200924184) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 565315) (lf 1117002666804314170) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 6567779557548658819084) (lf 15638257831) (lf 15638257831))) (node (node (lf 87420906365067) (lf 13086588956) (lf 7231916403891613597738) (lf 87420906365067)) (node (lf 59927477723173) (lf 1116992771199516700) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027366541) (lf 122606285078542) (lf 14027366541) (lf 14027366541)) (node (lf 139654017630414) (lf 87970460139534) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 7748434236364146507923) (lf 123156241842234) (lf 1062947375842525234) (lf 7748434236364146507923)) (node (lf 7852154917) (lf 9372062969021915398174) (lf 7852154917) (lf 7852154917)) (node (lf 729159) (lf 846773492539424816) (lf 729159) (lf 729159)) (node (lf 17114816747) (lf 765693304271880212) (lf 17114816747) (lf 17114816747))) (node (node (lf 85837127663780156267462668) (lf 79168729890832) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 94902964506261946789871642) (lf 16643981356) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6241820701) (lf 6494001586253917896712) (lf 6241820701) (lf 6241820701)) (node (lf 3162407) (lf 882798996190953514) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760605869319544422404) (lf 3211625) (lf 1062939679261130788) (lf 79791760605869319544422404)) (node (lf 57728185999397) (lf 9371846792941266337816) (lf 57728185999397) (lf 57728185999397)) (node (lf 14295801989) (lf 109964048269376) (lf 14295801989) (lf 14295801989)) (node (lf 136904835915945) (lf 765688906225369100) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 44531361898509) (lf 107212987269150) (lf 1071950177184972842) (lf 44531361898509)) (node (lf 25841409253391) (lf 1117009263874179100) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929432590) (lf 1004399483859370004) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905641320661) (lf 792711603501269006) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 2080579607) (lf 1008922877850550356) (lf 936852081955274808) (lf 2080579607)) (node (lf 1499191) (lf 11274764328) (lf 1499191) (lf 1499191)) (node (lf 1826967) (lf 1098994319501459506) (lf 1826967) (lf 1826967)) (node (lf 1148555360443678942) (lf 8781451901190661357588) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 8191210140627843104910) (lf 8265006115321614434320) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4094009373) (lf 139646432919598) (lf 4094009373) (lf 4094009373)) (node (lf 1013431976446263456) (lf 6936777487219280986120) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3391797) (lf 855781796473192498) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597579) (lf 3506497) (lf 1062957274937262148) (lf 1597579)) (node (lf 319523) (lf 10200776728) (lf 319523) (lf 319523)) (node (lf 69823216672815) (lf 954863182198292534) (lf 69823216672815) (lf 69823216672815)) (node (lf 7315726437) (lf 6936615359831718608908) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379454317793767399556) (lf 3408255) (lf 6936741474914936373286) (lf 7379454317793767399556)) (node (lf 1044931881915957384) (lf 1144001175226662940) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128106595147973) (lf 123159530176596) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 7010564465713276665868) (lf 16040943819) (lf 16040943819))) (node (node (lf 97317584773263) (lf 139651063988268) (lf 9002812845468741419056) (lf 97317584773263)) (node (lf 35737416572945) (lf 1144001175226777630) (lf 35737416572945) (lf 35737416572945)) (node (lf 15101206735) (lf 1004417077119418404) (lf 15101206735) (lf 15101206735)) (node (lf 17114783975) (lf 738678309751390228) (lf 17114783975) (lf 17114783975))) (node (node (lf 10330573028832560988168) (lf 9371630615761105649680) (lf 7674728343549600366652) (lf 10330573028832560988168)) (node (lf 1107989974220161190) (lf 113254932529196) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101272265) (lf 6936606350433440595976) (lf 15101272265) (lf 15101272265)) (node (lf 3326217) (lf 765702107344224292) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000375941) (lf 3457359) (lf 6936741473815424745508) (lf 10000375941)) (node (lf 1368103) (lf 83565971079192) (lf 1368103) (lf 1368103)) (node (lf 11806208975238779568176) (lf 9150593966940080570422) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443547845) (lf 801728703997820940) (lf 16443547845) (lf 16443547845))) (node (node (lf 15944059559947) (lf 878301993096364056) (lf 7231970444888118886438) (lf 15944059559947)) (node (lf 24741897609229) (lf 3892690972) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214667) (lf 950349690724188172) (lf 5302214667) (lf 5302214667)) (node (lf 69826438094895) (lf 9002866868873060663308) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7674638256168252850316) (lf 139648916504622) (lf 8707718983484380266544) (lf 7674638256168252850316)) (node (lf 133053122240674) (lf 105563719991326) (lf 133053122240674) (lf 133053122240674)) (node (lf 1744981) (lf 950357389318963242) (lf 1744981) (lf 1744981)) (node (lf 136905708437736) (lf 738671706507608084) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 2080612379) (lf 9371657637358869921808) (lf 2080612379) (lf 2080612379)) (node (lf 8120705081) (lf 13422362668) (lf 8120705081) (lf 8120705081)) (node (lf 1827019) (lf 936836692550746120) (lf 1827019) (lf 1827019)) (node (lf 3391773) (lf 846768000148668454) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208351879) (lf 3539291) (lf 9002803831672416895012) (lf 11208351879)) (node (lf 22542605918217) (lf 7822239225953552613400) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 13825065018) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 7231862344203410636812) (lf 16577781927) (lf 16577781927))) (node (node (lf 113810124972175) (lf 13086703644) (lf 801734195918815274) (lf 113810124972175)) (node (lf 90673421238059478307651596) (lf 123151745237020) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114362766885004) (lf 122605076414478) (lf 114362766885004) (lf 114362766885004)) (node (lf 7852679219) (lf 1071944681774759950) (lf 7852679219) (lf 7852679219))) (node (node (lf 5704458261) (lf 1597498) (lf 8707709977384637136946) (lf 5704458261)) (node (lf 7852236857) (lf 900812289283047464) (lf 7852236857) (lf 7852236857)) (node (lf 974871) (lf 950363986791481392) (lf 974871) (lf 974871)) (node (lf 16443613373) (lf 9002776801278559600660) (lf 16443613373) (lf 16443613373))) (node (node (lf 10551960982613777399830) (lf 1116971880478523408) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 94905178115550791936065562) (lf 927841584031383598) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 778271) (lf 8707610875103090622472) (lf 778271) (lf 778271)) (node (lf 3309863) (lf 1071950180540858410) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110510650499207) (lf 3195245) (lf 7231970443788607258660) (lf 110510650499207)) (node (lf 57727649128457) (lf 116558433779736) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893181639) (lf 116561118134336) (lf 13893181639) (lf 13893181639)) (node (lf 128108474212521) (lf 7674611223571009454092) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 26939175837705) (lf 10940039198) (lf 7674692304856976687146) (lf 26939175837705)) (node (lf 61026049810447) (lf 17046683676) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912858267791) (lf 122606956314666) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905641205973) (lf 801718802756026382) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10268893331) (lf 15033983072) (lf 1098981670956531768) (lf 10268893331)) (node (lf 34638441930791) (lf 105564391079976) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002143725928598) (lf 129757338239032) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9408965512754617893054) (lf 1044916484390191124) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 106113677910169) (lf 109960827043856) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738356244527) (lf 1008916274136809518) (lf 35738356244527) (lf 35738356244527)) (node (lf 106994141370981130044981282) (lf 936823494652919816) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359031) (lf 103364830920760) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 1106053) (lf 3277113) (lf 134151156957240) (lf 1106053)) (node (lf 106113677861009) (lf 9371954874934276915216) (lf 106113677861009) (lf 106113677861009)) (node (lf 69823350956087) (lf 1144027563506122798) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876131) (lf 7231970428395444469768) (lf 1876131) (lf 1876131))) (node (node (lf 110510650499205) (lf 3482023) (lf 9002857874867945439268) (lf 110510650499205)) (node (lf 97318121824393) (lf 139648178307096) (lf 97318121824393) (lf 97318121824393)) (node (lf 15503777927) (lf 113263120072776) (lf 15503777927) (lf 15503777927)) (node (lf 1117020816129196200) (lf 6567833600744187363340) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10035389073414974177288) (lf 900827139132686376) (lf 8781505956480817807402) (lf 10035389073414974177288)) (node (lf 91277957943849737030778894) (lf 7822176178857304195102) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781650092566125297862) (lf 1004396186398179364) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147447) (lf 9002812826777043746830) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 17047249022) (lf 1044949469739221048) (lf 12282159251)) (node (lf 65424633258023) (lf 113260972589096) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973385241) (lf 1071979319478042684) (lf 5973385241) (lf 5973385241)) (node (lf 211114689232960) (lf 8560136008302017871892) (lf 211114689232960) (lf 211114689232960)))) (node (node (node (lf 872488965) (lf 3260741) (lf 6272640672762163413028) (lf 872488965)) (node (lf 1400995) (lf 6715326495137909162008) (lf 1400995) (lf 1400995)) (node (lf 140200686117023) (lf 7379562420672666271798) (lf 140200686117023) (lf 140200686117023)) (node (lf 7315693637) (lf 6493920523659648335884) (lf 7315693637) (lf 7315693637))) (node (node (lf 9597722763) (lf 3244417) (lf 7674638259462424887334) (lf 9597722763)) (node (lf 90068884478223274941366282) (lf 11274616860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502109321) (lf 136354475212896) (lf 119310502109321) (lf 119310502109321)) (node (lf 1941613) (lf 882782497342423052) (lf 1941613) (lf 1941613))) (node (node (lf 114908697043081) (lf 109964249595950) (lf 1062946276330897456) (lf 114908697043081)) (node (lf 11215908654132547092496) (lf 1116979577059917854) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 15101206729) (lf 1071979317867429924) (lf 15101206729) (lf 15101206729)) (node (lf 66528440393785) (lf 87970862792724) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 88520954912905) (lf 864770297587531792) (lf 8707800054874742849596) (lf 88520954912905)) (node (lf 4362543159) (lf 927841584031383596) (lf 4362543159) (lf 4362543159)) (node (lf 16711884953) (lf 6051198663690790535176) (lf 16711884953) (lf 16711884953)) (node (lf 3440913) (lf 855774099891798052) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221798021) (lf 3473749) (lf 8781415881189735350308) (lf 13221798021)) (node (lf 100616656707719) (lf 10200907800) (lf 100616656707719) (lf 100616656707719)) (node (lf 869299194305052832) (lf 900825483422728250) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7986864231) (lf 1044923083876270092) (lf 7986864231) (lf 7986864231))) (node (node (lf 79174300680324) (lf 10939990040) (lf 8781505954281794551846) (lf 79174300680324)) (node (lf 33538393350181) (lf 376860) (lf 33538393350181) (lf 33538393350181)) (node (lf 15772246155) (lf 950362884863918092) (lf 15772246155) (lf 15772246155)) (node (lf 13503584176538181550126) (lf 6051198666989325418510) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 82814444134824463330082835) (lf 12215148598) (lf 9003056039848619868208) (lf 82814444134824463330082835)) (node (lf 3825623077) (lf 9150539910550412492830) (lf 3825623077) (lf 3825623077)) (node (lf 134704738771093) (lf 1004417077522071594) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056315) (lf 8707601874500905631764) (lf 2056315) (lf 2056315))) (node (node (lf 10671579283) (lf 79167924568080) (lf 10671579283) (lf 10671579283)) (node (lf 66524816023577) (lf 1144027563506122796) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728667) (lf 6272631650169745866760) (lf 1728667) (lf 1728667)) (node (lf 3359007) (lf 1071947981517602854) (lf 3359007) (lf 3359007)))) (node (node (node (lf 22541666230281) (lf 3473761) (lf 8707664933691781955620) (lf 22541666230281)) (node (lf 31338833174537) (lf 1008889885857628184) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115941660810297348) (lf 1144030862041055290) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500509225) (lf 9002749775282748817420) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 927820697673220230) (lf 123158389325852) (lf 8707664936990316838954) (lf 927820697673220230)) (node (lf 61026184060971) (lf 12885426204) (lf 61026184060971) (lf 61026184060971)) (node (lf 61028331806795) (lf 1071979316391034894) (lf 61028331806795) (lf 61028331806795)) (node (lf 2007157) (lf 8707601871202370748430) (lf 2007157) (lf 2007157))) (node (node (lf 954846693886673028) (lf 12886237248) (lf 8707718984583891894322) (lf 954846693886673028)) (node (lf 7852236837) (lf 1116985074618056744) (lf 7852236837) (lf 7852236837)) (node (lf 2023641) (lf 1098994319367241776) (lf 2023641) (lf 2023641)) (node (lf 2089087) (lf 8707655917696434176020) (lf 2089087) (lf 2089087))) (node (node (lf 105014166282395) (lf 9150404794865009737744) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738222026781) (lf 1144014369366392878) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843297) (lf 8781415865796572561416) (lf 1843297) (lf 1843297)) (node (lf 3375405) (lf 882802294725836848) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 1062952876890751036) (lf 1597573)) (node (lf 864779649745617040) (lf 711652306021744664) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 34638576148527) (lf 1144030862041055278) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892515) (lf 8781496930589865377800) (lf 1892515) (lf 1892515))) (node (node (lf 110512261177481) (lf 3449251) (lf 8707908128071660404772) (lf 110512261177481)) (node (lf 128104984289445) (lf 86864505847836) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874309) (lf 139651399532616) (lf 57729796874309) (lf 57729796874309)) (node (lf 8255299691) (lf 7231916387398939181068) (lf 8255299691) (lf 8255299691))) (node (node (lf 79724190736521) (lf 100066497314860) (lf 8781713122063677227050) (lf 79724190736521)) (node (lf 26941189365777) (lf 9371702681051725103134) (lf 26941189365777) (lf 26941189365777)) (node (lf 8781650092016033906830) (lf 1004400584444756004) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 113039213253971786519593014) (lf 7231970431693979353102) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 1253401) (lf 684626311284719632) (lf 1099008059235991608) (lf 1253401)) (node (lf 93696104730989123407757334) (lf 123156577386536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901705) (lf 1071979320820219984) (lf 8120901705) (lf 8120901705)) (node (lf 3252619) (lf 8707718968091217477652) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 3408201) (lf 7674593222366639472676) (lf 4630618117)) (node (lf 3020201989) (lf 9150296712871999160344) (lf 3020201989) (lf 3020201989)) (node (lf 1144019871287656606) (lf 113261912113206) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15906709733) (lf 7010429357724455305228) (lf 15906709733) (lf 15906709733))) (node (node (lf 10403045515) (lf 89619861700624) (lf 6936777503711955402790) (lf 10403045515)) (node (lf 128654337392778) (lf 100059182366748) (lf 128654337392778) (lf 128654337392778)) (node (lf 7969930299079227113608) (lf 1004380791356112904) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 200118431989804) (lf 7231970430594467725324) (lf 200118431989804) (lf 200118431989804))) (node (node (lf 97317584773257) (lf 116561319460910) (lf 7231970450385677025328) (lf 97317584773257)) (node (lf 12886352016) (lf 9150404802561591132190) (lf 12886352016) (lf 12886352016)) (node (lf 1008921229322158224) (lf 1004399485067329574) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121131065) (lf 1044923084413141012) (lf 8121131065) (lf 8121131065))) (node (node (lf 720660063086346376) (lf 6198817656675055681552) (lf 8781713131959281877052) (lf 720660063086346376)) (node (lf 35737953558553) (lf 1144014369366392876) (lf 35737953558553) (lf 35737953558553)) (node (lf 761883) (lf 738678308946083848) (lf 761883) (lf 761883)) (node (lf 3375385) (lf 1062939682751217700) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617368583) (lf 3424599) (lf 6936768495413189017636) (lf 2617368583)) (node (lf 1035927981128999074) (lf 83566776401944) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 106115624206496) (lf 954873077803057210) (lf 106115624206496) (lf 106115624206496)) (node (lf 16040927463) (lf 6125057699778824273932) (lf 16040927463) (lf 16040927463))) (node (node (lf 43433863553039) (lf 107212987154460) (lf 792726996664057898) (lf 43433863553039)) (node (lf 59927477755949) (lf 954863182198259740) (lf 59927477755949) (lf 59927477755949)) (node (lf 13624713357) (lf 1071979316256817164) (lf 13624713357) (lf 13624713357)) (node (lf 139654017663206) (lf 747685508603494414) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10403111059) (lf 1116999922186387510) (lf 855781789896474674) (lf 10403111059)) (node (lf 4094058517) (lf 9371954882630858309662) (lf 4094058517) (lf 4094058517)) (node (lf 1098997070630109332) (lf 1004400585250062384) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2056435) (lf 6936723450620822208532) (lf 2056435) (lf 2056435))) (node (node (lf 10478164980977407000588) (lf 9664036880) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 67624059232307) (lf 15033172012) (lf 67624059232307) (lf 67624059232307)) (node (lf 1126021966727823514) (lf 7010501413119470108680) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3490079) (lf 93469226237994) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79790579942186610048679940) (lf 3162467) (lf 855774093315080228) (lf 79790579942186610048679940)) (node (lf 26940786647049) (lf 105563317338136) (lf 26940786647049) (lf 26940786647049)) (node (lf 125908377215173) (lf 16643981370) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282196222757367775272) (lf 8707610877302113878028) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1187857) (lf 136352529055772) (lf 855777391849963562) (lf 1187857)) (node (lf 61027123601455) (lf 954876376337989660) (lf 61027123601455) (lf 61027123601455)) (node (lf 100949364644900102929465414) (lf 950349691261059092) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7852564565) (lf 765690005736996878) (lf 7852564565) (lf 7852564565))) (node (node (lf 116558434312324) (lf 13423370312) (lf 9003074055346641010738) (lf 116558434312324)) (node (lf 11363716799950966112276) (lf 100066832859176) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1728663) (lf 936846585403932722) (lf 1728663) (lf 1728663)) (node (lf 115457101795695841518534718) (lf 7010564470111323176980) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 105014031999119) (lf 9664151568) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362575917) (lf 123151745237038) (lf 4362575917) (lf 4362575917)) (node (lf 1013431976446263456) (lf 8560081958509419560968) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3178801) (lf 1098975076840013872) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 1071961175657136190) (lf 1597575)) (node (lf 8265006124671624741008) (lf 819738698689249304) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 69823216705583) (lf 16643981358) (lf 69823216705583) (lf 69823216705583)) (node (lf 1990851) (lf 6051171644292049518604) (lf 1990851) (lf 1990851))) (node (node (lf 7379454313395251101828) (lf 3416479) (lf 9003083054849314373668) (lf 7379454313395251101828)) (node (lf 1044931881915957412) (lf 1008893184392282140) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 99135164195684672269221896) (lf 123159127523406) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906726091) (lf 9002803818478277361676) (lf 15906726091) (lf 15906726091))) (node (node (lf 88520417992841) (lf 136350381572140) (lf 7010564485504485965872) (lf 88520417992841)) (node (lf 35737416605737) (lf 1008893184392396830) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750412305) (lf 1004406082002976804) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712130743) (lf 8781496933888400261134) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330573011789929414664) (lf 8264825971336519286800) (lf 8707718990081450033212) (lf 10330573011789929414664)) (node (lf 105015642742935) (lf 139649252048936) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368585) (lf 6272523563778688778248) (lf 14564368585) (lf 14564368585)) (node (lf 3522823) (lf 9003074038853966594068) (lf 3522823) (lf 3522823)))) (node (node (node (lf 10000343173) (lf 3359055) (lf 6494019616045590200356) (lf 10000343173)) (node (lf 125355601207458) (lf 8264898033328603856920) (lf 125355601207458) (lf 125355601207458)) (node (lf 1581121) (lf 9150539923744552026166) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 747685508469276684) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624500363) (lf 107212584484888) (lf 1044926379994841126) (lf 13624500363)) (node (lf 26941055131661) (lf 136347495268380) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262142083443753096) (lf 122604673761288) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1957999) (lf 8781496932788888633356) (lf 1957999) (lf 1957999))) (node (node (lf 6493974569610265067656) (lf 1597486) (lf 8781496952580097933360) (lf 6493974569610265067656)) (node (lf 3691405331) (lf 1116979577060016158) (lf 3691405331) (lf 3691405331)) (node (lf 1728707) (lf 1004407181648838694) (lf 1728707) (lf 1728707)) (node (lf 136905775554793) (lf 6272631656766815633428) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 972865490711134344) (lf 7084261372214724771856) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 66524279136281) (lf 136347495383084) (lf 66524279136281) (lf 66524279136281)) (node (lf 614427) (lf 87970057486344) (lf 614427) (lf 614427)) (node (lf 3490073) (lf 792724804620124198) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 8560081973902582349860) (lf 11208302727)) (node (lf 1384489) (lf 1116976278525034520) (lf 1384489) (lf 1384489)) (node (lf 1614019) (lf 1144024264971190330) (lf 1614019) (lf 1614019)) (node (lf 16577847527) (lf 738667308461096972) (lf 16577847527) (lf 16577847527))) (node (node (lf 113809185431691) (lf 100066497314844) (lf 8560081977201117233194) (lf 113809185431691)) (node (lf 59926403915789) (lf 1144014369366392860) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906513037) (lf 1004392886386851854) (lf 15906513037) (lf 15906513037)) (node (lf 1144045712696983758) (lf 846764700405825550) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1220629) (lf 475171) (lf 1071954575231483954) (lf 1220629)) (node (lf 7852154901) (lf 11274649640) (lf 7852154901) (lf 7852154901)) (node (lf 974937) (lf 950362887279837232) (lf 974937) (lf 974937)) (node (lf 16846332141) (lf 6936741465019331723284) (lf 16846332141) (lf 16846332141))) (node (node (lf 10478164998020038557708) (lf 864770297587679248) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 94905178124558541550665770) (lf 17046683692) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 794719) (lf 747672308692598792) (lf 794719) (lf 794719)) (node (lf 3211559) (lf 936842191719497770) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760605869320014209030) (lf 3228009) (lf 1071946878650089508) (lf 79791760605869320014209030)) (node (lf 57727112224777) (lf 7822347312344609701912) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670170696942895236) (lf 9150485886046581620800) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108608430249) (lf 6936741460621285212172) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 26939175854089) (lf 819744752982736926) (lf 1098971775351849002) (lf 26939175854089)) (node (lf 61026049810471) (lf 15033171996) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405666967755) (lf 116009483894820) (lf 131405666967755) (lf 131405666967755)) (node (lf 16443662549) (lf 6936768483318561112078) (lf 16443662549) (lf 16443662549))) (node (node (lf 1677910023) (lf 14228676692) (lf 1044938474622779448) (lf 1677910023)) (node (lf 34638441930803) (lf 1116985074618155048) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023623) (lf 1099000916571226162) (lf 2023623) (lf 2023623)) (node (lf 1148555360443547838) (lf 9002812830075578630164) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 8191210140627843072142) (lf 105562780467216) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1573053) (lf 900825483422728238) (lf 1573053) (lf 1573053)) (node (lf 843877) (lf 7010564463514253410312) (lf 843877) (lf 843877)) (node (lf 3424565) (lf 1044932980823097394) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335443) (lf 3547567) (lf 1098986071956291652) (lf 1335443)) (node (lf 352291) (lf 1116976278524887064) (lf 352291) (lf 352291)) (node (lf 69823216672799) (lf 1008906378532044854) (lf 69823216672799) (lf 69823216672799)) (node (lf 7852597349) (lf 8707502790911056789516) (lf 7852597349) (lf 7852597349))) (node (node (lf 1006739467) (lf 3441023) (lf 7010528451209908797478) (lf 1006739467)) (node (lf 1044931881915941000) (lf 92362064068636) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 128107132035271) (lf 9371954912317672259668) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943787) (lf 8707664920497642422284) (lf 16040943787) (lf 16040943787))) (node (node (lf 114909770817679) (lf 100066497314862) (lf 846773490995888176) (lf 114909770817679)) (node (lf 11215908654132681343016) (lf 819741997224280094) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14027448465) (lf 1044957720103157796) (lf 14027448465) (lf 14027448465)) (node (lf 17114783927) (lf 747685509006147604) (lf 17114783927) (lf 17114783927))) (node (node (lf 10330573028832560971784) (lf 711647907975233552) (lf 8560172059089269456956) (lf 10330573028832560971784)) (node (lf 1107989974220161174) (lf 123151745138732) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16711950553) (lf 8707493781512778776584) (lf 16711950553) (lf 16711950553)) (node (lf 3244303) (lf 792723705108496420) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074117765) (lf 3539279) (lf 7010528450110397169700) (lf 11074117765)) (node (lf 30239724216359) (lf 819738698689380376) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115691421873) (lf 9371954895824997842998) (lf 106115691421873) (lf 106115691421873)) (node (lf 16443547813) (lf 87970325921804) (lf 16443547813) (lf 16443547813))) (node (node (lf 15944059559941) (lf 954852741401444376) (lf 7674692302657953431590) (lf 15944059559941)) (node (lf 59926403964965) (lf 109955994992668) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695947) (lf 1004392886252634124) (lf 1695947) (lf 1695947)) (node (lf 13503584176538450182222) (lf 8707908114877520871436) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 7674638256168252850312) (lf 100066497347638) (lf 9002866888664269963312) (lf 7674638256168252850312)) (node (lf 1089971177395601554) (lf 9150449838557864919070) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327135043605) (lf 1004400584847409194) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905708437720) (lf 6936714443421567451156) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1946378259) (lf 756683905322778640) (lf 1946378259) (lf 1946378259)) (node (lf 3825541145) (lf 1117002666804314156) (lf 3825541145) (lf 3825541145)) (node (lf 2056415) (lf 1044923083607834632) (lf 2056415) (lf 2056415)) (node (lf 3440925) (lf 855775199403425830) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 801730897383931940) (lf 13355835527)) (node (lf 57727112241189) (lf 100065759117336) (lf 57727112241189) (lf 57727112241189)) (node (lf 55531042054213) (lf 1117005965339246650) (lf 55531042054213) (lf 55531042054213)) (node (lf 15503777959) (lf 7674584201973245181964) (lf 15503777959) (lf 15503777959))) (node (node (lf 113810124955787) (lf 107215269134364) (lf 6936777505910978658346) (lf 113810124955787)) (node (lf 90673421238057828838834188) (lf 475164) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 129756332376204) (lf 950362884998135822) (lf 129756332376204) (lf 129756332376204)) (node (lf 16443662515) (lf 6125057700878335901710) (lf 16443662515) (lf 16443662515))) (node (node (lf 5704491029) (lf 136350381572154) (lf 8781496953679609561138) (lf 5704491029)) (node (lf 3825508373) (lf 927833887449923624) (lf 3825508373) (lf 3825508373)) (node (lf 103367511432038938879508502) (lf 1004407182319927344) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16779215084) (lf 6567833605142233874452) (lf 16779215084) (lf 16779215084))) (node (node (lf 10551960982613777399822) (lf 1143993478645399568) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 94905178124557991190806554) (lf 954863182198259758) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843423) (lf 6494019600652427411464) (lf 1843423) (lf 1843423)) (node (lf 3326247) (lf 1098971778305130538) (lf 3326247) (lf 3326247)))) (node (node (node (lf 92919001325703) (lf 3244397) (lf 7674692301558441803812) (lf 92919001325703)) (node (lf 57728185999369) (lf 9371900836136794882072) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503794375) (lf 9150539929242110165056) (lf 15503794375) (lf 15503794375)) (node (lf 136904835670185) (lf 8560054939110678544396) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 44531361882121) (lf 13087522846) (lf 8560136020396645777450) (lf 44531361882121)) (node (lf 34637770711055) (lf 1144050653250650140) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967695) (lf 122607358967856) (lf 131405666967695) (lf 131405666967695)) (node (lf 16443547861) (lf 6936777490517815869454) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671562903) (lf 1144037463741677664) (lf 1044939574134423608) (lf 10671562903)) (node (lf 31339772698647) (lf 9150449844055423057960) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 134154579509304) (lf 1777753) (lf 1777753)) (node (lf 8523817057) (lf 1062930883168108564) (lf 8523817057) (lf 8523817057))) (node (node (lf 123705863954585) (lf 113259361976336) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738356244511) (lf 13422362670) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892581) (lf 1044909887320424456) (lf 1892581) (lf 1892581)) (node (lf 3408183) (lf 104464342564920) (lf 3408183) (lf 3408183)))))))
set_option maxRecDepth 524288 in
private def p36329 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17a294ec53525391f4640f87d0a6273ff480983611f494c4629585eea61f02343424801911e2002986c8650f67223c3d9530b8e2a1c4430d53098abe1ebc44d884ca5af178c21381f30b9a1dda96ac5d7038a17a4430889b02ea105496a47c7a5ae1f1a983c7550ea6186a982c2fd226d4c0e06e8508a60314d42a752ff88d6152a97ec51f25f712fc26e52f98a6a152a434c86b10d14bde0e183e703a14bd60e892f3a54e1ec2978c1bd02ea4a840ee52efa3b20662976c175258d02760c484810af9026e04d800701394bae327862f0d094ba63318742a5cf1b2495652e582be4ad2971c15b256b14c495a52e1866a1f3c0dc886b10214b7e38992dd8bc61d343bb52db8b4e06ca96cc3ab07194b5e44d8860a5ab1f1c0ee52d38bca108c0c581f2a55f169c95752c98bbe4b22968c1c901aa07c2421c3bb10854aee2c3853125754b3e435881c908714c42c3817502ba06643d787b11136225c3e3884303ba16bc2a2489991362262966c0f1039d4b2e0ce835b032d4b262cc85f0a58f17741ff81c503b94b1619a836ea587210c44b882ea5830cd41ec52b38b4e4aca95fc15f03a121164478844a57b225c44e52bb8a8a066495cc843112e1ec295bc843112e1f2295ac545108a223c3df81d0a56707f40bf81b2a563193c3ba52af830606ca956c6f30df2186a955c86b0f9d4aa68f381d0a54f225c3de52a58f8e226c40b52a3837a471c950c1d1253f1f1c44d87ba898f131c2e7520d8bbe483294ec5990a9d4a6e2cc873ea53316342f45297839207ca118c03304614a56235854ca5270f1c2c9819ca52302ac36a528f8cbe19742be528d8d3e1b3a945c71f0eed0d06308861502a60d02944c6150c12015c12847b790d61eda943c62f0d050abe11382aea50b044c06352838b461cfa940c699055f02ac157527f8c5e477c34052498caa492293ec65b0d9d49ee05a85cea4a708a492952798b4615f292ac5a70369484632d869f242209521cac2290dc20e5492a8252a4ef1b8439f52758c5e19541448682a4e71b8c3af434384520d0a938c655051248ca937c6df24a149b60a6833b84520cea935c74d0ec149a632786cea4cf184492752658e2e168c33f8740a4c702c41565261808a05b2234c45508d1133e26785ce9053217c414525f89a2173a92ec14d24b700f40b252598902008a233c4550a7e119a92bc2290c12184412a925580260d0a929c011003209543058342a4a30534927c229068149362cb857ca49718c43424745808a15240b6473d8e7a159c3a24877911a21da924c05d04a9491e31a921ca48b109436752438c221b3a3c4c789000907be0f780e2a4831a842e7478b8f1621f4354487f911a21fa91fc75b015948a69148324a373088c8dc47b9899a173a3cac7950f7148f62e484dea477017c2be523980c615f291bc64f0d0948c635184e28d571aac18f923110f948d6111803f046948ce02e8250a46322543f85225849a093c0089224a45f088c11b522d802605b23eac8910fa91f66111863f046d1e3e3c787d88d2b1a5434b85cea4570c7c914c7d511221fba913c45b0b9d092e30d80230496186c0118721067f06341d1423b844618fc36f823b00160cfa909c223242536b61118dac8fc722543f152158502088c91382390bfe180490a5227800e002412892258c120ab2911c63f2443088c004823aa43f18fc90dc22324354876111823aa43700fc11d52198d320aaa907c223241d485e22b80470c8211da3f0c8910fc14856128921180220ab2709c4c309bd37f644688248d47088c0238641047102de35180b7055d37e636f83409b5b48446d68dfd06920d8c6fc8e13242718fc36f8341001608ea908c0430476180c31f8dfd1c260d2c6fc814d0681483e19d833d0016180c11d520d8b2a17ba905c21f009e0bd412152098f46462e44d87c6a30b18e43af40eb8abe1f2c447884e81d303a400880ea9c232d4450480cd1931380e70184930e6646126f9c72d0e5e462a6f6c04d0c8a090a6f3c495191937966f28de71bda0bec6f94de785ce0b8c7084de59bbe379c1778de4a40f0a7414a86350d01380e399872d1c0548162b18561015e02cc2e7520381620ac634c82b08d131a245a04833910e20ca900c5df0b3a14b42f751ff802e001c31e84768d132c2c3338b508d0f1a242ff8686a3fb0c5452a51fb8bbe14d42ca857ca3f3177c2cf85f0a3ef177c28e84bf0a11129605580c6893b129424e857c999b1a7c3684ccb999633342be51f58d420ab28f9d1f10d99473e8e781f9096f072401144b1896e159425851f18d3a1a6c2e751ef8b4a06d28f6c5a5036d19c644b88428cdf19c42fb866ea3d7211444787bea3d3174c0e785e923cf1ef444b8862a3cb0fc41de843ca3c7088c112829aa3c316742ef85210bd9477e2f0847d097e146c28451dd8bbe149c2f64dd59baa37a41348dee8dab1a7c15846d38daa182436951db833a47663e3889b0f5d475e2d381b6a3ab1f3c43588a28373070c1f583d8835f06e42b481aea3a702d415751d18c861a4436151cf830a071c0fc51cd8c621a028e5c6b323931ad430d51c78bba06f48e051c5874e0fec8e1c3350719066e0bc815d0335470620291bca37f46fc1dd83ab185546fe53883a714c146f60bd81dc815b02a405685cea377185430091b9808608ea8dbc14d067d) (ReplayFast.packedGroup 6 0x15129bac0470c82487298ac3f926b14bc63a68774a5cb0a141d052e38ba64f7a96ac5770e85489625f8508a4331bec39e5211a7a612628f4c5a30cfe12cc2bb8740a39f167c2f64deda7461dd244dc67f0961225e01b803b0a99016602c857c912b11cc97c48938c6e18e439d8577095922460c38022911f17649e5488d8b364ef2445c5d525c922262ee92f0910f175497148858bca473a441c5d723d122062c692d490871774421419b8b0e066a18bc31726e921f62eb9314846318b4118409d8bca027243dc225243121c6113922490df089c90c486b8c4e11a242fc2272421207e1358dec8557089415541df8bba077a120c21d0481090e10e8242854f087c153446588aa1192231c45508c513c62ec84f08a8b14c42a245418a6215020f1c5dd03c5076e2ee81da83c317740f0476f8bb61dba27ac5d909e913be2ec84ee89e717642794053903e014a409c81f10251fee40f87fa90a321ac428479390d61e4a3e1c86b0f851e36446878c8e9722543a5485d912a2222411c8951045216e44a887c8fd3221c3f447a9910e1ea23cbc88f0f2d051e44781468fef223c3fb47f5912e1fd2427c89b109d202644d8808902b20544424859902a21ea415c81510551e8642f87a08f37217c3cd48079106201a2fec8910bf91e26448878890af2244440474b91261d2a387c88b0e1d17f643785fc90ab21c42fe45bb90ba16ea429c8590b75214642d85ba909f215c2dd455f90a2157a3d6c8550abd1e5e427855e8f27214c2af41478f5a051a029c79700a500163c980048f1b1e3400253e38c8a091610e8244a7c305ec0eec5dd03b94f7e2c685e98bae17a29eed3d70c220aa49edc019249d4bfe2cb92fea7b305fc0f951c18bba4702958c5e325614c462ef9310a737169c9cd52978bca4a5a2f8c5e30be10e5632e8394a49308949245263844e498a919c22524654a461139290a407089c9014df9845237e28fac22723e91b5611386d488ef115c23b46e58a721b928e9c22723a5055629d81548473088c11c4235844608d2129c22504a5095611282548553089c15445f38bbe17ca2f6c5df0bd909461128250849f0894127424d844a09322a9c5350aa5153629a854c8aa314d42a845098bc214222fac5df0be9122622c8488a7af089c15542ad844e0ab2285c5e10a15141e2f085068a1b1784286450f8bc2143a3bec5e30ef91dd62f187748ef3178c3bc433d84520cf28dbc229236d4f560c191d683ef17940fb41f18bca07c20f9c5e503e507d62f281f48eef178c3bb477b8bc61dea2f7c59d0bdd4a061139280a4e3089493840b7844e02da9e9c6630e7907e62f281f8a76316649d853d1838a4f3e1fc93aea79b11fc2be53cb83b616dc27853c9802605aa94cc58d0bae06749869298a78f12fc26f53c58c161a0a237c5350dfe11ba958c71d25614f0e3a6928aa783178423e857ca77f4d0c3e453bd836606dc0b0934ca5a3179496853bb894215f22f7c5df0a4e17ba43fc7130e85209643f8824a773060c0da40d581aa036401153b7815e072a9dad2f503294ece295820ea7631bec39f53af8bba05d40ee53ad8baa056c97b53ab948e056c5e553a98a264e1a11bc223046d4d965dd8b57176a0f9c1fb936507720cac88f53a78f0a2f529d2c15703294e2e9c58bd6a7471d443a7861aa743147c26d52cf8f062f5a418c88f1061150e298815b25ee47ac2a147cf8f9e4b3c21e538fa71e10f23e2c81f0f894e7e2ea815b032a4bcc97b539d87c21d8295ec7bf0f6606523dec7bd10c5202e95e880aa5c31d240e192e123794e6e38b8742a7331d2420993248f7b225c3de935ea607179423e852326054e5e189823f1f6d4a2e2f2842925154e560628022a72714c42a153918baa4d9a9c7d2a710314e363499338a7171e045ea53898cce2ef29c3c47b09314e160ab854f8b32153a95ac5d525694e0e2d3873ea7031d0c329857ca6ff1c4c39f4791800a217c3c8537d8c5e186a9bdc17503314cde29a9336a37b177420f91bca6f34a9c3d2484990d621223d5c81f0f554dde0ca87a78f661e9a41bc89b106d4dd618e89cea3bb16748ee42b1815a00d4063419f844e0ac20cac19f0ab2065299ec5df03fe4cf29b9c5b90b5a07429b8c76b22514dbe3d9881a8a9f14d42a7536d8a6216140af86ed0baa151297fc53525fd4a5629a9294a6d7199c2c7806b08f6145424c53698ad215ec39f454b82c6008a237c46f0a954d9e0ac92ba8a9f1bec2a7536586222e82997c587265d3756854827f1ba91ff61c787fd11361ebc0ac81988fdb221c3f6536382b607429b0d2f303314d7e0e183eb02b207429aec5790aee0e7a9adc4bf0b9d0e760af85d50dda4ad21cdc39b0af60e729acc71f25b94d5e0c1859b03654d562ef852b0be54d4e27f80e8a6a3177c99e534f811a47b29a6c08300f6008a9a5c5e30e9a1c7c2128776a69307149a3c38d07b24d163ff9343912e202a9a0c89b0ff94cfe19a914ea67b16842f8533b88f6213644d884d0abd4ce638c871d0c354cde2cd854ea66b0d347d15333914220f6443883ca66301a40ce532f82b60662996c5df0be14cae38383ad23854ca62ea815b264f1bb495d5325866a06e2991c363032d4c860568022a63f1d3c3b0531d8e2e1cfa98dc55b032d4c660348196846f18d411b5317838e008a98ac5890a32)) (q (ReplayFast.packedGroup 6 0x4f3e0349298895301a4a1b449f8952127c2be46538ca619442be539d8ba21512962c3e925894d1631f8700a64f4e8c966c63128cd4aee31d921ca42317942f18434a3b305e40cc4cd580120ab2424c0d119a91fe642487f8976305e419a84130e164e649a2838c974f0c7c3f1c7e30fe103860708bca96270564a5140e181c2291a457d2a703a503865dd80e1115e2ad2521c17528761f2c39787b3265d22be2c3815b040a08344e78b1902ea2ed4457943b0f961ecc0cb8069139347745de48af97ae4d2c45740e181c2291a24dc1d10f8620420b7c7c7293105a60b7800b02d10ece1db8b1281c3272455a8a4317762f3ca508bcf07662eac0ad85d50e2e2e9c10084230316126c4e783a30bd247642888517177a2f142d184bf08fa477c283874301c2193c33f8250974f2f3c1d98bab02b617541088b1902ea2ec43738ba725760ca4a474bb182ea1c5c39f85a3177a2ed4a1d87c90f96462ca5343b3a94205e40ad85d5176246f458c8201139e47645de83b30dce52a21d9c91512261cf433c86730cfe2ed49d18b5703860ecc0339496976305e40ad85d50f921f2c8c586710f6621849c98545265e065c2f486e70766124439e8b570cfe2ef24e4cab514862eec0ad85d517ae4d2c5d58179176227245ea4bb1a5be52bc5d8844316321b9c5d351d980d221f428c9210975f195412a4ba7837a056c2ea8545110e21041f0918b279e11225d2d1d9288d2c76004809491e705d40de858702b617549e985451082212c8c587c5259a076a457c15b0baa081445788f311ea2c4c58e8179292a2c6c4e4c3b7264d22be2c3815b0baa08340de8175115e1c944e4939d175e2e9c3a68ba500d24f4c373872f292f1d841f093b4a73b05d40de815b0baa0edca1f92bb0f5e1ec4373918b254e511c0e88bb9256f0f8493549c982b61754a4b89c913a64aec3d8874d256d2e9e2ce8ba6a56f1b9c953939c915f05d42c3815b115e4adc5d691dd177e01a40cb87af2316511c5db52b782ea06f42c3815b0baa167ca5c92df17620fe437388b183ba4adc2a248af841a22bc45889d113a652562cf9494a96f1b9c9bf4ba7a3ba17b45d285110a3a01a4a5b8ba6a97347742f68bc10a2214740348bc7296f11eca1b54b5817a1194a59c82b000952c601f80c6a95b0eac5d649c9939250fc4e8549793920edc4e854678c5e1d925d8d2df088249aa24dc5d510c64a9c338849b17621b9ca334bb183161c5c21183a30baa1cf439f85a3148252c40e183e1257d126e43287b31062218c33892a703161c5c21183a30baa056c2a286e70e7a1cfc33185a329620f840e881c31396525c5d894ad093552c632a8765089218bc1448684a95f109c96f54ad80ce01a45ab9265176152aea1384f4a9530eac95d52cba6861ecc0cb92cb033a0d241ec521190c6484443254a78ce21ecc430819727261244a4c54a580d22ef2a51c3ab033152863bf8bd4a93f4d043d7549d81a2076aa4dc3f9089101ae035810aa93317442f45497976214645d954958e9a1c4c96f877508824dfc3a187630df21bcc3279488a9271ddc3bd937f0e861d543a9864f0c62186aa48c41503bd523e1df8b568cfb19dc33e861aa91b18dc380548ba31650eaa44c6930c35215642a882908c9510e066944309e5521e33f8742a90b03340ed543b838a50ea521d485148616345e454858b0e160452247d390561f4a364c6cb0d92186a3e8c7750eee1adc1fc87d109e946f60de91bca90706f40ee483f891215f23e8c83f0fa2077aa24d44903b552068c581dea8ff0fdc3b146a589821a92a3ec4c309c151ee0258004a8f3029c0635477830606daa3ac47d0a0d51ce968888ca8e3472ca37d3a30ebd51b60de81d0a8d715ec0d954698c7a11daa33c15f0a89519606681dea8c711dc31c84dea8c3017412a545f8f8e17a2a2ed2b10d09516e04581aea8b31d34a2bc7130ee9515604581b6a8a719ec30d51ef812247baa28c57b036d219e41e8866a89f05fc0db544d8a8a19c4a25c8630bd151262ad84f0a88f10440e293e0a88b1c4419e54438b6e076aa20c057052d4c3698692e2a87f05e41db932ea87b10a40f9543b88324ebaa1cc897053d50de0ba80cd032e50d63d9883aa63711ec066931b10754f4e9e98544a63720c424c449b8936126429f931aa8231644373855308ba126ca088496a8671724270543184921c84330542f807602529ded3bd032950b602a8094911f05d4066888ea857004c0b254298eee1dd41fc86b703c213cca13c83d0f9950969d185cea8474b54259542189b6010423b539da73a0742a0fc03d018d50769b692b90329506e8e594198982136a2afc55f10661262a0bc6ad282b216c43a5413806e0252961c01902c9150624d92c30a8120ee3e5883b111d50462ad87310339503e2cc854f0df6055c97c819708ba156c24b540da7461d82a05c4c309b950260bc83b70339501e31b874091230634448540582ea06f40ed54038eb6173aa00d29f03b54ffe2ae8196a7fb214445153fb8b2a4cb29fcc14b03e14fde0c28022a42319c441887b30a8a065c373855b24214fd625f8506a7e716dc2784155830a05529f8d2c3092d4fbe32d8254a7db1d343bc53eb8f2221529f4c71f0eed4f9e2ce85eca7cb06ec2e753d3a572065a19fc247067d4f2e2ca85eca52b165c94a53bd8e5e) (q (ReplayFast.packedGroup 6 0x54fe1e1859302b24dec06087b1254e0732a8fd53f003a547aab5d34b175555969a58bab2aca4d2cab4830f17c5479e8f381d2aad34d2c569934b13ca01fc1f092dd2696081c1008c212ad22cb452695678b16559aab4c74d0ef224e42c5950b03860a8c596841521c243bc1a3834b078640fc4458b7714b9559e1e1817529b9559696f934b1881512e953944aaac70a8c0e1841501a2077c86991050f920b4445747fba6da057c42587fb06e5550e1519542aac3412484a82b920b9552e733909505a24172aa4c0b72a771a7c8e9d1d30b9d2dde2b382232a26487430086052a7d01fe9a58b772a9201fc3a6877912723084a9d8be2aa7f1d3499c86ff2a7e1d7a5bbcb7700fe4b742bd874d0ef24d2caa5555d857e3cc2aa5c3ad066a3ffc1c18bf11f76106ca3081f7166955265da934b00fe0cd45d54b77a5be4d2c5bb807eaa870c2c81b553b85463f3c1a3834b06923e747ef94a31e41548e570833515a953ae208841b17e5532e20a8be4975b3ffc1a38fa697470a3411a4b7798820cd46374961a9d62cba4afcc6b066a30f203fc74d0ef201fc49cc69f27ad245e0e294cb0822548a03fd34b2a161d343bc92df2a8601fc48b8b57175a0ea48a790dd2a922e8a48bd34b2a162ddc03f89169233558448c82bf057a3a7a48cd067058a395248bcff91f9a0afc1628fa1246a38f203fc44f2a862ddc96e85672696542c2bd874d0ef24b7c194955d036e06cc044807f051a245c48c953b02da25844af894d298224e2a9dc01929da031ca9d954b2ac3439c81c82d71ce554ee6118bf3166e106c7fa49618ada159c3a685e32a9a1d7c37f854926721a74270491992c2253ca60893a922f246448b953b29da4a5c011555d9fe25574a56d4ad14915576aae955f94ae2984a608a6aaabb0eac6118be505463f32aadca49156e2edc5e88bad2ab305e4aabc58d29b9554eaa9955722320acc833555785720afc8255555803205b2aa9d0e7219a0b2c81c5551976a536458c5543a696542caa18ff0aa9f174c0ac93b4aa3f159ca9395332672005ca8f554d815a540c063554985e60be485694611df9550e7e69543075a2f8aaa1c3ad17560a8c6104a3faa6a0f0c1d68a3f0546296aa9ac3ad078629325bbd34b16ee542c7e64b778eba1d343bc869325ba4d2ca85871d0af64b7c22795432a564a1c8b5832d2a6a54ecaa58c2316ee08b4aa2c3a920bd550e3a68779089e1d7496e85672696542c2bd92df2a8606dc0d98293011245acaa29548aa970a8c593946717c95526349871d0e32159c35a91c92a66115caa3d2f902d9551648b895f054624e2aa1c74d0ef21a4ca85953f02d21ad4a93921d2a835504aa1906b06c63ceaaa1c36106be3ddaaa0d1591ed60dac82f516baa8245ac3979152aa831ccc3969158aa7f159ca8392f90c7254caa9cd5391caa0acc743553d8b0a0e72a9dcbb7175a519c58d5539857a0adc82555378d26497c06381cb2a6b54b40fb5533803e008499c55319ce64334a97c2c9207154b606e86d0aa5718ec9175529807a05b2a93c00d001e4ce2a92d5271ce63a1c15982b91caa549474f5527aa4e0af415b82c52096549488c5527a19a0b4416490e72072549631d95132439548e3ff934307a9518632d946083af2ecc06089ec839b07342d781d6aa431944391551f82ca008c22b854caa3b13cca8dc5ab0bd1545e3bc877b0e3a4c1a0c2c579030a0624a8b8508aa33109c06a551781be008aa8ac0430aa5544e02180470a991df612a871d0cb61df2a88c085053200fc0a045b18f9a20f43e585dd019a11ec3cb85b109e1543e2c98198aa1b1654a83d2f92a0e4c02a85c33d0dc61b843bb5509a6024be40a69507808a0592a82c7ef0649540e01e80410a990356a7680d4aa034e8c3b15241855a02dc92040d581aa12dea7681f703ea062425b54ff807e4aeaa7ec0a701cd4c36986932ea79f14649e754fb8b92136aa7cc719239553de43292e281b7121406d8508a9eb0b2c81f54f38efe2882a78c6110e015336a7894cd06a60d3c7d254f19e4a3fcc1b28fa0a9df4efc1ec54ed838e06140f954eb866a2cda0aac1c702a953a619e86e30dbe1d82962c75f23931a4c8e447f98a8a1fe496254e785d61dbaa5ac0bf29690dbe9b6815f07d60cd41b754e585920b5c7b354e38cd601cca70c79b10f1537e3bf8c60a9bb05642e99361a6c24d7aa6dc77f150d5366a6594cf288d523696e874d0e321d84a468762a7ef06249fb52ef82b6161c0de92eea9af4cb42b3856925ad53562138776a677176499d455f8bb211ec2af53678baa05e49b354d3837a4ebaa68c59300d25022a65c17b2995204e40987aca99f4aac40154aba956078aa66cf29069a3c72a65c41126554bbe0bd92ef27c1532623d84a8a98f15141b7c7f906dd5316a5494c39d2e0af486d54c1881e0a8c87054bf97de1dfc5fa54bda1b61cb486b54afa95e52fca5e90d105a639c2a5fc2b305920b1c73b54bd85760af474554afa95e413c72982c1206d52bea578e51059a40f2a5dc2b305960b1c88054b985760afc89a54af856e0ad472c54a985660b2474254a7a59a1a043058700a793001c9e454a38086528631f921ca92f525c21084171651525e58f841917b1523ea478413083e2c82a47c41b081e107459c546788223fd2a1bc6ed18654f4e0ba92ef275d) (ReplayFast.packedGroup 6 0xd1c8764b778e9a1de403f87630d26089c156801d0ff90f2e1e583cd16ee0b4c49c8e7896ef24e481f4b2f8a3a17b2588c20b26592ab64ac895d0ff91fee37687fa93a34b3434149cb9c720aec71a494f87a23ab416282bd232e30cc83d48af85ae40f23fec07f25ba159c3a6877925be52343b1918527191cd603f92dd0ada159c3a692df0bc65534a46441b847e103c151909e833322bc3e4407fa5be1cd40cc87fd13a2106c4e5807f129e0cd410389f1061e2fca4e8c335176d1ff620d81990e6a4b7c3fe89d1075629224e8c7fd1396106c0cc873500fe11149a5950b25ba1c7438c856d0e9a1de496f85e313a20df4597820112722c4474c80ad155a00340634b118e3a1c642bd9099044a51840fc81c9155a39cc16482d1207230cc8734aad818e003c01f91c92aa527462b6874d0bc62c4415982b920c630cc8b347fd9396106c0cc873500fe11149a5950b25ba15b42bd85670e9a1de496f85e303fa081c10587fd13a23a645888aad127239ca588d54921c127465db8ab7163627445e883a9038605ec20885d316ae3a7407e94cb1bee16240488bbe9397106c0cc873500fe11149a5950b25be272c5db83ab066a292488b81fd08222c6a4e5c41b03321cd403f874d0ef24b7c9a589cb03fa24e44a7950b25be0eacaaf49cb8836066439a807f088a4d2ca8592dd0ada15ec2b3874d25be178c4e5911716222cbe1d58a6b082228ba588c2070ffa3a1c556ca5b08222a6c06089ba94b72b8406089f09397106c0cc873500fe0f8496f934b2a460ddc4b081bd27c21f2495389cb0416257c2e9834928d9272e39a841b25be06644a7c335075629aa20dc1990e6a01fc222934b2a164b742bd874d0ef24b7c4a7841b22264484a918383214651844e594eb12c1272e2228ef522260f84102820103fa24e40fc895f2aca06ec2e98a6b13e216340ac93b5018203e4441494f976e0cd48a78411163608140fe955a88371cd403f934b2a164b7438c856d0ace1d343bc92df0bc62ddc4e5841b040207f449c8aad14b655344a74aad87a22cba52dce7505920b4481d8c331cd5106e96e874d0ef201fc4e585e30ada4d2ca858b7703321cd496f8961155a081c105841a9397296c877929113952ab62088aac883715b42bd85670e9a4b7c2f182110ffa53ac4e541998e6a01fc222934b2a164b742b6857b0ace1d343bc85e3033207f4103820b0ffa0eb4962841b16ee0cd458889cb9d4a0b2416889ca96233bbc49c8e7505660ae472b8c331d51272e8378c332301106e20d933f081e1044588441b95622c544e58bb302f606f42c585d329963a9420d8b9aa99703cc0809345a8be076a962d50b1d12444c8908335176a3bbe77780c1136a106c4ea4eef9526106c55e4e9985720adca9c8c331d3d1ff605680c7006a00f40da438585a244120ccc735075a066439a934b2a164b743a6877925be0e1455687fc9cd724e48794b77929a552486e4aad955a0b8c597894d17352cbe1718383165e2e6c15982b9056e2ddc83a86930eba268c83c816906ae3cf25bbcb7702d230cc7548f7f007e0d5c90e863f231d30ce349863b2a4e4872618d02b217253fc7354b2f844a088c48882b320552ab65568225044e426c1c190dc955b1c6449c90dd0706426ca308eef05da2e6c4a78b77134640ec34982cb21e5253e0b48f5506ae0d4c87b934520751ff63fe894f21dd1ff63818a5b14822ac45cd859302f20b843fe43858e6a4d2ca858385267d296e15982b9056e28fe8379181147b53fc752494f8ada1d343bc85e32a910e160cc873500fe4d2ca858411081e0e1419a894e9347159c3a691852a3d253e86e894d16222ab451e82050b2605e4a6e8b9e929b0acc15c82b720be4554a7f8e98870b1d3449c877883331cd403f84452696542c1f0874d0ef24b740cc8385127255921c2d34b25ba0f8403f84450e6a06642b6874d0ef2178c51f83852a92434a1c2c40f2a6906661d6950b0e9a1de4889912107060e1485194611dea066449c90ce83330be45cd8abd149e164c0ac81991ec21ec40b492a716ee073415e904c8e6b01fc22283e125ba15b43a6877925be4d2c2f189a32ad625341058205041a55244a78735159a278452d80c1078605647448f6114c302b4a0f4735a5be253ca85956507861cd43978a17078626442b685670e9a178c0e1888b01822974aa68a3f1ce1253e56a8c2314c22cbc4f381c302b203040e687bb2316532c9d7494daad6268c03f84452696542c1f092dd0e3a1c642b685670e9a1de496f85e318662b5461e894d1846253c0e185d3258a30dc8c295490d924ce4618869317ca0a8cab190cf219a2cbc1a381fd16ee40da962c94f129a16040af92b50dce4b12619d56b134601fc222934b2a161d343bc92dd2a4a30cc60f5525a69654946104c3387c215b42b3874d0bc62b440e18c332a924614ab48be10546433c1a490cca30b1bfc8c292f8aad32f8415190cf219a3d441a391b9206d50de89f83d1223930cea1b8c330b0a222aa92d56b134601fc222934b2a164b742b685670e9a1de4ab48ad301de0f843a685e30386174c06081d30f7e21149b68c352a9a5524a928e7107a23a32ab2d11322420f4486749a3aaca01fc9a5956b2ada2b4455d820d061e268aab6c07f2aca55ac1f092df2696310461d820b040a083452f8b2d13ca)))) (q (q (ReplayFast.packedGroup 6 0x397e72f8e7ca61f0a4c3068605261d4a660339298a917522c42055b1845622bc16a938cab5f0d1cad6d5ab21e60b2c86755ab85660afc89348b18baa22c2ad0c71f2b41519620c9464ab53115c22c808d0b4a12baad3ce891d520ae473a557f851e55faad2c5990a99568e2d3853708b21c5cad0c1830af9567e0bf92daab3b0fac0e181d0ab37109c03f47bd8f7a4b8aacac15d02b223920b7c16f03b922c60af81bd116135961f88d64aa8b115ca6e549383160e8aa29c5a3290d35960af85d52545358e2d3937e9a770cd4aa24cdb80fe109c619c74d0bc616e622d85370042007461944c581ae131428443d78a9211da1eac3d70b720f525e1c67528a5221e2c38886973f193c34d861a973b167c3899492939b16842f849c7938e2e7406589cc938f034406689c6962f17842ef85e5162e2f0c0688b9e99b3336469d8d6505fa336a660ccc11ac64a04ac9d5932b2a35141638d06ab2b0ad4aca55939ab6342c15d8d3a9ac7564cacd82c705aa358aacdcd0b059e348aaccc9f3082227a2664c2bd1991563e003800901d934e6149832c9a3f3064681cc11199f1dfc60b4cb9999e0b4c693481f85524f5c004958e843b087440f4cb39966340c68f826b196132ce69c8cb304be32e269cc25d04ee34e2acbc227055a184c01155958566345aac9cd851ab60b2c68b5591807e2edaac7c601047133fe67f8cf8ab1b02ac1544cff99fe0acc67e557f8c6a362601f82389997177c2ba85e50ac655fc0d945719a3615c42b985750ac63624665558b9aa60b446be5589823a03a2ac3c655049d3306ac38cc119920b1c65f5587ab0e342c1668d16ab0f0b241698d5a97231e0c5c85585838a4ebaac1c6350522560601c82389b130b5c6c44cb789d227fa65accb72b02342c1398cb4ab0309e41368cb0996f354c689826f196d55fe10a81230369339634682a699bb2bf457b877f15f5335e32d824e995f095c66e8cd704ea09cc6728d37195d55f602e824ca3a3045c2284d8b8bc217944ed8b25019a3012698c4e923a134be1c58d8b1a62354c12d82731a5d362e1c582571a16344c13082791a0634dc6584d3184ae0964136826f1a6234dc65b4d2f84ae0e2c6978d371969357e02b82509a93015c1264cd999b2352269bc05719cf19541284ce181e60c9a5c3c5e10bc62e5c5b286bd170d01be078804b00dd0bbe6738ce105de34da670cce11abd339e6738d8b05da3592ab8c5df0bca0852555caa50f062aaa6bdc04d2ae134de182830119b635ec6974ce185e20bac6708d7b1a6d55ee32d8250848b01341224d499a920b9467355758bc21794aba5579895614ba696c691054d33662f085e505ce0bac1788d2d19b2017405380ecaaef013c1819570aaeb043c0744b0388261064581557396b62da420c8b00aae3192c12146ab8bc2178c36945f78bee17ec355556f8efe2772ab6c5e10bc61a7c32d86d6aad7048c14a556981621b52ab1c1bd0ba6073aaafc517170d556e10a813109bd54de43094998b02526242cc8590fbd54d632d92329af717842f280b100ba03b21c5c38b1af6354c1388d129ac3169c3a1438b8716358413a8d0a871709b413d8d1e87130e2c2ae83888133168c2d38098aa67018c02e850896ef1a4c32d8b768d5b17dc2fd86acaa5b01cca93c82b0f3954961d58bb0a62316841049310aa4711ec28984f0aa3f15ec3ba87770cb60e5c12a4f7b8dbe0d0a7b8cf711ef641c41a99150a0cb0d7c1a4904a9ee3547c7b8835f20c9547e1a383491e8953aea75835f0692419aa75d07506a64552a6ec5990df64be2a03c47309b5268e31794068ffb052c05780228efb01743be47c78aaa156c2f487c703b911360c58423040207da0d8c59b0106058c0d843cb9d16413c16b913480ff1d3422687fd25ba18143bc89a3089a1ff40078605243a01fc22687fd001e00741e5844b018e04a422443cb80fe11343fe92dd00420f2c38c934b29ba0d0c82054dd889a24543fe54cb89a617b2226d4cb1226089c03f82290446007c006801b07964b7438e856d0af61d343bc85e320821d8c22681292a6d532e113822304520f2c03f948d2082244aa46c00d0036031a9c4cb5727122f52a26c5090da14106820944d21be0b4c739544d85760af474d5041a07241841608e549cbf397c83f82bd1d61397e16082bb1cbd39f687e8e7d05a64102457d44d115e39dc15f8e58915f0b14457544d9d6a420c15e9100a71b4e3416082d320894e3674082bb1cc54b1621b820701c14726089812d0a11427e12f8265209d42661e890369ddf079405780e29d331d343b149a3844e1a7c4d182ac9cd739ac74c910505823aea74cc2c305b239e2735d19721f20b147564c338396173a5dfc015002e4ce25dbc63b04712dde27f86d0955b187435449a3803a4ce24a7c581289924463998ea2921f1ccc87641f383fa07ca0b7c58102dd1cd61f5888a879701fc96e874d0ef21d8c349856725be52348c295330ada178c1e587fd1346007422d85cf039607f422543cb87964d2c487833512210f2e03f92dd0e3a15dc2b685670e9a1de496f85e3291a1d8c8c286932a660f2c368851f097e173c284952d276d113622694af040202b40e5925e87972ddc96e874d0ef201fc3b18c330e6a2ab41e5894f207a4b743a6877900fe2ab43b18c330e6a0f2c4a78b771737) (ReplayFast.packedGroup 6 0x81ca5c554d850e113aa8ec15b1111525e0e283ff03bd510e0c187172b9119e61d3843c8ce719e4339930683c307840ef85592d01225641b918b288501ae18e806a8aab1f34a8e883d0aaa13d237ec6fd0b3222529cec203292d224e2d18892a4af16049ce48d9821e2362929c39124a6495c15654658a6a55322d8c5150b6115062c18540a53314646434867877e4a623e3c419038a033428b94650f8e219ab5cc6fb25fd5ade2cc86fb26394b562b292d4ad6b27dcb59c783141554de32d928ca957145cb579536a8531ddc1fc80cd0a2e16bc2ac8555285216dca5556b185120cc2b57c5172d355ab606885aead5705744a756a98cb61b4272cc2d11cb1361e38a8742997332e46c356a797860a7ab52c635237157663398742a6475284aec921c833b4c8c0ce56a397860a72b50cc2f01a22f8a8f4c06523d1588eb118c74ad3f147c09d569d802e007422c80e30a115a6e41b918b019a4fce0f081df0ab64fcab4cc17503c158d60659634abcb148caf2551b8b16546ab4bc31517e1489e29b9226ad235a4463a569581e23acab49c4e109c612fc297564d83065932b48c51913ed5a3e28f968d897e142ab22c4bf2c8a143ab45c517185d4d6e2f0935aad13135c2688506ad0f208c43a5443819a510c2ad84f4a9230714a485685897e146ca3a5683861e0a8c867551b87864dea433c7cd231620f4430951b09e116be3ba87770d6e0fe4a8e81df0b5e16dc2f4886709e55a062d785e88ef71c7c212877aa8930334a24551d8f9a462c41e88612a3952460659490acff15bc0c09320acfb120c2be51d5a3aa078aa28c56728a159ee1f68bbaacf3056c2a2532982ea0f0c994541b801a007c0b2467d8a52023c97f846b0dee12c433b941b0cf9588e2898c78a3c7588c8f1567780162e06301924e96f72dec3bf8b80aceb0afc7e85673808605b2b38d2b12cdf1a048e6875e87af01141eb566d85ae3fb2b35c64108ed1f7e40a87deacd3010c11a56678e0615f2024c5a502c601221d2c229044a0e92b32c5f10ace4b72b31c1bd02b24f4ab30c2631af5597e1f88a1cacbb462c963565b808657bab2cc05d04a5595e979937aa44b147c912565598a6144c62e56538d4e569c16282d1219d476e0ba91db03b5594602a8022a8c7518c26e564f8b56074a906c52b24195936218839eac970c5408556498c0a008aaecc4730aa50c5e18b95d91385591e06081d288e30174071404988e2225ca819513009147f68fe8998a8274f24a0956458ad6173ab21c3c727a517d62d085f4ac8311ccadc5481a902205ab1fc5850dda06f4b1ec15f07e24ad2b1dc40518414f3639093ccac73225c0da56378e9a10ac3bb51ef830647bab1ac315021158ce2b68774ac631654980525988b24962b17c71f0ee958b604786818c5e1a02b15cc1106222e3a3c8c7910fb958a620483ff17dd589e9478252ac4b183430b87232ac1588e303860f0d015886302860d0d01587e3298680a4930a54924829eab6b183422c861308b656d2b0ec0a72c370154071561987460e6c38d924eac2f3e441af908a8f4f4ac44e843df8f4e042a110c21f04420f7ab0ac0432575584e05380e2ac230b24754560f849a093c030928ea49b511c5b8448189024932b06c0b70b9d307e60f8419082230fa60fcc6d083e307ab05c5670ad20e82b04c29f052a19548e644f989f2173ab03c5670ad20e7ab02c0cd09e15666acc8419083e2782b01c055012557fe21293e8a00b57fc80256018c7e3622affcf31032637020c3c39b0746061c92755fd85460b72afdd4eb1efe3d1cafcc3471ee557de38f877aabeb158c2e755f3908a214aaf8c7f706e557be31f8238abdb57b420c842117dd57b6636841518295106a20829eabd71054ac25441a8820252af4c3f900fd579e4a3894b0045579623e84c4abc7015c04b54f18c0253c2af0c0cb03bd577e1f495dd85460f6aaedc0070012038aaecc31706362d5aaebc0ab0045575682c948f21b1574e15686012439558622c85370af9199e5758667154d46d6ab091b505960acc88851b5a2960afc86d510da28e46d415c910caba33a5c29f8e26a217574416882b7221557468a082c521a9573e2b0856f036551ae2b3946aab9b54ac917863f0ebd572e7188e230596389aae4c229044a0e8289cc56d0a72239692783a0870b0adc1c248e3a25e44e429f8f6291b3015401a809680f3238c472802280ef236446b8022800301dc0008078a973060ca2a54978a4a17d42b285690a12172c0f84917866a245a589c1791625224e3178892929f17444a7548f856652e2a36d49728131d9ca4751b18b265022299c5d328d9051e299814683370eac0cd463d8bc646c21ebc63d07ad571e327928683e705fc0f9551f80c2547a5d1c0391745571605882a8a87b167c9bf4231831650f210dc21b0461570e2ca854c9623168458854d7840a535a237c59708dd5256a4a91f8a49b14d492655c18a2611ec27755bf83f605fc0db92d1269946c629b84590b4e1c4c2be5095a12a46c41ae836720e946c68bc91b106c2420a84ad18f212a0d648d855bd81161a12addc5730b9d56e62ca92f8a30f116c30984590c1a1494adc51438e263582864d1872286098486455b98d9e141aadbd5411f060d1c7a555b58d9e143aad9c28d047139f62e687628967115c22c85a50965)) (q (ReplayFast.packedGroup 6 0x1efc04e87b30b464cbc3948c40ac774804b79820d165a30a42ea8c212c760f9ca8e5259928e58f492c8c34ac7b11b494a80492d5d496623685292c7a056c92c8a5eac7b16042e985292c7a297c0ba978f0f7e1ecc422932f032e59e49c980650dce1cbc22e8c410b461cfc2bb84aeaf1f174c0dd978d83a25e1e1fa8baaac7b11b42949259a4b254664a38049186a4c4461d85a5040e2b4c614858103761e143c18c4118864dfc981c6e72c7949664a3894b0b811ff63c28c408b83169404685cd0b8206bc3fe934f2cfe04e2236c5cb0a5211b4a8c408795a6174c61081c9038e172c2e381bb0bca251c9818c2f2f0e17a4288978b0f761efc44c8845010e30a43c287831882310c2d196b90e2630d42be939324b21174a8cc0c509b9021e2e59303185e30842e68947129608045f1978518865354a8c85670aee11b404384aeaf170744bc4c3ed17555e1e6108ad310c2218c44c92a725ee30a4acd8be318865e1620b86bd0e921dbabc1c42117c55e062d184b4add313fc3694b05960a105420b8b0e960b2c142108b788ffb1ff40c096e8aeff15f425081b6ad7f08a4112839a8c431884b5f40038c961a4417b8002aefb110c198577ba1fe430417a8f12aef3090c42c8668a3b706f406691daaeef11ac26d5775812247b28e9c0b70d32474abb9c4d30ec95dc637b83eb066a0eac19e914caedf10141ff8c22aedb0d1c8b7576b852606babb4c17f03e1078e2d881e2aecf305c18a8a0896532cd419a8b2c862f0c5c5dd8b7d063227da590c0b301cd2c7eb1d8b2116520ff458f4b2187f6100c590576590561e7403855a18bc6568202cc18100b158ee1ff963aaec73e7c7e582bd1c755d861e882f307062f62b3fc17d2cfd5d7e35e8bc489f307b427c575d8b3e5d6e29585ecaeb3125c22e94dcaeaf05e4589815907e21ebc3d8884d254e16cc2d481d0aeab168410494b8aea75b3449c8774aea31944329849d08ee166434352798d0a1a0c38b9278a91f5d44a5d948f21a15d468279083057240f2ba7c58702ea06f40af96cb27a60d74458574d8b325c8aba5c0dd08995d2694f92bea7f305fc0db95bf02324fe2ba3c27304ce40b2ba2d0bf04b641fa3d3c74d0f4d5d0e1b3905eae830d448ac573fae7e0d2c1b09060ae7f41b41aa914cae7b0a3c11b573b8b461a12b9ccd610c62358ab2ec5592cba1eea95fc5d5257d5cde0ff85f4ae6b169ca4352a387e2174c951558983d656223d6c47b0b26157c3d687330f2a4cc2b99c717073d4efe20a95eb277e5772b75d6eb03ed5cc610291f8ae5f05b40da55dd83860fb4aee572d90024712b95cbc3052d4cae995949f16255ca60318250ae4f14e42be5725a7aa4abc0c185a70e261d349bf945727361bcc37c926f0c9e186c1d0828b25115c8e3b0873d0e7e19449d14081830202048f6491787d2245ab90c6b30ec54d860ac83bb26c15c7e1d387cf27c15c76317873c90ab115442a571b863e1fcc3c79576acf70f9cb3d571989b2154a1b4c3691e52404c1b18ffc86d30da4793835d1e690da61ad8369200d5c5e3198476ae2b124423257039d9a3e9c17c8f9cae035c04b81538d847e3b3a8b0c0c7015207c2843c0110012025a7c6cfe504b23ef2457d087115e3e341b3834d1eed421e8b0938d210e0d5c830538d869e0da483551619e763cfc1a88f4a9f1b22bc7b683551f1922be1b5836506a64582049c0110012024a153c8af271a0b641618e508007090c00182a6ae2717340fc5711881a22228ecc3af23b114b629693e6a6631644998570f8e1605ec0e283e90e920cd49a3570d80aa53f2b85c17f036e56fcb84c11b038e07c2a05cf2724da3fc2024c08d0b4a11ac94a8529009212bc0b092590186502ab83c9db063a2fe2b82c49513f95c0e6418ca70f0632b2b80d6ff190a1dfc64056ff8f021e1465456fd8296072ab7ad6f517295bee11182250529558e3688774a80306f4a009562a68b06f42c585d32689512e2c585d3289614cab7ccb952def2e3cb7ac77f172d5bce1019200ade30a7c14b805704a95bbe310849300025bb6a938464a5af07f40bf871325ad5bae2d396e9836e06cc02a80370ff95926111964904715b9e31a8238adcb07f4227509ba166426c16182bb058230c2b71d34307a95b86a2d808b23720a52b6fc53b0a6a05b2b6ec6df06795b160bf92d103e204fc0e3934c843b1884b62821ca91703f46dc4e59a6da057c42587c503990f2e1e58e58a2fb16442ad81910931290e2c385d51486522cb3c5159a2fa41ac8b0835922b145f6b6e9087068e45f2b6ec345069a41e2b6dc3e90546437a94cc517253142b619a83a9215934ee1168d3a890b141c285848501c55b6602782e904855b5e826907304ca40aa524c3bf07822922b6acf3d06ae41e21e5d6d507960b1c1648eb487975b5474982d307955b5616a82d705963a2a72cd6d51cb2394c16c83ca9cb30b3c72c56d5a0b2398c1669082ada73ecc78e853f1f515b46947883ea37f10dc1de91bead9f1c2c1c756cd8d424f5ab65c15911115b260bf81fd23d9512641b918b28915b1e3a6875ead5f052c0b2539d81ba4e720f0c5172d5e155443081e0ad8b1f5cb61c82308c9499e005800924ce0ab2b60c0270c3a5afe2498464ad7b0cec19e80130c160952b48c0ef2d22320239ac1c30e695aee0ad93d2ad03) (q (ReplayFast.packedGroup 6 0x1424b861f253b20ac23445f58dce027452f92ff253a30b462080690be917a637392ff185a58c40ab8595078a027452f940118524ec42f483c718815006102932c8bd3279404e8a5f00d203240ca87b50f5227945f194012c950f1637385e9078a4ec462095b90b2a503c61487811886532cb63540f840a4fea9d8d5b9128e252c8e7964109a61d7c9d187152761500628893ca878b17a461a918918521b9c4f294011882167c04e8a5f0b0e2b4c2f68511281e0f1439e8b6f0cc619fc61680690a3a30bc9c3882f254e4eb4610540f8b3e17b42888ad3013a297c0ad91dd185a01a40ca87b50f5214746178be3019e592aa00c6ed18694c1e0349209a3ba30b28c4c20523f21bb462045e98bd230d44f28c3b098a220e4418c20a28b1cbc620488395a6027452f815b0b1a070cb1a88828bd330ec4f284c515a6027452f85d30b1a17a443287b310621b9c97f8c2d00d217d4a078c408beb50440ab8195032e1cc48be458ba5fe30b204ec0df013a310c2c587830f0258ec61d458b81be027462185f503fe162a2fac0df15a617d44f283f1086e0274621894712962cb410a840d037a16843c085ed188214448658c35257e1eecb4d8b2f185d432e2d085ed0df653749c1873d0e2a18cc269946e8beb037c04e8c430bea19cc2c548d9a316520a339c20923f117d606f809d2a32310a2c5c7831875131646c85191859128610485f481bf30a42c580d781ae30a404e8c4301be4a9c2508c2115a6174c3398bab07da07440ab854f02be30d225ac0cb0ff9037e56985d3013a310c3e4886301be2cb425a89e510fa30b446c84c50bd123668ef968a896b02746218ad30ba6218c3bf8c410b4e037c59687c9040e13142f485112f0612d49a781b7185a022c2898c2f097e142c28485770cb2358439f86f90d09131656985592f06520a06fc863013a310c4a3894b02fe07f40f881c70392037c4f284a108f3169cadf40df95a6174c4a3894b10fa11e46168c410b4a4b6c0db8081006e008a06bcad30ba630a4339809d1886032406b89e517c611e462085a7098a1f243d28863113a21f461687fd165a17940bf81fd2d92020496d8c2100ca024401b8749082e2dbc189810b2d16037cb42847d2bce1adc29d96670edd1ff621081de898b4a9c23c8c4115a6174c33984c5186a153c0ab978c898b4a9c5f184c507f24d0c569809d188630843a48729abba2eaa339cad30af3070c61044c595a613140dd81bd03e62cb2262cad30ba63084569815f2f15035e04e8c4301ae12863bf8c4081af035c10380c9013a310c4a3894b0b4e1284596817f01ba5c2c0d981b717c630bc36993f90116352435e90cb16de451413091888943081c56985d3094217a4a4c8589186a30b437d9369269d128656981bd013a310c430918b2f06077a06bc207013a310c4a3894b0a22128461685890a2630bc06e84bf01ae2cb45f184210efe31042d384b5036606dc446803701162364a3144b595a605c49b486e70df622c461a44a1840e032404e8c4315a61694046847918824d3c0d796c9010205c42bc817d02ae2cb4a0084b5095e06f433f804503b6579c3e48be3098a4a9c5d586a3185e1b4c29982d30d7a3ec223cc729013b027423c959b185111e661084a108f25a844f28ad3241230ec2e9878510fa310461687132e6911e62508ad3241230ec2e9886310ca4a9c41892f702ae1ff4b5089e5241230ec04e817f0bc6251c4a587130b4e1d0c9bf92552e6a198c318867500ca30b498385890a324e1ca2b8499185e11e4b9386c889432dbc1dc8ad3241230ec1f38b6f2d42279418e878518821c4c2d387430ba602740bf85e3128e252cb848819103a4a9c43492f710fa055c61692db036a19cc25087770afa5df46a856a1a41230ec04e817f0bc6251c4a581fb25a21e1462087130b4e5a840db5709a5be0fe45f1831108795a862d3808d01164d343a1873f0a7618c43298684a85305fc0fd92d12e124d32904c09d139b07fc4e6409d813a30ec90496a113c9482604e8c3b0b42482428885eca4132b4ca148c29165a06f45f192092c6b03045d55209abc24824b1a56a184122732a14c09d0b172c4461d409d965a02742c545af85463f422c5d2f12f0e2b4c0de894712961adcb9c8c410b161d341ce8c350b364614bc986c9185e5a84a1485af2f222792bc9c6f70dca49b4980573997c6308420a978715a606f44a3894b2286358cb9c864f0dce4c1cbc98c352f2b160444557938d6e2b4c0de894712961bd43648c2f2d4250a40ef89e50aaa5e462899790af0f5e1c5695791809230b22e0c2d11c190276596871318825e4461a809d2f262794bca8ad30ba617048c5886110fa4a5461657938e2631043c28c292f265e560ab8713188215dc56981bd00fe0fe43b98c2107d614cca2587bb0a22462c0ef80c90a1a5a82bc9c71318821e14614820728d55e465968713188215dc56981bd0f0a30a403f83f90ee65e443e4886303be526406496a10a221432bc8cad32f1f19c49b655e188125782b1ec0cb17c54bb621e92a525d958ee8fc8c40aa331e0462052598b461d0a394c77f18851706610949117c502763c28c28810f11b429489471296021c52f95190b81021e4a589472c7a30d42ea846d0b8e06ec0ad85872c7630ec92c8b2d038e07249fb80231842021cbc587030aba) (ReplayFast.packedGroup 6 0x1e8c3d29449254e593a35dd36f08791ae641c87c927e51a3e5c88b988c8f168ca1145798b461c5ca4344f5a4e21cf2262c0472a2908c611885cd251512b620283af25dd11fe2ea815b07fe0f9c444447d8e264dfc3a694590de61d0c3b18693178504de194808b026d078e0bd870b083e078a230c47b0a2a13d204ec3f3061a10f2043c15b272501f604e8a5f15a60564083807d1876021c61483cf841a4d52043c07d1876041c0438b2d0437080c9aa4087810e10245f1408795a606f404e8a5f00fa30ec083852d185a16441dd93d280fb021c614807d186a1e0c62187851882028e37d859926fd021e03e8c35013a297c5698107128e252c04387bb2316202461080a318861d24a1d877f165a3104100854f29ba011406a83f90e522f8a051c09d14be566c03f93d11659021e04e8a5f15a6174c043407d98422b4c2e9807d0f624a9c3d5407d813a297c56985d300fa1efc043d35f184101f604e8a5f0b1a2b4c2e98107108a495c9c9845d00fa30bc043932f032e01940518c2d08fa148c25785a32289028e56985d3013a297c2c6939308ba041c24892e30a3e12fc43184dd254e02ec2bc81ce810f178456985d3013a297c2c6939308ba041c4a3894b02ea2cb406e851f097e142c28480db09ba136c32c856b018a030c35a93a3262e173a03ecad30ba6027452f858d108a4e4c22e85310bae028c616807d010e310c10d855d17c630840e1874927fa5e1210dc0a3185a211492b8ad30ba6027452f858d27261174373932f032e01948a281070b461cfc2bb8529095d021e0518c2d108a495c3738ad30ba6027452f858d272611740438863254e1d3456985d30ec20f842bc81d0810f1d342728ad30ba6027452f894712964b8c288875f0ec21ad435983e126721dd43bb83f92a3a2cb4acd86d1185211fc9588785095a168c620407d813a297c56981070b6e16d425c8529010e137405d80c501862eac2c587bb1012086c62185e30e9a173c2b0856b0a7612bc03e95e684372b4c6108be3028f105caee40a395a6174c04e8a5f0a264b8c43192a7014616dcbc640a3813a297c569851325c6218c9538861106e11ec2e9858d108a4e4c23092570c5614c42eb95c12a46086c05184c5037e05cc0a381d1109e4c343cb86dd079e1db434787270c8e1d2c38740a3813e028c2c544c58d6e14c456985d30bae041c077809d14be25244a2878d0f3e131435c93eb0db61ba44278c41037a516406986bd18851ae62e985d70d1e1ae442781bd01a513162c685d70d76191c06981750f2d086e0258177032d041e4f2821b0a22041c9e58c3b098a1464b458c2d097e11f42358597095e137444b9478820f30d4610809d14be161c0838ad30baa056c2a2884b0f8a1eae0e1978a8e571754b3c45f582b2156e95e81cc843717d4614855b020e2b4c04e8a5f13ca4774616872b186a16545978c2f0f5631041e3847b00d216441f88159032a1ec43da92a70fea20cc0e68373092e12649b580bf0182188c10d87d308d11eae2ad91dd185a1cac61a8595165e30bc23d89e5013a297c034859115a61eac0ac81950f6a20ccbac47ab813a297c2fa83bb18511cae4f2809d14be156c8ee8c2d00d216442fa8c29020e2b4c2ea815b2cf2212c3ca861f877606522fac55b15a6027452f89e51842070c2fa87ab185e477430f8c2d00d220c410285eb165a05d4a4285b12636476c38186630e561d0c620483195a6070c083809d14be4fec61a9789110d1eae28e861f820e279404e8a5f15a64f2c2f98c35040a23cc59645f5813a297c2c892088ab730ec04e8a5f15a6174c3de8c20820f2b4c04e8a5f13ca1b9c0838b2d02ea06f42ad85f500d230b430f8c3b0ba64b8c430886323164a9c0ed80f10b16073c61a81570b2e4c0230fc9e5013a297c98385f593ca041c596855b0c3e30d404e8a5f02ea1b9c56992ff185a16443d5819702ae58c42fa8c3b106253da3d5c9e5020e2cb456981bd013a297c0ba87af231658f40ed461f95a606f404e8a5f02ea17540ad8587032e1ebc3d887b323164a9c3388865290a162c9c992e3185e02ec22e8c3b097e17a628e84dc8ab72b4c0838b2d037a027452f81750dce27942f4855b186a056c2c381970f5e1ec48c592a703b603d42c5455b93ca1b9c288855b279630ea2f4cad3037a027452f817500d203fc07c8c2d03b61f24953858b25fe30d22c5c5d502b6073a083c9e5013a297c2c5810700ca01a40338b6f185a14442f493e7187517a661685112d1611f41e28c410f0a1dfc614959b18850f1633f9780820f162c288809d14be041c61a858715a6056c2ea89e5078a30a42f48c3b040a17ca2f4d59b1886144428c968b185a12fca3a8be30d6e308404e8a5f15a6070cbc58749082e1eec3df88990f664ffc3b743c58b16144404e8a5f020e30d42c38ad302b617541e280c913ca25244a28c2125ee4e7c3df87c1078e1ecc42287a91882065c9c991cf02e605dc3158c3b0a3252d421d81048b172b4c04e8a5f020e30d42c58c3b0bd2462461483bb273e30822f4c58b1876279404e930714bd162e0838c3511062792083c3c501921b9c569809d14be27942f48c3b0b1a041c2adc5190b15041e971886510da20c43d987ab0a7a1b9c569809d14be25244a292ff0bea30b40ab8069020e06540cb80bf017a156c0b9817722fa))))) (q (q (q (ReplayFast.packedGroup 6 0x31c00c878982da0594398c59b25f10286231849308ce0ae401580a11e3a36945d18f22814300ac23382c5014238d423184931b5e00d424782b91f3e18840a28cf919ee19040d1866c8d5351ac6b0466d86c63eca050c4630926119c15c86a7014219b435483631fc51aa63368ba306c636da336cfef1746370a310c125025a36f2231c467058a0ae401584630c423e7c91a8e3a8c43118c32084670c420b143369235046a2e8c91780071b2617fc128821d1c6d19b616292350cda390c21f832a8cdb0bcc17d82f91c6e392ca9a8e148c43119c0158463058a38d43368ecd0d5203bc0928daf005a012c310882b0f3a01cc13f8fa28d53118c196466d82260cb2231c62708ce0b1401582570cda009401680310d52297c32287311c6a36bc78e8125018e51e400c8ecd24161f5c41184630a7a05b2398c6a914be191412b8627058a0ae414694a11b6e1e7c6e1920b0e6220e2354c2570c4e0b1415c8f9f1b6a528414188311fde3edc7f187310c8a20e4905466d88ce0b1415c802b0fa619143368f9f1c763edc01f828329423f8c7f783630696486c7918fe10c0605348db839302da05942cd81b68cdb1f4c3228467058a00ac4a4866d05023eec71b803f29423f241b1834b24363c7c7dc8603029a46dc0b681650b3651da336c02b08ce0ae434682c50fa619b43228a5f0096029412b8627043e38d40a2846508aa208441587890f3a050c03a818f0326496c78e466d8c8619143138c2d14be19b471a8ecd1f363ec4089805d29fa13fc7d586a92e2919b632282811c6e19b47674c2d8c8a3e7c71d8ed31f6e088c01f80a700ba52847f18fef06c60d2c90d8f231fc218140a6802294bf25246d882811b5d2526143828d1f3520c67cf8e3b1da600e452f47d384ae189c418866a8f3f36bc6da8d931b4219b601f89e48c83189c23382b9058600ac3538b2d1fca190412b828d051e0a047fe8db9201a3ef40168493009a19143108821105220ac3ea88790f3a091433683b700e90876249802d04391906353802b0c822cb2233cfcf00563e74353846701423f7c11a804306c63c82320d2350f19119e12b879f1faa189c320848b00563e74353846701425cf45d182811fbe3f646d98fb50e6219143e9446780563e743cf8fd50c4e190424582570d4e1ba436e803f29423f7c90d86351fb21cc433788751046119c7908ad31b66024497f816888cf00c4233479f80564dd47ce464180563e7432093751fa91906353802b1f3a2524320879f04ae0a3c7ec861d05023ed43228db309263f3c0508fdf0e621f4e336887510462b4a3cfc02b1f3a59a40158f9d0fb23f7c79083631f9d19060158f9d0d4e1ba436e803f046a00ac7ce86a70dd21b7401f94a11fbe25246d982570fa646e431a86411fb23f542498ad3105221e43cf866e95a700b431047d380563e7435386e90dba00fc4a48db31e421f4c7ea93232cd51f4e014825700563e7435386e90dba00fc569882b0f3a3f3c0c987d309263f64614c63524352b4e014802b1f3a1a9c37486dd007e52847ef862508ce124c9238fd8929300ac7ce86a70072560c7ec861d12921ba47e586dd29423f7c4a5825705063ed47e786450e6219a443987d52db23b4452fc10f28f1252e01c8234929300ac5d18f9c91e700440634825824a1e6601a9087018d00ae11581450d4e00ac1af894a8c53031c26186a709b5068e0638759015900ae16582bf1f960b5c71c802b1b66049401a8cfd0d4e297c4a380c728f20064054816d02ca166c0d180ad03e218a426a875925f118a615f82d71c7200ac6d9803505963f2c09286a7128e031c52f8cfd015a51e476884c30c52136cbbb8549210e2b4c12b8293050e25247da87310c8a013cbbc830305fe3f747e9843f0ee210c2015c2bf05ae38e41658fcb0c521a9c1158065005630a43cc814504e623cc790803d104a3f5c2488c2d018e130c26d4825807a04b4063801902da05942cd81b725f2060c7bd83471f991aa641286a8985b03bc089812d1da23f5c025952d2e2930a615f82d71c72019435388f31e422dbc56983611f9d2dbe020854907ae05b40b4817d23d92796053928491e708ac1af81448fa701d4000804b01de51e4768479993ca3ea20a2cfa3057e3f3a050c7d9294618fca50921b04ae0094023803916de1ba4479973d050230a47ed8f31203a1f4c81090051f8a087c05084550c8a013403a87990faa1e24122814506ea08ec7fc4c29858a3c847ea8fd91f9e3ed424996c1032601345c8c82b0f3a01d25b7c2571c421b747248e451b265cf414086271c8e38dc71f8493009a064cb7680748f1b1e347208e3905863922596cf9d1f5e0b0c7d24ad39fbe0afc8124a5f99f60afc68049e5a03a0afc7ea494baaba3c824a4cfd9057e40824a3c94705aa59d24a3cfdb0576403a4a2c6452ef123ce6e082c51b65225e01c95b29107009c310486d90da3e741698fd090db0b0415e8fa4907321643364831ad8621d23e9d021092640723d5cfd9058240323cfc7311f9d1e363c68fdb0582403a3c6c2d9058a3f423b6c76d200e1ccc811476d8e5e1cb4801474b8e9638e41598e348e970b2415b8f9c8e530adc7e847279c820ad471c470fad0e19ba374c6e905a20b147e546e99fb60adc7f646dd9c76392415c8e388db7022c8eb4109819a06f4060831b0212) (ReplayFast.packedGroup 6 0x3a224dd2392da111a60de888681bf00bc21b91f91622119c070402f81be00bc5eb40df893622042348da127061c5438b93690e7a2ad42d38bcf0f062eec1038da5269e037c342863329ba36dc5e54bb5a0be0964889449b979e2ad444084691b424e0c38b85d31b7636f45e581070a9e2ed40ab83eb0386126c9cc4dbd9b7622042348da127061c4438a873d005e247448d8bcd29ba18cca384dbb805e2f5c55a888108d236849c18717020e36de4a48bb49b6706f4299929f03b936865e788810df61b9c55a8bcb176a160439a480b8e161d249cc880b0edd34de1d0828b1a6d30ee93783a097a73f0c13a8f9a97732ee489190b504b241c25dccbb920aa09848174bb984b609b4853464182ea14cc97981968c4b1fd43d84469979e11a45dd802f259d119e29a94dd0df6153c39e929b08ae18cc022941b0ae61c5438896af0c364e8c23344698c4a0dd40178641148e1894017846915722ee4522c3ab2ab111a623486258c4a01f2314cff1266a3ff2312c625163210dc01784230316291407094ed089e07dcb0c92710c525ccc6fc873c97a3182c3908ba9a49e0e7a522d6b7110300bc314462591022ea455986252d6e29145e4802f17a62ecc20c83eb10411896522802f17a607645e88bb3078610643124881910201f2453c4192d952206440802f0c525adc5e54881886e00bc29e80e10c522ed4523888107c22f5c2e884191b41220622583f9176a07140ba958502de1f24288867111021b9c98e873d0eca15942d18bbd0a262f14359926927e922062e885812cf22ad21b7c6ed075a0dba421cd630dce22c2017cbcf1b66210c0178bd51776566c9a58db6805f2eec5da85810ece1c943c388a71bfa00bc6b18ab50b171b9c39a402fab362c645da81c5269601f40bd8ba10ba2291c44095eb156a1f2c3d987c90ce24a9c52385d10b0214f49d5858b2cf2021c0cb862b005e5c52421cdb3179e1e145ea871325be210c58c842917562ed461d9383148e05e41d78daf156930ee5da8bab086e5b7419a83a707c60fdc8a64843979e36cc4898ba10f0a2f5496f83f928b21c4c48a84370e9a16046dd86e70df21bcc3648843178a291cb568513177a5cd461d4dbb979e36cc3c28bd50e264e0c5238bb508fe2ad26dac3b726cd36ce6d98db52696566c5ea8db7aaa22eaa6dacbcf274e2eea6d9c7131b664a6c5e54db38df62f2a6d8c3af02f236be9d692f3265d369610394549b43547455a46bb8d764cc26c9d0b704e2428a67ed7471bb133ee19a83a922a133e629484de99ef00f49164c43887a4a948e34c41a14a3bdc17a90d098774d9455a4c358cb24ab2617d3a52b8530b60de85872d752e8e2c68b129723093c66b871d25e12dbe955944694bf07dc0fa857b0b9a535225bc24f2afa09343068007096d0e761f5839c92934e640e183eb10221f0c95f486baa5621663ec876480cf019c9da4839840a2c62418d481087920962e9815903860fac9da48218baa54723e9c70b02f610141f18749066a4d223cfcbd5148e2ed45e58ab5287e4bcc9d6464197a629145d48ab32a4a2eca312ca451566164c312462997aa2f3c3bf8bd68c4b056458c8621837a4f4a1efc06907be4cc22abc58f0b6112b695f87bb254e4d04404881907120f54170843c8957155c9a3448588f65d5a234cbb52a4a2ad2233c6950ebd118e2899498843f533c8e241ab948e2eac2568ab4828b012c249807329c219ba03ac48501d101c65fc8c110f0a1e0c60b9459183100ae0158467058a01d471a80711f52010415c8f9f0d4e2cb40a2843f13ca5c0c0d5804119f233dc056875f018e04945b78ac71e3a06bc0ac8a54835701044f2843f1f4e01fc2e681f517e22c9420c8c18828b00ac03a86a707ee2cb20a1c64504d2013c17a977880eb01c423382c505724dd47f38e4500ea4064800803f2942407c096812706c63cb2093c03f29421e7a03ac2b91fce0b14722957f203600fca50901f0c4a279491a8ba31db20a046dd8fc1092a0282014c193005201d2050c64504d619ac42c920a80e3049c050864108ce0b1415c802b03563e7c71a81451f5a01c478e819302863e6c14492711d9a068c7d5812d0659068e025802d0c4e1244b8a80f92ec9050e78e8193058a38d415c8f9f005a189c026826702863eac2488b912e29050e78e8cf919ee04b41a48fa10cda068c0058df880e300ac0d58467058a38d415c8f9f024e190401e89e51d9a012c0a18cf9005a189c22e8463031e05b429e859b043e20ac3ce92f90eb25194077812d00e212447d5421f805a21aa0a1c02d0c4e115410f80190286031c089812d1d9a3eac052804b29665c52231c03d005a115410f816902ca14f400c814308d2031c41581131d9a0294a3d41ab8142119c16281ab1c8e400c01f94a12046118c8dc860324a20d2c7fb4463807e5284811900306c63cba0d5c467058a1a9c614973d0db9049e0508467058a0ae409381ab1b6a364cabf8dbe8357560c5d18fea824f00ac6d7802b01423eb423382b91f3e0b1471a8127095600d4092845d0c51049e14988248143190422e8467058a0ae401584630916124c24780a1024e33dc67c8f9f1c6a36bc310803d018e004400c80950356068caa341278086528c3e98e3b1b6a3fa409380c70022006404a816d03564be23e9d4a300862e8c6c986210f3f)) (q (ReplayFast.packedGroup 6 0x2ee4b7395ef0e790dfe298833519f642c46b7915116ba2d7c54f8b6907020dfc2c1847b10264e62490c02102d9247e0bf81b71a92020c5ec892316b65c2c9fc83a91772448c85a96e704ca4322481c42712062fd45f9877f16222fba481c423084e240c5f38be516221dfc5f04903926a109c4818c1b199e24ec5d68c12920706c4213836f159606c41b7877f157d1c8e0b692da83631c8c21381b1181e240c2d3877f1819240e0d8892d125e2fb42118bdf124a05fc1008da503665c2c5b0926d19f506c6492820102fe4b4421184270bca14d40d8859b1b4a06cc0db960f02c249b403d96491266223448f8921120633ec8568335075204cc5da493388ae5374b12472384021c8c49993fb24022fea499c723040205fc9a78bfc8e4708040bf92d10e4624c4499888d18111c8e24585e5084e108c100817f0b422ebc9ce81b700f62eb43078619125a12248fd92c90e452ebe49792c92c492eb6100817f0b4206dca1484a0957f2c44562492b908a1512492c925178924a62898c04924b08040bf92d1269e2f1c4958925111a109c5d78bad084624a42898bdd17d6300c4a48ac09253108c5ed8be917f6252455f4925924a144c4944bc78a2205fc100842701ba07c42e581c70a12142c2b28459090656fc30a86ce978b30445d7c5112e6d2eb66008c070a263052495c9270a2624aa529ca53163354945624ab59b9a098c8164a47a9d63dfa4e7d70b27f25b124e4c295175e0a7a48ec255240d223e0bf86da90771ecc4e944a98e9a59c2105c25b224906ae0bc833525b1037e5d68ff4805f00bc4e480df0e4a06ac9c5820b031e24742548bc50a3a00ba41cc0690b1e05d498d87330b6d12a623d80df0b1e12a410589cf0a2a01a424b882d231620dc44780df0e4a06ac0178ab510762f2c9fd8bd5107200ba4e7c1ab17ae037c3c0820b031e273c48e420b8416291a254c02f08ba2f1cae1815727964fec0d58bd701be00bc3c08bbb040a082c288847b01be163c52389cf09522c625e3c20b178e2ad2105c02f01be1c940d58bcd04162f569c58bba979b4d440174bc7948e2f2c5e3806917aa03844e78bcc97ab037c39281ab27152f1e06f872503562f1c2888bcd271603825e6c5f3005d2f1e5d580de939f00bc29589ce9757056c2ea858f17564e1c399872d032a4ae4b3c4bab905e20d43388795277920ee2ea859127e2021a06fc83b01be2f52489c8990edd037e017859f01be244c5dd8b2f23f2080c4e7933d148e06ac5d0832f0da60eec18a975f2251244eb98802e90772f5458c891301be176c017859f148e05d48ee8b2f0bda2ef45e285110a56164423d89cf0b6701a4066931b1076198c3a187030b621e5c2d994849227037c017859f178e2c445dd8913122a273c55a90cb23ba2cbc0de8bcb177a2f142c180cd03c62eac38b93030e7d2f1e339802e96370c24a4d49d38b224c6221cc5d502b61034b8884391859271e21495f68b6f033428a847b02ea50d499843b38e661cbc78d41ab805e06ac5dd83cf163600bc0d58bbb162224745d0807f2696535c3a683b3138e274c070932d0ace4bc449c90f1178e449421f87630d26147407486d10cb616da5e3c2e105ca42dca308f0a93a7271c1d98b1b03562eec03f934b005e4fec2ca844124d645dcb6e8bc122a60d3483949c7805e06ac5dd8b1113a6038401783b303562eec588891d29ae2c6428e80e9138e3b524e9cb1b005e06ac5dd8b1100fe1d9c06f93fb0b2a1104221926b178200bc2ca89d3271250e4a204bc1aa2652824e9d1dd005d0ece58d81ab17761d9c06f802f13a61ccc1d94b1b805e06ac5dd807f0e9a1d9c06f92b11636110493591dd23992c6e3a692b10bde59ba4e9cb11269652b21d9c02f03562eec588891d0a3a1d9c06f802f03562eeca6b8b1126960ecc07489c71db606ac5dd807f269611049358f132dba0d14781491d805e4f2c07085f28f3f1644034931a87672c6c1d98a248b6f42dc78582f521e106ae55a876701be1d3401785b7262206ac945820317564fec3cf41ab8ece037c01785b72622291c5ea83c7163206ac5e588d38a564f2a0d5ca4703564c5461645b78ece037c5ea8437005e16dc52383c711a62c6410793fb2cca2f2c1fc8c2c91a71d9c06f88d3178a16dc3a6802f2516041c59785950f3d234e3b380df17aa16dc5238593078e10dc3a6802f0bb2234c94581070e0e47742428bbc91a7291c4e7802f1632083c8ed85ef294916de3b380df139e2f543a6802f267a168458c85ed037a14444698bc51392163c2db48d391a600ba2dbc47b019a1f44381871f00fa16dc8e0491b877a20c246ac5d526c5234e2d08b2e8b6f05ec2d843df819e0f7a278cc2d0872208206fc02f0b3e037c27885b7287a1c4c3a1874d28b24ac446a88d3255a1a4ca3f45b7957213c606f8bbb005e167c2ef8da1123a246c8ee8bc109e21cf43a186e70df61be4379856d0e2a2f3430d93a30b06057c1f884c127ca4ad2278cda1005e167c2f6852b13a6037c5dd93650a222cbc5e391dd1782246c48e86630cf619d49d184f10e7e1d7c38891ca89e311ec37386fb179a17542c1815f07e2151495a8841108e212c2db883710661f14278938701e207326d0c02f0b3e3684597802e9b4300bc2cf87130e86037c9b2867528b21d341fb8763179f1a4c368488183d6) (q (ReplayFast.packedGroup 6 0x7415680d1119e117c883844107d6440a22fc2a311e9114e309801d055a183400b8255086a3c6486382f5220d0ce635e82210c2600741568fdd1dba0a8c06888f48443080435e8457001e0084a6e81672b2a3cca018c0d7006207f4490959e806323fc01888ad067210e4455817b12fa08845ef42a7805e56c41534447888201fa20dcbad20a240fc15b8e5a870f15cc39f437ba2b20decba1973e86f745641ae973e86731044209890081af078c4b540318062169c21c81e312e6184c29b8459003a183400b833901ae5684ad18bb501ca0ab436b83870a5e0dec4be85130a2e27f21c3c0910cfe12ca1bdcd8f19c6351c17e8d8a81af035c4a14339887225f40f180d70c2e0084306801703061c5c12888e48063169c0f18973003a005c4b58207006201f4ad18bb511fe24dc07688488647517ca41403190a6078c4b582070b4e00c41918da5111e516c194817111fe055c22388ed08220f846d9432386ea183400b82530c26007448582ad126e106c48a405386be3fc2018cbdf0062070c455888f064500c642983f90872078c4b588b500621d2402980650a7a003c010816d0b0214c4103897325b651ac0b88d610442198c3cb8bcc8647008430b83750686003c30288d1047234ec01740538a7a081c007802100a50886601816e806314f40f1896b040e003c010803100a705b40d7403192e6078c21c896b06ea214c45a8207003a183400b808b011a094c018890712e24b5c47d80ed124e03449c640318a7a014c103866307f2003c010803102e21c8a029c207001e00846b0816d28d500c6289847b06ea183400b808b04a601942c08531040e03bc229800f0b12157c416882f106a1c0c3388d6127064c3c373845124ae15041f095ef02ae00c422f92db2b3e15d402987470b71014e404870d0e121764427822107b60f6425d84bd0bfa0ce41bd838727d61fbc851902b00a60b94159832290a710e44be47978e1611ec2ec855f0f261e5c451885309ce1dba5eed05f22260acc86e48b5916a239c2ea8974979b081c0d7959f011a23ea45ac5d30ba22fa2456c74d0e26184c3069562915707140e188ce8873078c4b58b110872078c4b591f9040a23fa31ec20d2659118e10191f8887307642ef845729ba473c21c852b115628042dc88ad0e9a175445a84192e9d10e64b981c5119205d4a4287cb0f662fac5ef89d302b623b20f1c457087218f447f81c508c6078c5ee88bd29ba2f344608171258e0f8c3e492a7257e22da5eec1e308c6177cad1807c83c725cc21c863d11fe118c46485df038a16e43a68bdd019a2f7c4c38beb0b06078a231c46312f918f62318439119218f44be4bdda62222ca447c1fb111d18f60ff91f888c7118c5ee863d0b4e10dc29b84590f06240438995a12c6d18f62318bdd07fe07143c18c030c7a30044bc463d82de05c431e8986980725cc28885130a2e25bcad488b29803116429b85a72b422ffe38984372c6d2f7621c88c888c71e0c4c38439119205fc31e443988722f744be843908c605e43c18987278601f2231c46317d2118c21c8bdd12ea16342e9936097bf115ca6e897688c725cc21c8bdd17b60dd45da85a317be4eb4953886312fa118c4b74bdf91ce1e0c5ef88f097bb063c2cf8bb517ae2ffc4bb8bdb91da2f7403e4b2d8e262f6c5964bff8b3e2ed40bc807c97d747744b744398872115ca6e897708fe23b221cc4391866240221cc8ff031e2fac5eb88ed087225da5f5c78311ce10e44ba497988ae53744bc497588ae53744ba4be988ae003c010801d002e537403c4bdf801e008400e801700ee10a496f4bdd875e36ba5edd2df03d247e25ecc33507f6453a5ebc457001e00840b295c297ab06f497a937a979b1c5c5964bcb83fe17c25e3d4d70e9a16e25e2d5412b6e0d241a99078965b177c2cf9560924355140078920928f251c5964bb98402183400b87170316108c1d1844f065209425dac717175f17940c595608b7f17142df857c8b1316249d44bad975a0b2415e90d2975b3a341598e789743282c5a980cd19351b1e72b8e75057e3aa2362c3ed2c8d17ee36285fb0d8d2d8620a8aca96bf0a14b344b5d8ba61ef258cd3270ec52afe116904c94a7595c0e649cf87820f0c51d492d87fa31ca3cfc1750f3d248e892872f228d247e0f280af08e11eb62248451022e06c60f5961a820f108c21381b10f5a08140fe892d020e247c565892314b1247e52a891f158d24ee02182388f5b1eb4213893b1206304249dc93b0362108c2f2810713b62fc449a8937182e153ca6e85990df64a6c39e8ac7174249b438a863301820cd49d194651c7924ee0d88423084e041c5f88c1918162524563493387d64c940af93728f571eac72347ad8bde2ffc2138c19126614c40d884230bb6041c4ed870b23f2305c5888a550be605e403485110a3a1eb46024933a7f6302a497ce891cae0acc73a492d97de2f845298c14924b0c64826437f88ce05a20d8c37f0402109c0d89355182906c61bf892517de06c42118b1917c124961009354836306c452a437f836229541bf8427158e247c491c17917ea0eacaab491faa4a2fc2481c77f1831204e233816907560e060ac8f2686ff108c03e41b1836214f40bf82010846109c49a8903111e169c96d934f124a06dc93680831a92247c490970b139e4fe406e837f16b2) (ReplayFast.packedGroup 6 0x20561418d5e8fcb1a4467d86430fca205436045c58b8a58ca67dc2e71a5930ce6198d4099e75a1c3354c339866341467d8cf3180e0d2469e4cfb8a6a14ecb394ce58c46097c322866a99c70bacb304ccf8c9e333a619cc331a81333e29c85370c5e5222356c6ad0cd130ce1af834719e634f429c9250985b00f4b6f4c078a7214ec9274c05806a14dc29d80a72ca1300e2b095f48d87192cabb87df0d8530065e28be91c612fae15a8eb497d30ae48dc8e2497b7365c15c8d9e97af2f5c5ed8e7105863a2a5edc2d9058a43425ebce9321b20b0489a4bcdaca6569c15b90f2978f594c8934bc5978a0b2416882b720892f165dd8e6305663a025ddc2b9059639425dcc2c905a234825d7c3612ed92eb62ff86010d9d2eae00b801d01c5297e2bb87730a0d14062f0856b0a02173a1bdc37b2e7e4562521c55f042925fe009801901c50deeba0837a8b4307ac08e8443041e08542d08b2f2b1125de215962f086122de14388b692eb3adc84282d7235d25ce5018315182125c6ae88e8e925f24bc4b8904d056e40ea4b8c2c9057a433a3a5c74b2ec525be364945892bb1754ba74943805a5bba493c4112e1d01be013806e924302c40d845898b221622405c413101524562138a5e8fa70e9c3e94137840e04da043c587010d241e38f97529203189cb8a41e1819a0782467c53b119d029615c80a491f7043cb0e472b8b0e1caa465c45b119523d6ada803091e3461c01848e7862a0c3c5dd48e5a4662386304926284975afc125445588aa52d246fc5932c8523462f09644919f15bc89c48cbad3a00c2464d33308c12316908825500c248e2460c7150caa3582191c5d3064522f60bd8db2917700d4a3c48b9879600ba45bc0572af5029617280a519c922d60a98df886830d048f848ada0e61cb483c48ab845a372c839826b2055228e16582d11c69228688b906305923a72433d32d0a5d219683a886185a2395a429c85310c2375413d82791bb521864298dd7214609f485b485390a6218413182651bfd21864298de904d64492429c26104d2099c6f7420b90a6082cb6b826104d2415a429c8531b2609b413a90a890a740ac814827b2061082e12c825f04152126116802e906b3ce47118f4705a200ba0fad5c503e920be7158e33069638a20fac1f503920aa23f6c7ed05960b5c7348e950606386a3f6c7ed215645241818ef88fdb0b2473782eb1d811f1e3e3882f0fda00ba417d02920b60c0c77147ed85a2393c1758e648f8f416481982e91dcd014e1a980528f7b062cb0c47978f2e3f1c1738fb48f2f0bac1708fdc8e4740547fc8fdb2ec23f12386c60327891c262d381fd289d1b5e0b6802303022232310c33b1fe912ae1f58335082207140bd83ab2d9618842d684aa8bfb034420481de8b131454a64455f8be617b42d0820e8a831c1c0bc884c8977083c8fc44b3837a077a084c3f3021100c6018895c88bf03443fe44538d7a405a0b3c15b23b101e60ba81bd293900c6018898300f210e40b3444d8ba64d8a21cc77f19b6261a0b3c079006225cc4be8b11119223b422b800f00422f5c21c816712ee261c52188ff040a17cc2f785112c4225bc0ad8f2d1e5e124c5d544398bbe2f1a110c207089d078e0fd817f269d01e621c81e312d600c4226830711da14dc22c859d00f2114c46495a10441114e23f878111fe261c38f8bae80f301f43c0898700f223240bc8bda889b25dc0f1896b087200c4007859708ae153401081650f02261c03c8306887300c44c141e383c600c41e6c96b060f260c3c2897c83c700c44b583072c4225bc4c1807911da070c1f3858f001e008446483c717ae25dc0b385d502b6150c9cf81e30922124c459852b1f250c1e018896b130608863c0898683c70f1c03493b4833b14dc22c859b2b4105ae101920c81af570ca5195b880f3178c3a6933d0b7101de214928b03165c4a018c8ad0042185c9278973087200c406b8221001e181403b88c512ea14f42c3815d02d6239c0e1952507d64ad44a186e70e2e0ce49b4873d25ca08e203bc973087200c406b822112e6035c28b803108ae537403b88c10ba222dc0e1815f07d60c1a03bc97301ae145c21c81e3116a01dc3de88de80ef145c22b94dd00f2008430b924f0a2e4f7c43088990b1a1f1c0078021003a005c3de95952d56233c0ce81710aba05e4bc28077020e5cca0cec6e727be21943d9858d08ae219c4e9819d11a247a44704079801e008400e80170f7a01e2110c8cb12fe145c5ae88f081af08844c384390062035c00786170042493c0b2844d26962324aca83cd08a6250a1e6c0d7004200c40078165089a4d2caca83cd0042185c927800f003a005c03b845387560cd47b5444d88ae56921e6c43901ae22d49af87bf0f662e8c9a5807c86732f14aa0834b06aa5b52110c1e3044225aa183d2a92931088649b8767006225cc309860d0d7a1b5c4598221079a11340648bb90d7a105c30b8021068622f4385978511421fb419c8613003a0ab4183845321d11136309801d055a185c010860d002e11341a188bd04aa0ce487490a108a70de487a43cd8c1a184c36b801d055a00c44b98017117203b40688ef306730a8c45d42218ece183430986d7003a0ab44b986bd082e00c400b822101da114c19c845f1e323bcc22084431e2e3bec1e682e11e0a0e44776445f8c26)))) (q (q (ReplayFast.packedGroup 6 0x45a43bf82ed17a539be1e18fcd08820d1c1a583490efe1ccc737908b082e2f4e20c8bd3142939be1cd881f050a4f5c8dd8f949cd33c147348e6f0e5e50da737c2b305720adc7ee834b07a246cc73794ff21153f768b5872f20d63f6614282369cd339a439790ea9cd30d1c1a58349209239a48dc96150e6618d48864f05aaca28fc87b90dd1e0a0d5c1aa8f5516be40ea7ebd3692e6528fe15982b9129a0adc1e88a3e9fab4c74a22873e9fa7351c3704fcd888e2bf27e4c33d0676184400c82ac975f2ebc8aa8355231d3f1e6fc801905513f1611590f306be0d1c568926f2aa50bbe05b82a92b8a4f5c49c80b529e20bbc7ddc5350b9d37de6e1835f1ea20afc7b34dc3ab56433a5b0c8b50b9d2b467ad8f5105963cda560cf611efe0ae47aa4a218666111c29e843707c2038455c8a210e921dfc50d820d040a262450781c508320f6440892ab2922285255cc44502ba0f0c6f78f610eba484c7bf82cb1e7913ae2228447088214f40b481a903fa13ac937931d157200bc7d6841915812ae655c8a9d16c23eb2275c44715fa14f40b481a108825ccc0fe84eb15832f4c3bf8a9a89d700bc3a485db0a7a05a41038b11034e055c29881c5083213ac6fb8ac10ba257cc92b4ac1805e14f40b4820708322c440e289a9158252445624ac18e921f249a195df158913ae25c85ab083207141038749088a110429e83e10342069c7d68ad11082462c404889903be07741ec95df019215743b786b709d6370c560935d0a1d3eb60a6925102da1844004803d00860ab420d4ad182ae071422083e11bee495c2a285590b0a077457c87c92e664d0c9608ad09bef071422284410a7a0f8437386ed1f5a0f6488b8df7229e20441b092ab20c6077c11191b92cd246ec07b86030c0a3bb44d64fad86960d54890906f008658540b6918100320b44a588ea49613081c588802f0e921114223844107c2057c2ea81c31292294cace87bb0f7e462c40487f7108a2c2420c81dd07b20f6c2ac833305421cd41a583552aca3de483782b92c2a4602584c1fd162200bc22083e11f5a2cac5a68b0903061c5cb99926f27053eb60fe92570dce2d4475dc5a71cb34c7403e4b0996562d340c187172e66169c9cd83a327060ccc0da86e706e20a2c1168b0897a72c440fe8a9694a71bb42c283690e6a27b441fc77f13e518a679a875d1e610da60608e5886cf0f0c0ac859314a50d9675d82cb1cb5053e009814f107d0d6632a8d5f06b10d76389925886b70d6c5e98fba86b70d6c801825b1f590d6e12f82691f450c8e0ba858d06450d660c193d523da1a1a1a8c34f06a20d9c937836486a30da41a7c34f06a23fcc1ad835906ba3e84b2d8ffa86a30d1c1a583450692404c7d2965b1e510d3e7fe8ff10c520d3c1a88f272cb6401a1adcff11fe60d6c7924fc3acb6560c39e4fc18c16490a1b2c3651ffa3e941af8f2886cb3f047d183651e4d3f061ac835b1e390d9e9898fc106ce0d747d14fc1a00e0d647d94fb98e8a13821b4cfb906d237e400595ee9f73010c928860304713ede1d6933e96f345c483d8b7906c20d7c8cd926f1f092de68b8907b068e456a0c3c18727d12daea76818b03ee1ef45e89232960b2c14ab94b6996d62d645ad841316d12dae5b58417081e2dc25b5cb6b083a2de25cacb9500fe5bda7dac207010606ba7d8c5c90ee2143a7d5c74d25613ea67d4827304f2415a7d4d12504de41ca7d3c1fd02fe5bac9ec4f9b840e022c19496e1052a18d414e4f938a0e142435b80c923aa1dba370c33d2dba1b849c14f838b96031428f80dd09ba00ec09c4f7b897e4e827bbc59f165d3a4e5e2905921b20af47494f33925e54ac5e34f2f8196033c5a14f2d87e20f8c5704bd9874e2f6278fd40b1f460d5480346e9887e01fa36ec6e90db93c6e2bd8567026a04cc0db4f199e323c6c81f82c51cb53c6e16b82bf1cf13c6675d9089057a4412785c6c7058a0b5c81d4f05a1ee1cb48784f038d6a138277ccef91e0644741a3905c9e070d841a5904a9df73a1c1a58e969df344ac826835522253bce2b691f126153bb65e1873c9dcf0af41608d149dbb1bcc3724edb822653f276cc8670992300a76ac7e318213b4e0178ecf805639247ed82bd1f5d0e061dd83809d9b15f40f7c05b03dd2ea634d87628fc72fe43c28c16895f168c2574321857203dc17280a50fc60c823a9c5c9280d063640483dc830f1d4c38f81870ef6196c1288013031a2ea274ad479000e53f246cc7bb0ab22362737cea11d7a0f447424e699f223d741e88f769c97001ca15406782b20efc0334e3d83864a84a484d8b9b16376271bc2771f4938a612483a29c370024961455b82b201a42ad4dff95f20f045524d41875635026f7c3c302ba1bb47c14b6f88222dbc9924de986be418a6edc3c32a1d0e760e1839c9baf081c0c1934e9bab174c43e4dc395760cd455e4dc1a51e23126dfc04f0c8a0ba4bbc4dbda51e186a6ddc3db05ce10f26c5cd8b218114b6296820e91bf056446f4db785ea0bf48624da1a95e00ba6c9d48f005d2dbe5b788109b1f37ac13591329b1709dc8164d6f8a3a12fca1093c69a8f169c98e4d41866a453269ec56d0ade0e7a69dc403080e3062690d4170cd114e603e8a6f076e320a29bc2270a7214dc6904d2d9a2a09b46bc4d218d324df2682c0110da933ee14b820b16ad) (q (ReplayFast.packedGroup 6 0x2e2c1b58f9525223e025c5d04d20ee41d415c8ff4831b070c1b083631e723d1c0e682b9031a1eea51aca3506c20d8c41a4a35946a2196432904c946b0dac7b082c92b9516ee6ff8f7d005e0ce460384450eb616ec396892f23a6331468982c91aa51cb61b083631e7233c471191d3056e3cda2ddc75b1bfe3df422084450e5a00bc19c8c0725025c6426b8f9906c20d8c79c8cf11e8a48fc2dd83bf24be054c0e581e504023b1c07d89c28b7737fc7be8441088a00bc39692812e323e641b083631e72135c7a283e1017607343e28339180e33c491f8ced0eb6070c3a485db146a175458485bb0972173c0a981cb03ca080476380fb133128d651a827906322e2c6d34f998672212420c8f951e7a41340af8159146a0c645008207040228aa7cac36b1ec20acc7aa4f7d805e11147ca912b1efa41e27cac441088a1cb40178339115a422c7a5876b02be056484b8f991a56111482e8c070eb6474c82482b71cce5c6451a82790632374c5c5c123140128d65c58fd3146922b61af8f6905920b2c1598e331f2e4a047ae472d8e5a212439796168e5b1c947e48b570ed61cb445687331f2a425c84895c71f3346d4948954a9f2b0d7c7ca8f991ed2571c1658f96915b22b48958f7d85920b2c1598eab231e4a0487b472d8e4a1cbc39688ad06d63df47c08f612b8e0b2c7bf48ad8e4a22b27e4c3c10e4a00bc3b58ff69bff11142208aaf005e3f243bf8dff109210643b58fef1fef08b4456c8ad209a41dcae3907505a20ae472b8ff5a52240ea7f7caa5040a2a2a6ffc3c3078237fc5888a109f932aa4492822d08323d048458363109135762208fcd1aba00bc7e48417158d3f264248ac71d4b0a8c50b835f207d336605380ad19b22b1a6aed3dd05d92abe17693dd155d30063008603159f4f6c1564aaf85de0bb47e996b7086e038450e8af31f9a11040ae8ac7142f0a8c20b8f5885df0bb47e6844508825b74936920f06763f2400c800b05de3f4c03e8a1707562872177c2ed0676002c00c8fc9241e49b4b6e8fcd088a11041778a17075a0eac5708ab7143e104c20d8207018d285e4248413083e2ac4549892f0402031a424d1831ef20dac83742ef85da0cec0058019067a1b8c7e4920f24da5b747e6844508822b345578ad505de031c103875f14425c6456742ef883624bc20c83c3152207f450b42ed9f9a0bb456f82ef082e104c55d42ef85de1d743ac8445088213ac0178c011aba2124a518fee9803110422282ef0eba13ac3ac8c011d4a0b2c7f3cd1910913a96220844505de1d742758c0111420d1c8444d3d85920b448444c01a946528490f80091802459c1a48f8e98030b4415c82a91cf113ae8909181005e0b44737921f1d490bbe7e68adf05da111422082ef09d6104c60048a1a0c6228416582b322ce4a048704c0188820cd48a79169005e0d841b190631ede46ecb0a916705a20ae474e82af21c113ae176807c85df0bbc03e438589d64482177c413066a445a176cfcd088a1104176875d05de0e147838abd08422a4c102818b15ba5ccc3bf8ae0870b0bbc55882ed0eba3f3422284411a7a528ca50863f243e002455e82a91fce2a4c2108fef070a30041a48e9c9fdf3d941a491169fcf07f40c58a192e660f0c5704d3d85de2ac42208d3d05da1d743ac839b1f9a11144248fe720ca3fbc1a3876b1a9e446caa495529fdf111422390591a161dac79c905b2a92196c81b82c51ca602b47c8935b23e53f9e55e8421061e2a4c10089a4952b0efc18c8a19040e2692424cde9152a414468d908905a23f9c1b280b701563e442e742ef88820bb43ae87591f9a111417787d9005e21247378a950fb239bc69e90511a3642241688fe706ca02dc05585cf1bd23e4653082012df92a5654a8347222d2a56165834722cd21263ec841910923e4449248498fb21becb998183031605a454a8a8b141e21240ae8feb877e3cf2492caa9153608b40fe8201143e26b41df89249e0b0f041e18a8b03fa284275cd37116bf1dac83b82cb23190bbe1cd8f0516be3e44783802f0efe1ccc1778eb9227a434c89d82bf050a4142177c2ef1fae177c5624eb99d72487c7f4cfe721120acc8824fe7857253d275cc385178a0a1475c4fdd801202b4a508bc49faf02dc9eb82a929e202d47dd4f91882e37cc102877f15893c1e8909181005e0b4415c8ea52b1a43ba782c39b086e1becb9987170ad2060c0c5874301c205a41428df31bd239be8909181059641ba6f9c41708322a3a6f4cbd31bd23dba5e9c34706923d025afcab715920a8c20b82ef21c243bc1a38349207e11bea518f5885db3f3422284411fae0bb45708ab708de2d7c54d84192242453c8c18a3f06ae0d548778f7920de46ec9eb4b5f956e2b8410089ad15922bd620b830f224111be2208fd705da2b847e6846f15db105c564446f8882111423784eba27e0d2c88b446f88823f5c1768ab708de45a41a3834921163e44b0a91bb23660ae49eb910888df11047eb82ed156e2b841cd834b06c20d8c7b7906309d64dd48dc9615237659a457a91630c6a11bc8b3828322ca2bb415c93d709263782176c02f15be11041cd8fcd088a39a4176893917a639bc8c88df306ae0d547c08b5f20ed39be3b5918306ae0d543968f7920de2d7c8bf4bd3a29e1dac8ab42ed888257147e68445078639bc397911d1e0e) (ReplayFast.packedGroup 6 0x14d411682d1144a41d2662c3bf07822a220d0c1970ae23f3422381a1138a282c5c2c319005d27164e280c116ad2dc672b8cc5144a0b2c75441a18ae2111c0cb81a1119a2e5c239c4731cae09bc6cd447384da09e46ca41a18ae211142238c2d007a031c0b68165003600742cd81a703422e5c65a80ad0eb24be423993a3157f4a3c329820a832f15c47e68445088e0f840cb802f157e27140608a35198634340ab803d039a51e40b681650f764a9c58881fd2316218c5c98b0f288e37545b88b852d6e477c5cc955f28953436668924f1bf21b8c3af9719171a057c79c8ced9ec20d847b44cd199a233b47b08353222533b61af83471ebd334682690651e71330e00c800b018d2afe222802f045a342c8268d09157e3ce41b1906520ba22d46fc87590eba173c00c800b20b202dc0639037058a28d255fc445005e08b482684471f9a330c0d381a11b9209fc7d48abf1df23f4c3869250957f1114116904d07520f046848d0b1f9a111c220875924de298451a80c113d22a8eb998a0c832f081c1068201005e070c55f8cc314762e4c0ac817516ba163429995570a221eec3df89cf23161ecc5cc9405032e119c064806502d204ec05d8aa2998708b482689cf077e2a242338a7f02d232f60af8f38957f28c458783bf157d2a8e51d815906ce3d8479c8b9906c2119c4438b8c946b394c744834706c20d7c7438e9724de389a4d7c4411a3634642228e5b083626bc69e4a2f985a2842511d4650b2a166c108436586ca3a32450d13d057e434a344d5530d121dac45091168d131a241658d7322da35c4aa446899a9e3534aa4911a8ae31d2422283e10ae2055c01786890eba49bc1768a2314560d1caa982a1145d28ae2228441145613aa517c1c307ba20443e181cd05920b5c88c4a2b954628d4165961094471104222802f0d121d643ae857124de2c0c20c8a2b05da070c1f0876b145e2c1caa98bc507a230b46838a61040e08046ff8a2296073f9c7374a2f816e11042228a2b0ed624e46938d252126173c16880b51f2228ba515cd0b20a23424825876b07a2416caa490368d1315c42228a2b16063be492886e30d121d7a5e9c0092aa92c0e5158571005e2a2c22286890ebe1d3c3a8925116060d2c833955305a20abc72a4b03a36a0abcaa54a2b8ae200bc545844508820d841168b0314562f4c1648baf185a33425e9ca2b088a359c5d7cbaf0ebd28ae222874f145649441658ef8975f11143ad91d314225312581c5e50aea15cc6c68d6916060acc3b583a31a9655b46c846898ae200bc545844116be1a2468d876b16c31aac6934b5f9a52301c586c34b1a191a263ad802f0ae2111422091d31422106c20c84170ae228443ad91d3005e2a2c22284470ed62c3477c905b1ca64174928926d06821cbc30586cd26b61a24492d6b71fa605a2344c9252b8e030482b868904022822344d6fd137657943444b0d961a0adc8249047069640e47e0925094231d6c5084b0d9ca2399c73283d12a721cbc9368b5f161a05a4b5b8b6696bf09ec13082791cc2393c6ca95c700ae00dc04c8fd4961b07f47e98b0c951711142208a8b1a2641bc688876b144a2c1e826907517162182512c75b14492a2e22284411516354c77c8d51224249443718a25154728d489382d71d112a2e16582b30592289c515c74f0eb649445d74a27944e1d7c5128cc52502350a513cc2d1985289622291d3125e284691f8f9124bd26be3ad91d2919b069c01b81648b775abc2e74571805e28942dd875d0eb2111422088cd0ae213aa466ca250b761d743ac8445160a2a2c4d788cd29ca20d24d7cb05125e02dc4c68eb9148e55241688d50931b301c5b048cd951611142dd87590eba28945828419082e104c1f08a27145626341778f05119a249450896b702ba2a8a4c6c159018226340fe89ae951711142dd87590eba28945828419082e104c1f085e52b16289c51589af01822a2a582d5cb14932924662835f197d2926517835f2b5a330c744954916bd28be3b58a2e9457110422287590eba15c41e083bf045a20d43b58a2b149232fc5174a4983fa08b42228a49133e233418c8d0a9493057c0608a010df626ea466c75903fa16e422282ed05de24944668c07116a060c38b85a70b9e4e0426092ac945708b43ae8759088a28ac2f28a2f142a057c0608991133628deb5b8a00945f398c65e8e531cca55245dd4a2b9316283c06083191ca5289e10382011d8e0f041df822d145e289c50788352d6e057c51545719bd2106c2b88c07160d28962dd875d0e921114220843707c202ec6768a251bd22f4c6fc80190016031c103820d0402048c5248b051d8e07141ec88110f864aaca1d8a11146e174c0e94b05845a414413c8dce94932d5c07086fb149128960178a250b761d746768445160a0d1c1af8f3b15a202ac94880c7001637e43b58f749e770a841598df6944b10642dd875d19da0f8410382011d8e0efc512822d16093b1e54581c314452c1e45a960c960b10642dd875d19da11143b58b05160e0d24aa9929120d12c1e79d8f4907a24a445684a238dce288c44383c3160e1bec5864b05888e37e400c800b018e081c1008b051bff0efc5164ced888a11042758ced005e1dac5c54ced805e28d6ad692911d7116ee3a4844508820f8419c83331bfe00bc7be85bb146a02ec0c688490ed6))) (q (ReplayFast.packedGroup 6 0x286a1b9cfcd0efe0f0c7e68319088a11041b98201040a26a45598af515890dce1f083191f9a0bb419983650786301c5468a970bbe37cc222844120de39bc89082b30eb6474c87743658e92071420c94ef28750d060ae834086332b7c22383e10ae20dcc18c8365107e081c638877f166a14cc3dd918b237a2184b5b807c90c306f44f884b517e520fe1b283190ba60dcc2b8844707c2119c344883f10c22cdcb6589af88422fca41fc3e1088e0dcc18c83650ae2119c3bf868994da31cc59c853325e6546a1b2c3190ae2111c0ab81590a9e0d94103883e86cb15c40ab854f0632179c1b9802f088a111c108859b26021d643ae83650d1224ae2228a35178a3f1ca7582cb1cae0d2472a436582ae4c0466194652a0637e40638cd129d602ac15c82cb1a0d0c660178571088a111c220831902ae05644958c6d14ce081c2cd89ed03ae4c042a687590eba0d9466194651bf24a5426a85e118a23dc428a8c5a86cb2c141b2492b82b2055c1b9802f0ae2111422384410bbe2c44106963114da264c3ac875d0182288c524836486330dcc017844707c20c644958b11041a28a45368993037a03040e687bb231612d4527492b98da299c5998207037a27b40eb81cd0f76462c25a8bee90c3119c535431986e600bc2b883e1031e119c18c8c6b166e08340de817514b627c40e687bb0f7e462c3d9948513a6317c8f08c5486330dcc0178445088e0f841e1892b041a31b4599831910c20d9c545875d2b1524ae1e1818f06e600bc22383e10422177c4308b392a7e27ca430c02f0ae214d4222844106322a2c512875924de28ac581876b160d0dce01785710a6a111c1f085e503fa0804102846710c231b46358a6703ae0f0c0ac81cd06321efc5458a250fee1b9c515837290c315c40fe8467088e20d241fca6d0efe29aa41acc6f0efe31c2344c0c1107e296a2b8c02f032e111c1f088350ae2057c6338a65162207f41038c61166228042e981bd0182074c3dd92a72316218c8de877f1baa30746328579189d15c622383e10ae205a458882070d12218463394df18c921865298c6e8d1311140cb857102d2069c14f820703fa2c441f0867f18d22cd429992a710c627bc6ea8c528ae320d42238571135e21844958b11068231b463385810d1126be2b88835088e26bc6338a650efe2c4463049af8b0a1a22495c571106a21846328b110d1216046354571888a20d422384411e8224ac2b88f490ed631c2495cf3d0eba0ce47a5872f10c23f4c6374861888e29b41a08a6a906b111c0c7815902d20c646384689888a0f841ca8f3b15a202dc3448cf519a233b43ac898c8d13175416482cb039a3dfc3df836112550c66222868906320e56222875d0eb60ce46038ced05920acc1ca92811976474a344c341088a110479c8f3d1e8233bc67883c30ed63d242b8875b23a63cdc1718bf28ae31a2479c4341888a11041a08f391e821dac7a485710d1320d47a3929105723cda2b8ccf119de3cf40cb8445088e1d743ad869306723d2c39e8fd50e5a19d42b284d7247e1b34268925f0a12054c0f281ca868311141a0875d0eb60ce46038fd50ac6474c1ca82b319d90e567aa83611eb90d0622283199e762b4418c93dd06710c6622284410eb228ac7e383470d11065e18c819716e90c660cb844506820c64017822d209a0efc1e08a1914d6119c0b48cbd14c90c661a0819707c20c64106820110c226bc0178395077e0f0413c8a9514d6119c0b48a6502be369c0918e22872b0f8422081970ae20c641068201068226bc0178861088a34448378d131cae1dac0918b8b20ee372c353875d142209f41318c3106723ea41ca95c725064baa4d7c26d04de08b44d74861863208041068341032e0f8443082c904da09bc4d7cab114822ecc58a81bd2a9d218605d8571088a00bc15b82d1135e1dac4e288611d2527162b8876b0682065c222875d0eb63f2446e89c516c2474a4e2c8dd125e41241df872d06fe29aa46ecb5f1a210d061a082070633065c017831913dd218649c90928683081c0fe8571032e1114220802f045a342c828904d1a121dac1e0905b10c228d452d85a7138a0bb417788dd11b63f4c1a08183157e4ab24e2c0c1136a10844ea4861888a4134685820719862184a948cd11e7237e41b1905c90c3081c0fe84450b36288c3ac874f1df249449804571888e065c63841a18eba5c620cbc571088e2e5c0d081970ae23f340e1844708820f844e28b1103fa081c0178319045a281c4de88611402057ca9e85811e82283439a9599139f169c373931c90c308b418c820703fa111c2a7859b141a4c041e087590eba344c83a8a2310c127160d08571005e3f34223822d150e11ce0ac8fea8343065c2b88445088e11040d080190a7605340a58473138a00bc1168a3f1a26490481d49c58292053429d801304da0f041308279138a081c0d381a9196a37145c28aa32c4d27160b48467198911ce0d08149029a15c47e6844708820f844e2816108e6119c4e78b98938b070c5c681692a7a4afc0fe8b990f762c3cb99918b249911ce5ab81a10a76065c2b88fcd088e058451d8473198627145b84473841a08045c98d0d161d06860cb85711f9a111c46681a1040e0834100816502d2119c01e802f08e628ec5c98b0f2ace2e62686c1752aad11ce0b48467088a111c2398cb5198a) (q (ReplayFast.packedGroup 6 0xe567b48e33057253fc7cb4365872a0d060108445088215c42a5846f06820d941e986170dc60d2490f8e9c8a9715c4222844124261b64371854b0c5618c22a5c6e50a951b8e2b886170dc61b9688483631eb11b8e31583d28db346e430192508c630adc1628f652c2a44f2315c62b056e44841b1913e8c57185c1b1913f1d7a0ae4a7f91b28c2f28f4783446f8a9643841a5834908de44222b8d3d705521804910454b9e0e21bc8774395888200840ef854b0ae2152c220802103be111c30b862b136a10841ca462b841a18ac3bf8b328c571084a5f4617935e2cda1cac4410042077c9ba83e1134a26c44f881bd2a7a280406b8395042115c6100820513e21dfc4f6454b888200840ef84170a960804102956f13b1152e010844103be106420b89b1164e083420c84170efe2c8a275cc0124ce487224ecbcd178d106e7b08f5f1c4e0d2c90f8f68870b03dc6d44365a94658541c282b906c90f4e7b28e2f057253fc7c743958b360e4e5e092f886e3174cb654365a2ce46041a591b286830adc16283850eba44f219fc03f28f1077e19f8fd90736484c0ef433f8e2e1cf43a192130ad25cca18ccbcd1e65077e38b93690745077635991cb26161b920cbc69324d106364509050804b56b42754021805e077c2228021004a06340cb892f1aa641345178f94832f063401280210eba0d0419981df03ba0c64222844707c20d841b18d0b206e3ce439782a3145e49b472980c107a60d942a58a36831b0094010875b0eba0d046038445225641746b48baf11590096010875d03be111401282b3031a43dc6a588ad145e52a20c6c02505920acc010875b0eba0dac1b08a2707290096010875b0d4e0d04603833304520c640ee819704ae110421b83e1031a0e4c05d84d7039a1efc3e087f70fd20dc41b682df0546106c6788f45247e13640a98f430676493c31586170e360cfc0118025006a369c0818491064a1fcc6fe84648837135c3ae834106660c6422383e124a20534517926d0e3654a44668cb11a3a4a6c397810307a50e4e010875b0eba0d04603833303be077418c8445088e11041f0892f0836068c396872f24da0e4c72880c1124a0f4c20b8cac87a70d944ee4393868211140108c0703be24bc3ad875d03461cb49368197029a233414a8393053e0dd4928871b0db2182c397833303ba0c6412b8447086e0f8415182b7197e36541b283d30792201442e854b0de218ac72e8045093a05b494d86808a97111c29e81691fa62c2460d43d3831e05a4233950d182627740818b5c86cb081c100816908ce295c60d8365164d0636010875b0eba0d0460381df088a055c0c6892f0e5a068e73382b7209106360ee815902be055c010875b0eba0d04603822903be0c640cb844109ae5c640d183631a2640ec838923f0546054c19d924f0c2e1c6c19f8023006a06346e541a38042055c3ae971909ae07740ac815f0eb60d04603822903be0c640cb8441209234ac84682a3247e054c19d924f0c2e1c6c19f8023006a374c0c6c10314a2081c500415382a6497a010c341180e08a40ef8197088a06345e281a309d60f4c2678363236a1d6436f8df9116a5b740108cc302460a5414f82490c62186c26085cf1a460ae468343d3a4de0f4a275d03b057241d2267cad105723d1a1e9d27324a1068e15995ad05960d847e29110831b0d040ef8445031a56b46fb836124de46d20c6c3410666077c0ee8319088a11041f09051209a416481b82c507a628d40d187590e9e46d4928818c8347111468590590682301c0ee875f24de37e445a8f391986133c0ac8123022204ac8298dc91dc6068c82a434183be0c640cb8445088200bc1a084eb0a9615c43ac95af160642642b88b0307a230cc683903b1fba0d24568803d14c23e4410381230b9e489c0b2816928360a5426081490a8e1bdc37f8dbc8ae33be48da834b06aa28fc81d454b8882111418c81df005e0d0427583350eba0ce451785750ae60e7c03e44eb925e106c1a3834b07a240dc824875d17890d0601781df088a554c3ae83391df20d0451795392a5e39ca1a0cd3f0566343a0efc02f088a21bc15480ab00324f5c308924f03be02d400496cd016e1d7c27596df0b9d077e0ef8341197d13ae2228cd109d62ee40ef85ce89d7111449595ca86e757e4523434186820b2c6b983471af90d066a983471a9d077eac581df1a460b4468541df868e0b5c6b941dd863211142208fcd05da077c0fe8207005e07749ee899f1be62a3c151830f21a507761f083191f9a0bb419981df005e0bbc0c18207180e08a43a48197088a11040e2841907b220449a192ab113a07742ae876f0d6e0d049ee841b1986493cb0c86170dc6091c6ae8cd90a963eb21a0c445088237e47e38cc30835077e177843703be0d0407096b7156d0d061b981df1f9a13ac564846702d20d0456144eb85da3f3418c84450882105c2758e1b029a0aa40b2803d083513ae7e68319082e0f84176833306e60d940ef822905de11042758849155e3a944778a9b055257140c5801100122212275cfcd0632105c176844508821d747e38ea509d50dce0ef82ed1f9a0c642208a13143e119c0b48aaf1f8e285415184171d4a43ba0efc2ed06660c647e6874907c20dcc2b88a0f038a10641ec877f1022286c955820d03be26240658a148ae30dcc7e682050efe) (ReplayFast.packedGroup 6 0x4d2c3a685e30042516c0458f9b28a2547c9788dc128c24fbc2cd8cf7026d1816009800702d9165e9a595c510de24e4ac68571026e2e443f687c68aff169c98e8183255e49bcb994551863202ac16f454b8156565a275d5ed1665111e6e1904c8767166c0ee439dac320e8c0a6946a831b3fa40c64395846a59a47da43938b4e0e0e985873e863300ac1a083191fd90d060158fda86330acc7d742ed90de008417642ef80563f3c7ed872f0eba3f7a176c57105c7563416fc2df11463ebc1648e4885bf3e7cb368e3a854300842274247806a22ec8b041d78552571405a81f081c3043c0f84021805e0d0401081fd024e111c0708c7108222d4a070c127004207f4a0440d78072560ca50873c8043075c06b843701c2049c010841306810086093837505de035c22084450042483c21b80e102d2075c5348375075605647bc8f6b0ed60e0c7c08f4d10be0c647aa41d781ae05a4093837505de0084907822b088e11041f083b303ae29b463383ab26ce1fec7bc8f6b0dce31cc1c1873d1fb23d320ebc447024e0dd417780d7076605a4010920f08820cd47b78f6b081e0eac52c40d7824e0dd4177802126ea08ac22383e129ba035c0ee857f0b36165c0eb824714da31b462b83ab02b205e42e98689279e08044f94247866a091c54183ab02b22c4c312836c848f070c52285d314962a2453a94d9146208044ce80c123ce37520ebc02103ba165c2cd857f26ea035ca6e812706ea0bbc907844107c2075c20995251f6e2a120ebc24714ce056458987af0f62462c95391bd039a2ccc10081d6848f0dd411585d30efe29ac62a83ab02b205e45d193cf0f5e1ec44f8918b0fea08048de896106d907769ba8392824f00bc0109375088a111c1f082a11f9a091c9078c2503860774a5196a500865854093873d188a54f461c92f90b36386c53195d3078612720eec1c305be0b8c61c953d257e31143df884503ba1b9c443925714c62c4461f41dd92a6088c39e82370c6a19d49d181dd0ebd0b8e16f93750456537406b85531782311461f86e70b36174c531959d078657c43df42dfa6ea057c0ac8c3914c6166c5e08552848f008412382df040e07f4588937524261b642a983411f9a111c1f082e314a6319c5a48415181d0b8e220802103be111c1ca8c7285bf111c7e6802126ea091c90986d90aa60ecc2758333068211040ef822b07c20b8c7aa82ed18e632940e192bf0f761f0440487e907ba1d1c3af86a705be03045068201072b2d5420a8c1a85c7111c7e6802126ea091c90986d90aa60ecc275844103be111418c82e305db0f0c53f858505d90c665608f6129fe0adc71542ed94fe0e7453642e398e60a8c60d42479f9a0084222844708820e6c176824705c60c64b0383950eba487c5e083b308dd0e567e6802126ea1114223855107660e541e9c2b71ebe3da41a58f608767057c0ac8a7e8633060c18c81b485c700e41418234848f3f341768441004215c41cd8fd90682077c9ba8223088a111ca51804323725854b34860504ae091c1418127093a0ecc0c781fd040e06a497c8bd301c60b8c06082b7058a442c5068df11286248a171cefb05c60ae45ed89df01ee387a1d9c1691c364be444883198ace0e7a093c0212c2a46e4a51812685db00842b882ed29fe487c90d8365024f049c103812b02d21d4c3af42ed888200842b8839b1fb2111418c828305da528cb0a8631093a106c1a590e7070b0b4486642ed888a008418c825726ea0bb41b2875d093a18ac0ac834921ca438c4a18de086cb0d947aa90f706ae43721b2c3651eba0d2487543198fb259a4a95831908360d961b1834b1ea50a86010807d06ca0a841c292132946487c2b882ec870b0a841a08365088200840ef9375088a111c1c2961529fe4aec2a9800b0ae20bb492783d301820ecc20b830f15c2433c39790da87a739c42a58e2485db0bb40608e751c4a0d24739438585420d041b280ef088200840ef844507a60bb4060838502ae057c318839b1fb203bc9ba94b10aa602ac30b8417061e52f46324385818203bc1e9839b04560f840e687c10fd20b6c3189235007e52c4a3c8127050602ac1c28ec88c6315c4739849d0696106a1e9c4eb0db20f4c24e841b06c618ae7ad84219ea20b44712441ba1b63a141689110854300841b282a101820bb4909841b02ae0d0422081df26ea154c1d982a308422b8456d8a93157207f450c43b385da2b2455e8ac31be607f451042a18836055c150834106ca110401081df26ea111422383b30eba53fc95d8553001618ac187854b249e0bb41cd815f0c2d18ae74483631d2d152e187854b06c63a9c29f8c0a8a971844305876b0d9e3b121d9c2a101de008422283b324260f4c24e83631d2e0ae476143b382ae0a841a080ef088200840ef9375088a0bb41cd815f1fb2152c90f803f0aa651e430b82a3061e0be463283b31de9185e6068e6917d9152e150849d06923a7c15c8e8688370a841a0836501de0084222854b05da03041ca94a32c2a049c24e8efb05723a7c1a58ec2824f4dd409343958042111420d82b90c2e3dfc7b98e310696487c1ca46178eba53fc417454b81de110401081df088a484c36c83d30a960e547158e27061e1cbc60b454b81de030415b8f611ed21cbc5768a5a88df11bc15b82c51ecd11be71382b91c610f4e90d8cc31701)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x271e0e183e707f6221e4e392be813b027423fc47f09e210245f8409d83f202743a68886813b056c2c38437043208c404e807c91bf595463441f991be07e4534874d25be070c1f3928b07f2295403e83a7066a12b24e3d2a7103219e23aac6110da107e6389875503f201f23aac15b0b0e02760bc83af23b236bc3d98bf11036100c04e802e83f3062c21489c7251617343aa81f907460374b544a2181ba5a3a46fd75d11be1d345168887886e2cd40e183e7110e284e37389df87ee1d824e6d2a71032288246fc437042614f496f83f909e205a4b2f815f07ee3ca2464c0690a2a042a296c3fd0816319a1c7c3bb2cc501b609b806d18fa3284509852d139a0e3a296cc0b168a31f420481bd19424c4450083152bc2462c40b91e4871f1e04651423d819e1182036c9df142632840368781194632843a6928b00fa29f41e38c6307ce0fec605821b14020c5421e881b0f665344464406d93be29f465083c7142604dc5a281bd02ea1e0465188df00fa1c1c8e084050f96462c3d98801102e4a4c1c78065047a14b464484a900da2e2414e8309087a17be1f9802e8a5b14b42f748df99421e0465181bd26b20fe446f4a21877610f2509c9df19421e1464e49df826e31f2464d1dd1911229ead18fa68cc70a8c71c45b987d6229a2d9c1071f4d04de09b85b3162232722d9ca7d15e6198c2d991f9194205a40ac83c31e4d16ce33191dd1912198c102820d23ba16cc28e84bf165e15942dc91f68bbb07143a484191f2516e6aed947928c516ce33182051192473c2888b45041a28042dc8a7d0b3e164403481750b662bbc62c8c95037a1d2420c943b0f924b2c3e545b382ea16442ee847b0b6516e6018820d140252542dc88be91933284331820d1402081453e8c9310722d123e8c0cd08f614543e846f1af0a1af406788c88cc704dc64e45b98e26167c3a186630f3e324a2cbc423089104360e69379021913ceb66945686b3060c2d393d50e2e4abc6b0873f24de34da09bcaf3024f04dc0938359142610a496f8a2086b304dc631807d2cf600bc5098a210e9a516449c8c0b07ee0a8c19a87612dba437a10fc5b509e5049e10f8127026e284c2f1874d0b722884b1785a728864e6c327937f255a1acc1fb8e98843f318c09b8a1306b258dc381807d0b2e1e145128a2b02f6087a2cbcb3b29b231fa1acc7132c6d04de0938c630ba60d6409b959b181600bc15183ed168a165c5008371253e52422cbc2070de21ba42cb82ef19411bc63788fd0826f0d6451381368d8b0234ade4137a5ae174c01783ed026e28041b887bb23161b1209bc20728b224e40178d63026e1d742d78c0a826f081c0158e991a021ba409b839506310d662e98c0b14620d640fe84f5256601f40ab840f07d60cd4ace87bb1012277c01743599462169c60585d3168a28f498e86f306b22804a4887c9254e0dc401743598e2e4e6c0c185a7040e5a0496d8359147f49441d04a3d98162d1420a8a3100fa10d437083eb066a519c010915a946f0a8c1a04a2b986e511c5a346c580fa511c5a2437183861b12093ca2b024e29f4509874d2516288450992df07f20dc2093ca2b18c64d2c6058a7d06ea174c0b483eb26be05643dd918b2bd62d142118127082e328a093cf85024e3caa515ca2b18c528d6522807c9463328c3bf8ca0945728ac03e4a2fa88e0a8cb7187c89457291453e4a2990124c92513c42525bd28865108c7c944b1e145a34a238c6a18fc3a04a218f0a328250cc2511abe001cb974a139426328a50ac50f0061284e3c18c7c94230f8401081d103764b4a507c0c3272911ce1168472940f03040e6437198fa2d1457983f106e113d60c584230e2e0e8cb9992d3038e07dc2278df909e927b606083f503a520e628a883893bf0a8c1ea49dd87e25c7a4eac9d513ba420416c8e6093bb0b5416b8eb293ab3afc84782d323552716343835a8733108c06a4397872e0e6424d49b182c63ed2280c06907764ddc086405f80be15ac2e78501164126bea578b56935300e45db49a59c5a3e241628f56933f4ab43b24953a1da0bd4784468f92a61a3a363cf0b21e61b1c15e907492c32dec5bf49538f0a1e045c9492b81560c62492ce5520960b4483348cd919a554a491c20728b523bea9c9530915b46d44569552919b00941a484ce916b24bc77c83470696068a456c34b0049228e76183571d3d228695d94a10ec92276026864529c522460918450910b440c1788ef0828b00b40a24861a1ae3a44160913290bb44bc74782c121a9212615b82cd21fd20fe6f1910319c64272402cd9d1d6e338c73642c78ff6201415d82c71f9520167cf82b51f391fee7d28fd105663f923fbc45908b6141c01847ed825611423e3c02f059f523c3e387ed056a0b3c82247eda0b20b0c81b47c7a91e52ec16a95d48c6318c4017475381564a048fa87628e8f307c5958b3308262d3a397c13105391cb698587428e37335411c46f190de1b96b6687628dc71b8c83690ed0566447a371c6e3219e0b1c81d46e385760ad482646d98e9e1bdc3b04689a9e6287a275c4eb2bda2c8c20b8b4e88d30fb4234463197ae18c434482b717d51a263189101059a3a02318c2cf05a20ae473b44cf95a23cec2678f388c571d7418c462585d2427230bc74b005d12ae0ac84aa888f003400f816c804b0094223413780fe) (ReplayFast.packedGroup 6 0x144656453d8436100a290c76b087912b6205840117e5100e028809d08051156200840d166d10c6896843b22e1100e21b9700871b022c9dc4311862230941fe8be6866f03c4751431188060fec5fa41db85ae39020e0c93d126e008a000c66f29c200020dfc3e7271e5672028c09d086e0c442ef859f239e01440df86730862076c0e0852100f906fe02884550621059e21b975b041d0146188859f013a175429e8437267a118c19b816902be014420583f102ce01f438b818b071a0c540438a690e9256743dd92a7101220640dc843d06660ee41d0874314720a14b588cd0810f0fc42ea83bb087a206440d92a70ce21ecc9d692bf039a1cac043932f032a255c0df438d87e2102c2ea89ef1332070c3a4959d0b0e0eec1c64167881612b40b38a6880a329544ed8bf10b0e01445208734866f118c60c8a0b062a0cda290c7170306351c9cd839f07461bcc6039251139e0a2c0da4455a3f210dcbae820e866f118c99e859f0baa057c1f883370a421c5c22a8a6d07fa4bdc9538819087a0ee439f874314761b9c33f87350b0629d222ac5d502be150c1f8853d02d20eec2ac843d1032206c95386710f664eb40e692bf0e56021c997819512c606fe0df86ef02ee11522acc18b0e2e10dc1fc8f610e865ac41d1452187e23094531852114b1150e1f889f3133a5674290c3fd13990cde0af853d02d210dc1ba8403085a0cbc7b24311813a0cdc1888783066e0274188840b0a420fc42a188d91695150e1f8815f0622102c2ea85430ab231a43a4959d0f764a9c4048819037210f41dc834b171e1cd42bc858319151566188807d129231a22a1c973111e58aa290ca810b0e0cdc04e8311081617541f883bb18d2070c3a493ad071b4d843dd92a70aba202444c88191b761dba0b3c3bb07e2056c205870b02ce05e43d787b10f664d0444c92a710365b3c9b994e70cf10c46654858106220e346a386e70e6a31c21c6c07d1a7612b4638431187e232a42c085d5150e0eec1c6807d18e24eb42a183fd0e6a2d7441292a709221b9c40c8c8f087a49941888b96871b36c46384337813a30643c18c10863b004412a41c19aca252459a40519292101c38585db02be29a44ab895b0b0e059c1d781792eae0fc43d787b10f664d04953881b071a5b3c95f81cd14d60cdc3268051038202fc18e87910485076e5a981bd07e2359495f807d0f76351c8c586e7111615642c181db191e14845d04a6b880e19e2533c5d5166a057c97b4a59984a070c95f4a57830201ec0db4a418dce396246ccd650fc62362509c51d27e9273e2be928f2e5117be2f78a07005d115603484548fc7273c03e44f18e7e492c3a143a58e16176c8de817b01d5059e2c38166813b0274796874d086e0e943f1935907f213c23f1c09d1e5a0e943a684372ede13c650988d8874b027427883a5267a2d421d2c09d0fc60fc40af874d086e2d441d28c6e92bf130436843a594260e923f1c95f0e9a4a2c04e8a41086e01f463787e3095b0cd4256495f8e9a4a2c04e8c3d18262904635895f095b070c1d383f1095928aeace87bb268220245154a4b805e0a8c5254a539f7a0bd47e84a4f8a263232525c1d71fa129065208c2308062fca524c1bd16a1291e06089e689e3292404e8a85148e0fe42788b50948f4d645234231843208c2524d3c3148f0274637807d1b622a12520c3fd07f62f9251ec71f0852524a518cef7260a4342352c6a5267112ee7fe843b1fc9027638985e3013a12ec3a68775148201f4a2195a32736351c7d592e7148201f46a386e727363eac51e92df07f21c4c3a6877514621b42520cd65147b1c4c3a687750d6e4b7c1fc8a3d267a169c1f88b25062a290433c843d00fa0ee46a38b0b166a1b9cb9a87350b062d02520c817106e2cbc8ee8b43047a2d0251ed33d25be0fe451e807d1a8e1b9c33989b907e2236251ed311147928c63498e9907c2236224fc49f093523660de88d8938f4f5c6c948d9a57e2364445488793461be43af47558c161d5225dc09d0bc610dc25d88871462085496f89c7085528f66b289b894630fc42c08a3d25be10a403e83f90baa28c440b8819103a2024953867110d25264288851702be24cc0e6939318ba02ec22e92fa9463160451e8a3125be10a403e83f90cf128c62d38a312d2d28f62c085a713de28c6a5b87348be30fec2f848878976280c1f88c11110e2d2c0de97492bc1221e4b98c1107e21d3463481c307fa221c945807c938f510cad19724897702742d385e30baa12ec3a689c728b22ffc0c194432b464e6c6a392b10dce1bcc37c86c50d9206d40ab92571082212c8c587c525ee2cd462e8bf1037a17f2515c38905c20f522f8c40317e112ee04e874d02be4b7c2f88c6907ce10dc5a584bb085528962d3973505120a1424d8d511a9a0d1c68449c78e9a17c66b186f9111e169c389874303c6517225dcd470dce0e960de85d503a2597495a41f98266138a04ec43703f2027425d85f123fa0e9453489c700f917c62cf8437144a083c2f84a2582b6161c1d2807d02f20ebc8ec93911b5e1ecc3738bf113de206c2019697256e10f21d2c59f0e26062c2148bb5074a2e7204ec1f90baa02745128a55145a26645348a2787ce057c71e4a25813a10dc0fc821904622954534807d08060f9c5128817103220249538932944b295420191fd0cf1)) (q (ReplayFast.packedGroup 6 0x2eea29ec7111db914b608788ba8a57045c490402d805a240227cd63f0091132609b8ae4896f1e1402440878e4a021a256c12126a5127e2d2977e891317fcba844758df65d3222ad6fb2d4d10f605887ac885f15d4b3f442d8bc213e2204c2e92e3510162c9854087fb089425b43e785fa34c2183c5150f3d08268578eff0606457a0ffc33514d106fe27483030d8501463c0804980920144043806c809301249fd8087085a06fc0ff8c6f0412021c5a891c70f924d0c9cc8cac841301242ca8b2f23ba021c216820927f606fc0ff8a4918de1d340438b51191a32640bd91c708121f420dfc087037e0f9c63741bf810e08242168c6f010e03bcbb38475037d0826216804927f60ff40438405041207fc7969767060d1016024842d2796021c29589f107ce1014bb381be885b0ff403e440180d238221fec08700a201b41fe80490b2a1004024975b009210dc205c20f2659100620083fd0092021c9e18a89183610bc0b58a0d2ece021c02483bb02b2102c496843c8817206c3d9819500d24774648440187fa102c1f880490b2a021c22a8049010e2d4454281bd08025d6cbb3440b810e305c0438f2d010e01242ca816b2ece0ff42058049010e2a1450483bb087a205c8ee8b2f106e10b223ac159150910160ac899a87fb01242ca83fd252a101499e95c30bda2cbc2648475029f165429a85df0e9a1c7cad0962f0b9e19640a784890022072a23fc0cb10611016043804907fa4cf42ca9295080a01249888049010e2cbc60b8b51191a384464c81bd0ffa1af4a13846087fb0ff40c180490b2a14d42ef843723ba2cbc23a874d0e3e277c24d8c3a88eb021c656442f810e3cb21fec3fd00921654988808708aa012460b8b511412032c25987cd23ba2cbc41e842d991a08f464c4405a62228221fed33d009108f635e823c871305fca3943118bc21c84b3e4307810e26ec18381bd2e3d0c1e4f3840513750126043843700925c020f0c45908b62852024c051010e01b41888437060e31bc4c0874d0386329c76a83fd07122d44216962f080e1adc64c85fd01a207842aa8a090092293a216c0870e9a31bc21b807d085605ec8e3877708131f2c381972c8713021c637843700a201b4188859b1daa0ff465385d307ce1d34945807d0812055c1c49767141219e440e8869252a37546464409866a0e9c1fe83e7145606fa203c74d2c5e166c8c286c90dee277a1c4c17f03f606ca188c087062210dc7968b511daa31bc1fe8ca70ba65b2c0438a848623021c21b97010622021c3a68c6f251628d45424311810e329a0b3d17b21da0bf4784409d8c164942043c087062202741c4816687b31bec6a343898df6351c21b93fb27664f2a0b3c311013a021c028838902ce01f45ef80a3219626143e9895882cf23f447f90ca813b0c442cf808700a247e48e78511080e1c5c0b3867314022d140de83f1085a102404e8b2f192502766518c630e9210dc06686b9268602741ec442d8ce6280423a842c881310242068c0e885b351c37986f92736177cad1944303061c5c8e7859f28b21d34958896f255a1a744c683a1093e14ec5128a18880f0c44043805107122d1403e8405037a19cc500847513b90e2618891f90b3e021c0b3431180a20e24b5b831088034ebc1dd87ce8713014404383110a9e055c05183890f0601f49518b528713028c2a78437169610bc1c4807d0fa631a21c4d26d187e2f64636421f950212b465441e9880a310a04ec3332c99021e028809d010e07a499e846683d3473c99e8a0103d24f0c1f884751946087c53e8159077610f440d87b3032a01a4203421f8a5a10020f4ca01239e144499e91f90b3e17942168713165a4b7ca2c874d110e0fe40f481e703d61adc0b483f108ea11fc45f8a6514ba294419a83a70cf250f440b86f32682202441b896f07124c941ea8a7705ea087a23fc3f1239e167c21b8159077610f440c881b254e1ecc0e6819501e201a4669852713be15f48f8896d186911d618a8c0a885b328c53e8c632a4a01f2203c527191110062008bec870307fc9fd4087813a01440438783080e0e0464e86fb1d750e0621b821908ce29ec0b48380880f0fc4203854f02ae31a44b981be880f101c1f88c6110164e6419a83a7101a4d0c4008819071229ac1758c0887733c24181917a810f0274028808701460ee42e9854f02ae5acc63892f7254e218c43e96b9191d0ee604380a3195106fe1d383fb0cf206fc40b85ad1451021e043812725be10a403e83f9140231841dc8c0907e20cd433c881710120f541518bc887730c54604409d88c60274028847f0a7a1e0c216854f29ba115c0ab86fb0bca2a040bf888f03f61a8c968847507723c7a216c375080e1d9c21b846703f60e9c2168ffe877322341dc89048a7b014404e847f031e119a256c07d176231a223fc783193911d6a2195a31119100e2848030813b014423185e5086e100c04385350b321bf437d94dd12f211d44ef847f111e07ec6a3809c88ff1d442a786fb0b3214d4a83941b02924e8c98586530e75100e05184630623049c64e409d8bca10dc21683112c1e03547df8951127a08fc4864087824e327a028c0510806027498880870baa305c5a88a09144e31ba04ec09d00a22a1204ec051010e11fc5a840878a7a100c99e809d00a25d9c2568a851412056c043409d813a) (q (ReplayFast.packedGroup 6 0x4202138d02d04e2430245dc64f0cae1d0a453d1dd0da62eb428e93cb1add0b8687e82e1217d223e34f89c6910f088c39e87430c7e3bca442c4f9005d21a6483885e8c4b189477882e11dd518961728624907b040c07e8eb090630c7c6dc46798cf2382407d8da2904b0a5c32d96f08937126c14f481d8cd2505455647c595f61f1457b464b92d6261c3c1897c87e7192c1f945b78b6e2a6240bc5fd10b217f440b88ed0446207439e863f0ec62b7c3a893a32616025c32f94311ac25af403e8d411439207647682230c6a19d4a8048198e2a540240bc7cb15f61f1457b91dd16222bac50e87fd15e218b41068205135620e454c47fd9426159459747c58efe1f12023c03f008e13823f7c10703d60b9a3f2c0e500b648ea3f0d1f50ef11ae605886b880e7009c03947df9d6e0bac73646618cc237b23e5cae70f962bea178c2f1218a0ba478b47d3a5e25c023e8c0b103dd1f3e3d397008f9b36740808dac81ef03dc6ce80f31b4517062e08d9c81ef03dc07e8e1c812f4ab498587430aca198202cc0970136169c02c47cb8f021f1674c8afc84fb09f413190c080b7016c072426184c237ea13cc27921651eb65018a090efe282a18fc1032015085e0f582168007378c7078dd905c20c7c3f987ef0f1e1f84001479f99c60bac915427b84f6382c13c917684f709f413d8dfa8f23064c76542e7910a0b9c1728f168f1744cc13a911e8e470984836426f84de373413e908084df09c41378e0a8d832ad413782591bb11ae60f584708c5b114425d8ae688cb1ccc8bd40338c5a00cc232968719c90bc617582f11dd51a863ba869d8cba095233ec78b0fad19e608180f71e2119ce08884508c9b26ac563831515cd17f63728d928be333cc56945ef8c76225a2dac9ab15d601a450e45ad806a580a2c2c6a124c5160e6368c3f081e30522abc02b0e4515567108e450a7e39322a1c02b1e6113e6015900e89873a8c25ed06d057a43b20edd00f03b63e9225bcea320da0b5c8bc449b806a5102242ce1b283d11fe4a58235008606ba203cd2f139d0fc62d689ec872f0534a94438fa10a3adc15e910287031bf423a4203818622340be8181141d07feb0c81e997a209420e9c4df0272130c9a641b9885e06da0ced48b1c81053e211820116d5042621196bf0bca229a043c7211c51014680882f71fa1012608481ff0e3e1d3402487850eee0fe40a780870092164c028838f1695053e101810980fa04241fd808702f201242c9932a821301243c281e8810f12dc0248781010d02766f59131092244ba043c3f1029e0e0423f81ff090a12f40e980870212060c38f95c9033a166c1c6808b0bc610dc0dc8407061214d4ae480870cfa126c1d0809d240d06e602483bd00a2060c38f95c9033a166c1c6962902ae178c0de84370a8620c440b881910124a9c9b9840700a258a429a95c909f206e4199839f074219f41cb44f997de034462d44bd83a6021c08480512c5606f4b148543102e462c60885fd192e067421b897b080d12160288a02870311fc024805100fa5364634414f80920e04028847f037a053c1f884850e9a1c7c3bb83f9097a06f4077805100920ef44b98830897b032c608448589d6305418a80cb123511fe02883811695053e24281bd009201441de83f1070203bc58f814f17c20c5423f414f80a20fc44b9814e890b01240288381086e03bc10a83bd16662cac5a783352c6e1c6419e8ff088c300c406e88f4885737ac0788ef6870312dc1c0440b8d22013432582f707e7090c3ef86c0870300bc0e9838103f60fcc024843707ee0ef47fe43db92223aca1d8c52d014e52c414a4381805e01441c083f3086e0cbc1fb8049077a447a1c0c30d06362762101d3c303ff0144b7f8048819f002406741e980a231a20e9c05100921e14540416b975a35ba0a7c049076207a2067c4c328c50146067808700a2042627c806c80a301440a78109267a102a0a7c049019e021c036936d10961f143ca86ed0b0a04241de873514ce01b40af816918e24f0c793820313262c4c4f041098092033c043806d02be4db442587c50bdd033e024878123ba012406781ff262204240b5874d03b2165429a8b2f13de53640a7416b8e9a076406785950a6a2cbc0b5814f829e01f20b5c0490e0e53648e3817b18ba155c6294109819e07fc988859502d631c46478b2f0092163c1ff81bd03b20ef41f88c9b1742145423d94970d7220c4b4d81090f9a4a9c9a18315105a20f4b0284610b6a16ac25e83db03a61f9407e938683ff0e0406781ff08174c444dc4381a3ba165459780cf0b2a14d41c081ff16a61d340a7d5a1029e58bc32c895e8703033c03e80ef086e17c499e8b53165210ac59280e92a163cbc780416b819e4c440b541ff8702033e8ee85952eb610dc2ca80cf081505ae0288a0a819f1214067816b1332165459793c303fd1216024816b019e1e0450540cfa3ba165421b80ef0816033c0248485078e4f0c0ac855500d206543d892a70bdd156625f8311284915560288c8e890b033c9e18554819f033c2ca843701de102a067c595165e033c0ffc07d02f20124383859316261ebc9a091c518ba121462940cf80920ef421b8595165e4cb42aa874d13be5b7403e8a6914f207fc5ec81eb019e29522aac0490f022a1a242c5d90909033e0678efc8a874794024454185a2) (ReplayFast.packedGroup 6 0x9944f389d9051e25b457a8ac700e203042218e40892329649488e0e805b09b4149828f005a04b424889e5007a19bc48195c5051e13e453f4903825a13fc74a44f99506064c19795db09f216840fe82fb14a919beae28a58892300b4096826d05260a3c12b84910cde4a4453f832f086e13e422182f904d23044242c37d090a2f8c9a589028cdf09b41478293005a04b42488753009a09b41478257128e0cbc221826904ca29f2248cdcd1bf62964055941f06be36aa016c26d05260a3c12b89e1009a19bc4f28041007a571453f8a41125a2a0c248802d2a4e00a2337c26d051e0a4c4f08b03252229044e380f9160e0ca433789da960f251c0948aee960709b4147829313c21d4c5814b0581f22bd4181832f02524042581ca41138e24f407c8af580e20ca44ed4aef935601244fb49e18ea6296242ccdcd05ae3672391c7650df61b9c5c7804916fa04dc2c0873516e918963128c40828718740a143019ab6355c391426d84da2784180826d1d325be2180c3010176216445c43018eca1bec37381cd17110996345876b06020fca02cc7370e72016212cc259209d01669dd805884c7363c13282631c1509e685282791bb11c8e0d28fe484db216413642618e46098c13047239bd6099c88f426d93c21c8c852902d04da42ca391c9e104b21c8c827425984b6096488f49018d8224048274073809a01ca576c89715cb18fc3b24ac5abde1d92555c8972b0618fc39e49e190b200bc5558ac513c20cb256dcdb91c8203fc8054ac5955648c45624ad18ed63062562caab15870a9c55fc0b709bd2ae67d28fbd04b63ff255bc5990b46485a55ac04914392ace08e878c956339b46ec80ff217d2abe42c82a695571d4c5554aad96fa01245534aab910a0cb2554cc8100922bda483cac71822160439a8bf0839b2a9c5c7815f0baa16040e691eb0a891f6e3ed8906835b06b43edc04916f91216026837d04821f6c40383c9031e064c2428a82954b58043b245f18a5a51e41358a59008217c2551c06124f12a5649c8a94863b197418e82a89543196c6828250953723043a185a301352a5e8ae8e9b05ae418254ad5c512d9253e034819317f6253c5fe4a938df223d449e8935012d2a3e47a893d126a2f0a34dc65b2a6a335c12884250e3e018c3bb85c90d365132546c125006a578a545d74522e92a266f18dd91c0a5d846fa4a839eae3cfc15f8f8894ff43b48bc82bf20d9293e6b0942d053525ee4bd89670f0626124bcc97919fa42ca4bcc97904ba5d1c83649799b9a096c6fd495b8252251a337c66f05f121e625f95329053256c17c466f8886251a1e2d2d5078919ae6f182f31c09123e2478a4e88cb298c496862309262b4c41488790cd619bc32184648be3298c4e6892d0c46191424985f084bf25e412f917704b6420253ed085057e440a53dd1a3217a0c0c7874a778bfe094253ace091b3a03d46d141438e66050a536c05d1db524b649691a094d7110c3c64a67a35643fc1628eb294cb123c8cf8a4f892a381a17cc2f9149d123e24784911c15254e4a990b28c471874311908294c7261c8d54a5394a63b5a442c129110929766198cdf05ea34ca17fcda305ea378a17cc2f91dd60bcc77842f985fe0be484e4a599b9a383415f8de294a30d1c1af8f6c949f3c3485d82f521f1292681e902d05ea3b9212fc25f12f1290648291a6947728ec8408dcd04fe41b251dca3b04e609d47054a3ba2ee09dc6fd4961a35a43fc17e8f1284d343e483d82bf232d097e134825f20d91a3e347896092bf257c7364a2b849e09342ff8007047128a675b8e6d05ee39da513c93d144b0bec2d080509433468475782c521f5285670596951e2509ae1358d8a942746b41818f12941b279c22181da93e33c5470e82d71dc9279e83d919705ae3ab24f0c13503b525b64af896d05ae46bc1818f1493bf5b343ba49ddad9a1de24ecc5a103b5273e4b190c2939b205c8614987a1020afc87f426b930e097c1358dcc938f3c544cfcee5057e3bc24c6cde31c1e0bf46d14987a102382c12e90c080a301447de42fb930e0bec86282f32205261e87c919905ee42ea4bcd0c1205a09d485942fb86020bec84e4973823a076a4b6d08506063b924b1ce6d05ae40b24afceb7060638724adc44309f1255e85f8dd901f23baa49ec93d218a427417e8eea927b24f46db82f71e2d24f688183031de124b683e82bf21f5241687e82bf20fd229e8d483031e21205e81682bf213914ae40b852b0ec61d3445347c58e9e4b345cf452b9d321f142958817175a241457b8afd0eca1bec3c184c9125a358432b928d1b26486c318492d943a05a40ae8f62924339f4a12490d9d325c02480c25d1bd510ae2158e8a911f193ca80462d81f23bda295c52b0ec61d3445388168a5724343b2881711da1f142958aa71202236432d82712bde00e413d452b9d3224343b287c50df61be457b891b102e2bf43c18ae7111e14ac90f863082df05bc28c8aea8a5711243168af311da1a7c946930b158e196c6b0829d143a05a4295815d1d960ba47a741ad95562a820d2c1ad034a15f248dc223044e364a486ce99120b241440b490795522a843c28aa4920b193c5d486ce920321ac6c948d9844e1a7c4cf46f58dea4a6a45fc59727360842447c88f1b251f3641e87cc83630a7422481b108a109c6138825904ca)))) (q (q (ReplayFast.packedGroup 6 0x112421e82450e7a18fc22888b30762090410888191ac10906083824105e10ec613680270c4e064c31881a9041222e41488449087a0914459845128a6024438a821111b20bc4083424183fa341404a42098c4e009c13681a9089211440c9891b053a19d433d820903d62eaca804209923603dc45995008353009c0c986310c4e06a421e8240835306a401381930a5609b412b867d048a0824146424584ae44d488f91331dee0914399861d009e278489b42458c62095c89a911f22663bdc32287330c3a013c33488730faa4f8c1ba8379222a1b5400c833a848306a4122420981e603047898f151e121914399861d048106a60138193117218c4313826d05221144224867d01ee22043e881eb0422576c0d487cd0a36238490341a98bc222e422886350522355c6f58e8b01fe44c428d961f0b3606a409b94a72e2e238a07bc0f7085506c605381b08327064c10480d7005908260c980350c4e009c2288123094a364a0c9c26d004e0a54614829c805b189c01681930412009c22881230c5a14b43128e991a3d064e0168627004e09b41488d93015600d42288123018d00b6013826d053a0ec431380270fda0ec43138027123600b431a845102221d4c34686250ec6115c3e281928763009c136829d005a18b41d8802c8d1b53ec3b1467d9d321eb21d8c02704da18d448d94b107620074312888f0327347c3a681928c5b02aca584627804e17de295890d155217c63b286e700921bec63e85810e6a312a2e0c1c3189512de312866e87730b441dc91af0faa0baca8242ff8fbe48a417f4243848646ba1dcc2ff0b820b4467191ae85ff36746718eb6851b3acc75a8e1d122218746df42438bee090a122c027053a09b2104c027052e09b20c9c6a50ee902c63169130805b09b414a802784da00b401390c321820824194802f048a39b44b182c5051a42746ec90b30e66064c06080f11f7a3bac22180b12ad242ec3f090c50ed62bf20c9d0b31bb2282439e94a31e9e064c4cc92550af63582122c26d041200bc194802d004e430486182570c4e205c146803f296237648599479003a02a4399824512ae135485e826989261c3c56942459dd6430469a89db1412051449e90bd156e221a104c02d004e4304861826d04ae082412280ef005e258c1468dd90eca42cca518f4f0326250c9ba90bc848b00b401390c10eca42cc7de8733043209146b087130e2a192c4bd86f92a0108260138269005a009c1368fbd04321d9490f90b3205a0a6c050c1a706be3d3a013c20904da028417f802702422afa013c26d0142082417f83290cde089c077802d04ae12dc146802723563c54706917906061ccc8d78245028a1a7c36a873d2342007431f8ab70e59009e136802d014203bc194820905fe12dc14680270daa002445040278cde09b412b8a1312be0ee4520861d004e1ccc44e82450916124c39e8a7b0df6485a25bc02f04ae275449084b685ff0ca43378125022604b40949291114e36e45828ed6841309b4050802f065203bc01682570cde2214153828d156600bc53382a705fe254c39982450e7a528c4d281930002124c9ba8a1881430284ae2826d005a0284313802f04123ad478a881d0be10826136802d0142189c12b867d051a1a3449c861d0c8a00bc520804d0f960ee4399866910e61f5410493e28f9717c448889448d1b00bc75985f11272284a33ec9d9005d189e05584a5296200d414d42458f96012464140a184da0284153828d005a095c197802f048a440475a85f105e6271c8cb45f1958e03044ed424594ce19144e789cd12da187433488730faa09141be8a6b1cd5121624282f31cee03fc87e4485a32603fc756414385ea39da050c02d0142029ca588142848319a443a885b0d61050e2f8802e814300b41368257014246ac8808f150c8a0bd490587d71046050c120828d1c1a2b4c8d084d5234e03e44ed4241805e46ac3118f15152a45e20a1d10105ea19ba050c02d04da095c197802f14c60a340a1804d04821874414861d1e12254c87684850142135424a9174848300b4136832f14c60a340a1825721fe3c4cbbd91770d1a01344ed80f9201a469422184d5232a467c1be86270cfa0902531c02f04ae298c4cf861d14fe2a5602788298e6620a44a2481d860624e48d7423b8e662072104c37506f2082411d87649483382c6d18dfb1c1e1874027873313c30c0c4a249d984ae275427c8921805e27c402786230e6624844a2496d92da3a8a4e7cd9d058a378a4e6c733122225b616290ec8287382c6f18da3028637ea242d177043a45ca134c1291f7900b6136802d051e00bc4e78753139900b6017826d051e09a40168485065225b408e900e92db0a9c3378921927225b2242c26d051e09a41538227005a3ad41498e0d090a498c05b86010c12184c49049c78886403a490cd831b0a2482242c28f054e27c40788a9513b509a6017826d005a0a3c841917904d2279401e848484d300b413489478252403a242c35f1f1109a60168f1504da45e41498e0d051e095c1978753086e440417a8c11128e110c2428268805b00b401749039c8203c476b466b8cd63ac40788f108cd703fc07c8e1c8b4319ac2d08db890b33c4417a90fc8cdf2b1c0248bf884cb289c038402d84da00b414782a71272099227cd06d05ae3a8a132c28f05262164026825712ea) (ReplayFast.packedGroup 6 0xc84765433184f600a417fcaa50c610a3613d8277033200a401382250eca18fc17f9537066211442248201086a0924146876303c24e8a198d6f90627009c13d87650c7e00a4182c30504710bfe13d87650c7e09dc0cc8029004e089431884510222347c47a82e70cb65402137c891047506760ce8fe483333a640148199117218c4295802704de0bfc189828505061cf422884490dce1ae407b86fb026e0c9e50185810e6a27ba189c0290a56009c0cc82ff0e4622e45628305800e00e4673824285ff00a42958027033218c413788b90f5a0bfc14180f708a21ae422442ff8052066429587ad1a3e5be41898e8b0413030401741998052009c0cc82ff04121124212804f27dd08260148027060a14ac02487650c7e25ac0cc865b04110c160cc80292522364a17fc0270332196c1128bad0d9e184ca804199817600a4295802704ee0bfc3bd807d04f618b42288449048a109c1738c1117e22c942e981c30332511a17fc2770052009c13d862d08a2112412282e71a3e1d9437d86e7120e04da173c2e714610bc632a865d1182514c24d427b805217f213bc0290bed09be0248c810be25c02136cd1f2df21eb41898a30848b01740f59612848709ec899911f04fe37aa120cd1f2df21eb4189878b209d08ee137904f1bd609dc8994145880e34b46ab40b19bd63bdc88f912f22661ccc0a240a5a616358204fc679016237aa04cc9031b7100a601380290132196c434928c8133009c0528029242a027c0778af5005e02644ba897313e20c144f39253152e08ec841834722f108ee0138029242a029401782890132275431189750c86095c27c868b047508261129500813f009c0528289050e095c0149215005e1d4c4ba89d50c46190c04f908322f2383475a87330cd221d4411909506be0d1c7c4915d029a1d1444191a0813f009c0149215014a0cbc01782890ea625d44ea86430c46095c27c868b0e6619a443988572b8a27c404f876709e6277421386bf09ca384204fc02700521d4c0179215013e27c20d4c66b14e9064632a8ce700c62a8a052c02700522a8405240f98caa2742052c02700524854472802f065621c43bd809913e225d404fca0d060a2b4204cc753005101be04c87428097225c2ff8814805b0cdc7844029804e00a41538281155d00a601689470051010638f8b90805300b4013802f00de22dc706832f065a027c12b828114fe46ac39980291e2a27940208269234100a6016802700de0cbc04f91ab065a0a04017804f0cb6095453f873304ae10dc1ba88b71c1a330c02580a509aa46845698493104e20ac403879d079200a40c7925b150502968d591a7092a03e433e857913f901be017802d2202009c8d7832d04ae0a241408287235629fc70686430c461ccc232866909aa010443991a713ca215c1f38f1480b301646a3402d804e0294037802d065204b40d4402d804e00b414081908353196c128869b10f21b4a016c02700de22dc35b802d005e0cb4248898704ae29fc3998269125a135402081a913ca267a0d4c987120a03e424a867d078a27f2037c885004e01bc1408aa480df009c016802f00de29640c9c287065901be017832d04ae119426a804113ca01ba0c8d4b11b12004453b404d809a36e2075c113065d034e9cd88c104a90296442832e81430494198404d9c6e4032016c027005a013404fc28924e2335c9a58bad0da6477c91b406f94fa267c482968d01f232da027c00711e500b601382890caa357c0138289005a2ab4abf802705120cc40948fa504e63ff2026c02724e2078432a8225163100b60138289066204a46dc402784da095c013852b0092013486190a5005a1c94313804f21820a7403786311cda10f41688eeb013e3382037c297053a114412b806e809f009c016826d009a013c050867b243502861368027009a189c027802d0cfe112422890b3214a364c8168295006a10f409182410142084204fc61d014900b602690c3004e4294295804904da095c486802d0c6239b4168804f2182187404f90b3087a1ccc7758ce1014b1fcc3f8887710b61ab204fc04d04da009c016829d009f430c8528e6d05a222e4295804904ae0a446ec80fd009d01be091862d0362429484e82b91dd618945d380a4809f0c9c3f8885b0489013601381930c4e013412181a8809b009c0c98631009a55a41368027123606a4104862708a20a74026811f0cf619d43fb9500809b08241368627004e0a7433a8449035203bc0c986310a56095c037804f009901be33a86d5003a2362027c049009d013609d83f901de18c46ac8d55226a37ac88f8e8b1dee013489b851f1999013604f804d060655dc34587dd0d860fcc3cd87a109da1da4039806f01a616440c880eb29a508260d480270326189c104824388a204c41214209804e09b4104829c851b16143b14209804e189c0c981a908a2082408f8242848b1abc2fc86b0848748f43b1420984da009c0c98631035204ec14680ef0a56012412b8245009f0bfc17883b9064a1fcc3c78209009e10241214245a26a37ac77b8245226d0a3632792070a463332122c04d04ae0c0c3458d0307e508266d1879f1e2d06a6313802704da06a42288193117218c412b8209052210f445f873d048a0a3403e83b101e63c241bc96dd1dfd0ec613680271236189c0c986310352082445c80390522)) (q (ReplayFast.packedGroup 6 0x1a4c19686d30d9e120c91244379bc60af46e6440b9cda3acc6ce821d1d5d100e0138197000503ee01380032b8e5be407d82fb84e218ec17d40fbadf2571c349832d0da61b3c241851f097e14248e4811925fa1a8c13540f588a2045c14e40f381f603cc07a431d84e20beeac081be812700d4a468093018d0bae22c845b080503ee07d8e1c81eb3bdc07a913081f73a2c07d8eb084fb18ec13e428d80222c72052c2ad01270074052809284fb1a6438d4003804e21bc00140f3820203cc78842799a2a355c1648cc684ef2e3c13089c3028204ec1038201019228e45538b0b037a50143e492a70a6611340ab854f171109861308277226220f4704427781fe04046f542619d1620f46ce409780724aea028cac714aa208459240038006009c028863b0446098413b873d243a1bcc00786b3012d09de13080030cea01441478027005e102413e827709a9098e485930a84c3009ca95805080df00e403741bf84c609e4852400384c206fc02880030446009c97885f70e321c7449b91ca800706fc130828d000601440138449084e23ec0f0852a851b098402881bf004e4bc438c871d04fa00bc13b807084fb088c26b858484c3000c0df970109e6474428b4073853a5642001c003037e0a740df807300061d9c130827900a2009cac885f716c9098685290d1226e37ac131840a80e7000c0df826100e609e6131827c84c342941318073853a5be2001c1bf000603bc0398261051a10dc13c805129fe009a146c051037e000c17d826100e603bc013831d0e9a4ac42e28115023e12ec13c407385f6000c07781bf004e429489b828d1bd60bac74587a704ae35ec3ee879b00e6122c340865125e10bae17d8767037e014401382eb2b210bee00180ef037e5c04279867309da0becb80843704f309e401742fb837e0982001c43b0006145c02884a5037e1124213877b0aee1d9c12b80270e9a4ac42e285110bee0bec2f8807c8bef09dc01745f193b62c9460b8c1101e605ec9a28ac6887706fc28b8767094a0bae12b82ea800715dc28b8767094a095c0df82eb06420bec07e8de31bf60adc21d80028b8b4bc438c82230b0b1fdc8e545778a2e0144013852b09ae1fda295c63b044601d228bc1bf00a213cc19f802f04ee347a27ec2b71bc513b60df828d1a3d12960df87a704c25be2192c13108a109f613e8dd884f309dc19287f30f1e201415b883e84c3098413c44918f9a37ac74580ff22610bee75b8e6d1cee102c6ce42eb8922429213bc28d14520adc17541bf804e014431d822309da06fc09087f704ee0ca411c800700121294a8b842701da12fc17d427784ee06fa276c051004e18ec111832f037e12942768443144a24dca8b44ed80a20cb4147832f004e06fc25285c50bc618ec111844b084e03a44bf8bab097e0bec27e84ed276e1a5217dc50714be120c6f641bf80a2009c31d822303c224f468f8075a5e21acc99c405180a20bec0df8da100ea13e6ab5845089e7189468f42eba13a0bac88142fb80ea06fc6d08051063a043c14a42658ff600ba03ac265037e368401384f309a2135c27c862505f6029c213807489f3009c6d084d70fee4bc435986b5126a4ce2279c2650b8a178c0df8da1004e0c7405393ed0e9a4bc42bb86b30d6a497cb448bbf03da0392276d3390cc112468689137081637aa10bc21710623f92132c1bf1b420144013849109da099426a44ed892206fc6d0805104ca347a248d701037e3684028802709ae1acc20487f712f65caa132c62505f60a343cb87ef11f60a520dfc051037e0ca413241bf84ca06fc248802f27da13962218378837f009c1978491037e029c26884d72b3601d20dfc027065e124426b93ed00a2095c22181be892301440138491094a289426ac3b9126e10243598935012f3bb45e18096833310240cc44a5944a347a248c051127a347c01384090d661244549873c892324f45478d1e88cb30cc7738cc688575ad450141bfa0223ef47e881bf20151026379931e864327dc504878514050666a4691ca80a306641908da1081201445b24409864206645b2828d13860fce187802e87cf34546ab82b318650ee631b971c864306645138b648627420475982bd21fd097e83d90f9057a3ab20dfc691037e3b5a0ccc1991b4209ec19083130332368413d8451089209643f788fb0c4a2e144ed419984be06621d8c12506f321b4720425f92f204bc55c419984be0c4c1d8897928b21c9421b8ab908860bec1bc81990ed632a43b583b8879334cc68a825b1af10ee65058787114a215c2fd84e50a2e55e454543b184be1e9c5138d1e86f345c485d825b20f50cdea6d8a8486634ab4b91432182463e347d24313862606b4a2c87da862709946d0831d04f6043c189431d8c4a01c2189c31704b3096485240518c4a0444028428da14a434417b913684e309c4852909f226509ee48086c1214909de5128070848b4ab4a064199a18a421412d917a816304441224029863a277a013ce9904f609dc0cc80290a56009c14680b12a6e0c4c12b82850e7a114410383210e4a1bec09b816902be3e1c7c48f631c5a3e2c345861d05a2190c69043218ea602c2189c28d005214ac189872281630a3413d8277033203bc014852b004e18c41988257050a0a0c39e8451040e044409583c50df604dc0b4921702be02c47ab8f891b56) (q (ReplayFast.packedGroup 6 0x178c05282b109b2020414d88fb09ae03c452e81cc81e3110c4ed8c11201a402c7de8fa520121464019408181e20ac40528093004e00b403f80030ee6110c9a5959b0e9a09842f1864f179e1a048ef8761014e584c0f7808109024f24b6e94cc81e3009c0498261005a0ac426c80a500fe21bc00187732696514c20494dd09ae134419e819905364b548a180f12826142414b8443182240348058fbd1f4a40244948032833300b4acd8261004e0ac400184d711960662158c0a5012600bc013802d00fe21bc27240a5804e53fc049802d004e18ec14785ef005e01fc43784432b36098415880a52bb64872052c09913b6403405289530e6616bc52d42b18006024c013863b005a01fc66d85ef0e9a1d8437382230ee6566c1309453081225bc1c0852f01d204dc0d481a484c7216485f4261804e000c016809304c20ca4349807f27ae110c1318113024a25e45298b64852f254c5288a4884c7024c016807f0886009c0018261005e1a4c9eb837884c30ca4a95409b8d26193c97586d10a0a12ba049c09b005a178c01380030d261d34acd93d7005e024ca958da107ce073692f80ad037f330c0e54093805a009c001869327ae4d2cacd809b012606fc6d08451040e0444091862504f62d8c5ac8a3316b6291454f41bf8d6a5644351823925fa00e4ac7813a82630a5c14a864f2c59026e01685e3004e000c349874d27ae00bc04d81cd012600b4acd809b0006009c34993d729fe04c407480f58a06061204dc027005e000c34993d7013613e4a57409b805a1d343b080272946248c001869327ae4d2cacd81bf0126098414e80f500fa224404d426184461a4c3278681199e1b449ad846d257506fe049802d004e000c34984490ee2112421385e327ae00bc20481bf119605440e6c2951b420f9c15841bf99b6054427c8da082a3088c06b96a28263189407989da8137189409d8c1717e229545928065174a46c2049c02d004e000c049813102a2112426b809b0d26109c9a981bf04e24f5c4d741bf8c764f5c11c8625007206fc5b24151804e000c049809b053a0a5c04b80268263054400180270d26024c04d8451023e04c40df826116c9054600180270126026c397845081371a4c32786810da213fc8ef4093805a009c0018093228605440e6809b06ba14ba04dc4d70d2613fc8ef809b037e03dc4df8261a7ae18920e6c151005a024c00191430e2614442f18027089211443a183f9084e1dc408f81310ac206fc8e9862516c628cc5808323153d0546016809322861124228829d084e04c410840938006009c349864f0da213ec27b84ff005a178c2248fb109ae024c6d085372a75024e016802700061a4c327862f0bc6088c66791d30c4a24dc122407382a20cea016c0270006065c016809300e60a7406b82968363186c98586f3270608420ccc64f033104564bd864b048900ee9568382805b01cc049802700061a4c01681970da61b3c32b803b0232044c97e80fb8e862adc14d403b8006009c349802d0d9e195c307860d0da6140cb748fc1032e01cc0498eed28a61bec07884dd030a518c01d829a81e353fc14d8035149d00b60398093004e000c34981970da61b3c7e088f50c1e196432b80fb1dda514c6b087430dce1bec2b484bf27ae142428884d709a604542f781b10132110c17c8087067a102c544802d01e2253c7758f0d06fa29320d8c09301f60ca4039802700061a4c367860f11ea3f0477686fb14021b9c0d2c3271355045634986cf0da6196425f850909ae00bc7e084c309ca021c12f833d20820ddc03e40fb8006009c34986cf0cb21b4c912832e80e7024c01380032e0203ec08a819701ea01ca0c2d37509b901ce01380932e0203ec08a8003032e1b4c28286930d9e195c03996e91a3e1eb4130844908a207acb8084510f5a00bc1878301042101ce0d8810f00e60a6208ac027022a025c20180fb052e024a0a1c7571805045607d80930006009c14e86930c9e49fc36640fbae02024c01380030d260ca401786d30d9e347c3d6865901f6480cb7481150bde0cfc5588adb0b42110c24241158006024cb808027005e1b4c68f83290f5a1a4c367865901f65ba490184bf0cae183c30686ab022a015429684dd08ca00ec1bc81a51dde02543dc84a70b7e061410841158006024c0138197053503ee25f850909ae03ec2f78099088621bc17c40fb90de139417c40a59cda387443781428127009ca958093087603ec0018027032e09c405295691b4102962968027039a04540888909201a02945c184d9091e402a0e6c0271386135c0138b8f121202945c184d90a3204f68d28e0909264672052c6930b46224cbc0865904c5024e05281ad012610ec0e6806505f60c9409e8b8f040e080451c8aa7161616340ac864085f702940d68093087622420e6c0a501f6100c049843b0006073428f86d2839b06b4013813b09b2537409b80bb0e7a1b9c0e640a5880610ec17d8026812710ec01380932b2202944e189a901ed029601380930c76100c21d831c8127100c21d80fb004e000c13889c309160294049426384c61cec48592ac814b1a4c26b8da1044e2eb4052409381f610ec20189c30916000c013809301e512963128b6481271a4c3cc88930125122e01380f70907135c04f443b804e10ec901832d023a044ca95845986f200ba21dc0270006) (ReplayFast.packedGroup 6 0x561c34280610e2e168c0a241178cb60894ae3811725d5066627e8d9c800306640198003008200020c8cc8500922bf2025c2250caa1a142d1803a800308740cc80330006009c017800124ea5be468f887b12c2059c13f8275131a012c1c78ee505fa40f2000c003004e21ec0018033043a21ac112819903c2009c1dc8475005e000438b8465048a064439e939b0e860c4c37385a3049e04bc1d8424f94762d945c18b8f14722e244c684952d55091668b8cc91a8900060178199006603bc0018027049e561c6a48a2b0cba28ec3a18b650b460002020c04125e108760cc8033004e1acc9eb8003004e0b9c6d08b650c760c1210bc2432df1066600180270066066419581ef8cb61a4c367934b19ad06660018033004e1a4c32d86d11abe5a7a08bc5230b460bac19840758cb6491466b40338006009c12b803305120a1c19480752502045c0388185931a25840b3873309b20546134813b8276468a08bc03300ea04b4175832900060a24001865b004e1a4c0948225005a04e203ac033005e0ca4001828705120a0412b80ef044a009c08b81e100e221bc000852909620f1431c80752e01050e0a1874280032634261838f06261ccc134813b09a6133472f850b1bce1254643873d000213a41eb879082773c3c17e90fa82473bc415e8ee4822f00cc0178003050e0a2414080270d26196c36886cf10d2130c18987330a3e477c25f8e5f0a124b546f380f1886e3672075cf1305ca43fa028ced504aa0b9c008819e8067009c001803300a24bc432e822503c253e2050c01727dd0146001803310d2014401386930006196c01986d10e9a02846d091df0ec2045cb0440a1850653fcb4f4051804e1a4c001865b0da2014428f82ea80a3009c1dc86930006196c11282448067009c00188f501020894019928105ce01c468f83b90892114423a83f9020e081c02881368067009c00188f5010200cc04dc0930cdd00ce013800311ea02040198d1f012721bc173408580124aea019c027000623d404080850c1200ca042c00308a2080405288f5044a1124142802d049210d2040c2250d26196c5d68fc10c3500ce11281e10812472a016d2ad0e79000e0428081004e024cac880030f9e1f6c13880a104d5000e013808501265644040832b0136000c13884d7062e270c5c790a5209e44c489985190066136489740038136009c0168081010a024c19592df0e26564400186930c9e4bac2d186d101d6029c0f793c1199e0f2448440eba502564407586252e0e096204dc02701020214049832b2b22026c1388aac81d74a04252409b804e020404280930656000c26b80eb021e136404d40eb8006009c042864f0c5e024cac8869309ae0bac204861b044e242408b827a8127024c04280810655024e0428003004e1a4c43580a4810b0204042809301d60204042809301e2049419740f181020214197802700060214049929102521364078802d010a024c01386b50252000c04080fb05d60a3c3278bcf23be1a04204896f04523e947fe83471fe503ee096832e81270214040832f01f60214091811d0126020409cd00d1ffa1ccc09840fb805a1c4c04281230232048408e809301020a6c1e2887f01f615a497e88a12b1e19bc8058a4b11bd048e0428081065e0214013802f024617bc097886f06f1048e00189390102048c76a80932ef604c439989528263320c0248afa8247009c4378123027200b4389809301020f146b080fb042628f4337977b12a6098c247807d074e31d2091c02710de024c0428133026a009c26980f19dae40347e88fbd1b72402417a821c81270214040832f010a009c0499203051e047422c4093810a009c001864f179e00b43a68081065e193c3178693097e477c28f87610d020bac37d8245001a518a042c02d0102009c00180850126193c36592810cde189414e810f2e19024e042802729fe4a0404982990a5a03c2049c085005a178c3a68027005e000c349808129fe4a041f380ad24be024c368876101e2141408d81230d023b5419088e7214a4344179912d0ee607bc0f693c12c36169410b41238bc61c4c96f87391d99046e0888264822f048c13240f1810212da049c085011f135c0134085810a009c0018693014902160478085005a1d34040802700061a4c111863b012600c499c877701e222043378aef11ce3f92078c0f315dd024e04784bf0309023e01380030d260294042802d0e9a02042f1802700061a4c111863b0996023c01886d10a5e4ce4327877701e20d7476a83210c4a239c0748d5703da173a047c02d0006009c040869309fe4f5c3128ed5126e10244b740858006021401380930261021608d808101263b5401380030d260544368864f010a55a409d829d011e045c55484bb2c4504ee1709130810b04ec04292ba82a3046c04080931daa000c07a89390c49046e01380030d2602940168003004e1a4c28f86d10c9e02040498ed501e2189408d829c81e31d3434982ad24461d82049c02700061a4c04980a5a7ae3682049c093005a4b7c01380030d260294368864f01e22284a8881eb2b1d03c609d808511410296013863b044600b400186930d964bf422b8244812700b43a685e3004e000c0498da1099654ec13c802e8127009c00186930a3e00c4368860b02a102061308093065a024c013802d00fe21bcacd874d04c2))))) (q (q (q (ReplayFast.packedGroup 6 0xc000805d009a0144b09802d2e021d34038d28b00e100b60268003000201740289613005a165c9244071a8c21a82028c001009a04440139281005a0992026c001004e0184016c02d0002029c0018285005252c4000811108a204e2016c0710052000c000805d004e00b4b8083210e9a12445bb8080805b01c401380030002480c142802900ba112402680511a3e1eb424884d30f5a095c017802d061e44cc88f8093225d01c601480030002017403897010e9a01dc040d2f12c5e1a7203bc003004e0004349865b16ee03d436840718006000402e8451023e08049ba92fd09ba02cc0764051884a1a74978404d8d26196c367842528c100ce532813c805b06646f5402980060004028828300be00a402e828b01a61cf4112802700665164325804d2aea00d405388fb180a126c9fb802d0b464a3a026c00300a20134013405f889210f422880b11b4100a6013800300a20004901802880a3000403b92490af2000c124829f004e014403883b900ba089404092df032e19bc21592031b423794a7e84d70fee4e8c26c805f09760c7c04e8c7480bf0ee477785e100be045434b85068103000403b924900a2000c0138391010251643a684290d2614f45d584548103000403b92490af2000c013805100e210ac9018da10162135c9ea84bb2d2231d42008a6e80ef000c000805d050a034c013805100e253fc10c819d097627da038c05d0892114435c80b103d6368414280d304210146013800100a2480c08d8da080a3000c14280510e261d0c55b8003004e53fca2c86930cb64bf436840518006000402e828501a60144013866f00e201dc124807d010234ec2184081990a29bc20e83ab22e101de325828500ee1cf2038c02700060a1439e805129fe0004040865d049210cc0f581ed0282132c03840818006009c32580778de608948e5406380922baa028c0010006009c224845101620144030d2031b410146000802700060144a2c934b28c10146228811f050a0f1439e86fb242e1d5c96a844903d602c402e82250096014432e8743240a4bf407640518fee4ab434b88a10a0e563a025c69324f900b632586f3239500a608782831b4100060018029005a0a1c000832c805b000c01480570002009c016804b1abe339c32d804104da09f4120404b805a000c013804b00c25c043a692f12c5e19740284061809600a4001828305160184978877b0cba5bc2030c0290006012c141802d004e347c173869925020292025c02900060a0c145802d0002009c349865b104a1b3c9a5807706423b540269281009600bc47386e31dee434439980cb05462cda026c283010100b6001802900ae0004013802d1abe4a24673860d00c500b60018029004e0004019809b000600a402b828b01a60a0c000802d05e2126c2bc8254805b00a4001828b0e7a1b9c37d8027000200cc02681e107720a0c1128da101e61a64016930b28a5013600081428067015c14580d30e7a0a0c11286930cb620949568579001e0252014c00100520cb40138001006600a400180f9009a023c04c806119ae5be49a587da811f0cb407b404d86421eb49a58b90805300cc0008003044a009c12b8029011e0a2402681e1013e4bc432e94f8813f4a040c28d1e809b0134197408f804e00a401980010132023c24183208133009c940800105ce120c4ed408f804e00a4001804d8d26196c36886cf26964fbc26b887880530004026832f00060134140828904ae00cc013808f005206a404c8a150886134c03f8d1f10f6059c4c6813b01271ccc1344029811e00bc019800100061eb49a5807f00521392047c02f0006009c349865b0d9e01fc9eb84e4809b000401380f713b6024c01380030066000407b83210f5a4d2c9f7885f000e4aec6d0404b81d644ca019c03300020cbc02580330002027c577404b811e00cc000832f006600040018225004e03dc21594590d26196c368840910d2368431d88b312dd00ce0008033065a009c0018001009a00cc02595910476122c4e14033809a1c940008003004e095c1dc80330e7a4b5437984d90142226c17580f10a1a051453281172532322a0a2d19d1c1209a48d2411794ca27f2078c2250d26196c5e786c90d9d00ce01383b92502000400182250caa0a24224845109ae0bac07880330d2606c2078c427020e065c173404d804e03c400080030096045c19681a90099045e0138003000203c4050804b8c5e339c00b86b3009503c60008003004e045c0a28281005e02840d483c510f60c4c72f970501e1028601684d30c8d00b696a82250a5e1acc265850f0cb61b3c01692df084a02820a2c0270006000408b873d0df61b9c07b8143834a280208bc289050a02064378da080c708941dc802d26162a6a030c0f72b2208ea026c243138500ce0f08003004e18bc32a8001044a1acc0d84001804e000c019800100c204b409280632b220cac0f78041009a01d651d96f8809b009c001803300c2000419581ef025a049403181290e4a4a04ac884d9009a2d944b081511319018e32a862f19ce1a1493a806309b212ba038c1430e790186019800300c2010401380330002564400186930cb61b446af8251002e01c411d80810fb601d45ca40818d26196c112802c80e31a4c317811680c3000401392810066564400188f501020b9c0388b651a3e09bc32a862f19ce) (ReplayFast.packedGroup 6 0x842118b6a8163037405385e702ee1eb40588001030b0fac41a40b182b2062c21185d30bce0f840108a11005e1f0406087e9106a113c0588d1f061257f20bbc5e709ea00840b9c00102d70fd4017415187ea281a06ed59b01ba119c19b40dd94d20cdc2f383eb000204dc01084f5150e252403e40a781ba0544053874d2516059e0248a351895054601380dd814e1d34100842702a2535448a87792a161c7406e877d2ad21b443498557005d05469e180a6829f0fd400040a7814e179c0248c4b028f0fac1fb8000814f029c0a3807d029e291441a414f814e051c03e82011025051e0538a8700fa2954534880b0d6e1af45108a78814f08042f384232e964b4c27a84610da6051c68f8835029e261464d8b5d014e144c2368c8e829f1dfc20b84531931051e10084f5066d051605481be822b0b4408a41438e92051a047c049011d05068df8538827b0a1c546413b8e221bd209cc74f0a79049e002926a823f1b5c0b2411bad9a3f5a08bc1fb27f104565f4854082271c549c0410f884a061a07cd4a9034503d6a57819f079503ceac68cf901cd03c633f83c481cf02dc43780e681b712fc28f80db26b607240e38f83004503ae38a947081cf4f5c154958d016a138430080091f7611da071c02b2029026e3a481c30ba6051c40887c303a24e1404d40d38e96067c16f40cb82fe091ca0f81ae817f07d487740bd848e0202059c049153102c60fb95c50055029e1008398814b4b44230934c81433d9c8a0853f2295027e0be86528137026c093409d888210fc18c409b8386113204cc1bd257e4a7c2594095800e00e49f7829c81270ffc976408f863626aa040c0c1061e38ea03bc9130f7501c61e1855a80df08f4a13845e80bf4cf454c4005800a2c441fb4005800a4d5410683f680a34ba4183404d819a00b43d188c8800b00142cf932d008300841fb402d912a1dacb4d4027956a29ba002c005004e147401085f2804f00b4542802d1332001402f8027009a0012016c027000a0f8401694d700a201044dd805f026e57a44104041800a017c0138005026e056c0108169005e01042f94051800a014402fc02127f501462c98005005a535c01383e1026e17540ad804d269601fc01783f910420f0c37689b50ff226ca026c13707c20da4017402d804e00140168021005e17cc9fd816902b22824020c0c11c42135cac68542805b009c00283e10b260084017932d27f604dc994815907861bb42ea94c706660da4020802d13fd01064de89f306de27a42119606805b4db4420889926521c144dc89ef06de5e1403e81072c0d009e50e8afb000a4774010802f07864cb49fd8567026e05a40ae8aeb004e4bc4374893915821d746f7402795e226ac57e8adf00c22b1a002d1dd0bbe00143fe851d097e2cbc2f993cb148615842b2856723ee07ac0f292dd280605aa002c041009229bc0208049000a083c9fd802923ba056c02f80410092001410793fb005247740248aef00a231d2002c041009229bc57780410092320c0208027278600b40248c79009a01f42ec851508f601443838004805b009c9e180410092477461383b702f22fdc623840f02b2376ca4f802c804f4774020806f0092321463c85db0e0a145423d8051004e0016024896912ca01a42c983e11896070c0ac85f5032a4ed405e80bf0f5e1ed42d4884d106605cc0bb8499092e0014332929c80a301a4024815b00a25072037c04918e901065738a1d008247744d58131078e2bac2db8af0808328744d5806f026247749e58aeb0a220f1c02093c315e201f40bc864d07be19ba037ca1d135601bc038813080eb0ebc0bc83fb0d7501c6034804127862bc4579807d0bb211ec29884050f5e46c2037d1dd15d5018638286f080bf27e463b8c7b0b122cfa02cc4191c8501460138a6e809b0f0c53740278786320a001c003004d012e05b8ece808301243c08afc805b1c1c0bc91c2805301b4264400380060afc15e8ec0804f443c74182d7208d000e84982c51cc9000600180010052009c08c8192804f00a4020802d0002009c901802f065e044c08e8378808300b40008029000649c40259535008201d400180290002012c919865d0cbe54d4abe802724e201743a1873d0eae48141968121029e4fd4076404b805a000401380292406000c938805d044a0ca401780592696012c026805114da584c26b85e12d12062c21186b50fee15942b5844b1dde1562028c4c306260e3c3998cad0ed60142026d34b009649c438b92d500990166014802f000600b40008027240649c402e946104aa197c32e92f1009a347c02c968914d9016626183130e6632b403e841d00a3139412f404d865249c402e87430e7a15843ab920508e2039c9ad93f5085a247c225402d800600a401382812a5500a60018029000254d40208027005a014402c9701009a018202cd2330cba0174673953500de0104b8040519352017a026c10f0b5a089460280352aea01340c180592735013608785ad11825962016c00300520004a9a804100ba339c0168029048606b2016c02d00060004014953500ba009c919957d19ce010432e82170e7a165c3a18757240a038a016c00108a204440018001005254d402e8ce70082085c00080290486114408f82768053000c0008027005200b4141805f00ba5c043a692031b4201c447d402d8052)) (q (ReplayFast.packedGroup 6 0x166c0b08a5703fd058e2cd816283530c2c828903705e640a20d2c86d13960de20b1c1632c71032e0c1839d0735032606580c91599068e1d483c115a903860708ad708222a7200bc01702110676033897c8333347c08584eb082a20d20cbd11f0e6644ca0c2ccdd030a0fac63441958b361a8ca8995ef0e6100de54080371439064e1e083a91879062e19e96dd24ed061e33a8d8682d7024438441678e2a168caec41478b06104c20b8be0822f10fc000410b81362d2a082c83518d103aeacd8cdc81c310642098a908197032455d841715ad0326064840f083a2b8a064cabd08262b2a053c337150102965d588f481333e841a48fa280cf032409b8067269601fc1fc809900fa02940de93e12f1e1f22052c055014a2cd204cc06700fe0fe49a580c9026e032c053809900f9032e064805516a1019e0648067026e015404d80cb0dda03aa065c06700aa032404d85e71a3e04dc0af85d318de061471e409b81362d4a064c1370b0203849a592df07f2032c0648d630dce22c40bd807c8197038409b80cb0dce358c06440e180ce03bc09b80550bce038406485a701d61b9c6a393690e7a10d401783f5000200840db8d39089d03ae0de815f0b02174c39a85451082462c63884b517e1038609b805501961b9c06485a71a8e4da421a806701de04dc02a85d30bce00bc03283f5254e0004431802110fa06dc2278b4101220cb2065c58100aa1cd459a40c9826e057c03380ef00aa179c108816919d633a407780550bce00bc06083f51c4200040a2958d0a8602f6268940281371dfc5a8409982be0fac45e4067826e160402a80670e9a57fc04c809b00fe0fe459a80a7184205ec37688b0814f01fc1fc874d2bfe308c0af817b02d636ca04dc09900ce1d34aff81370b024b7c1fc809b00fa25740bd884314d1026e04c805516690266033874d2bfe04dc02a807d01360294a238411013102961b78b508137026c03381370b02162c6b1409b80ce1d34aff813702be01f404d817b08220fac6d9409b80aa291451640998f924a9c9a1893280cf04dc02a8067106a27bc0af8c71166a0264103835900fa00bca04817b07ea36ca04cc055166a04dc0b48a6912ba51b409b895d07f216042e985e70132000422583f5258902664ae83f9037a057c1f0802111162f540ef808186c23c72033c1370b02174c0e180810132057c1f587352b3a54f437387bb195a462ca23807d1a8e019c54340998102070c29885d30bae1d2420c877f013606140af959d013236cc3dd92a70192157444c884f10c61dbc25c94990d6e139c288850b1931026e2c0809b0e6a25243f1409b8102174c0af85b92b3a1eec404802f02862952040c1c30b0214c402a85d30bce175c47e88ff16a6057c1f587490efe00045a88021005e02041ac86e100fa04e49cc880d102221143e188512726495c0ea84b908ba1b9c05d93831e0603aa040c3eb00aa28b404d8b2480cf57ac60c405580aa00dc0248c4a80cb057c0a840558bce051c01bd59b00ce07f40bf85e7006e03bc02a8065087e075c017800101820fb441a87091556091c4e5406580aa041c033803701de07f40bf8065017a00ba032c055020e019c01b80ef03fa05fc0db81af0b362f4c0658081005d0156033817f00aa07f4bba80370ba607cc0fb81bb0192029418480a700ca03843d292a713da00ba070c1050216030428c8bbc814f019c0fe94ed014e05fc2f391d700fa20d468f8335081e1882052d6e500cd015603381fd00aa059c02a8107014a00dc053806703fa05fc2f380e11a92045c9cb96f8822f029c03e40e1836e06bc8f6859b0d0e181412688532de9015605280a700ce07f40bf85e503e653b40fb92970b8e045c02a80e107fa5bd41ad80392c9103860708686822f019c0fe817f29da029405385e7036e06bc8f6859b0d0e05b402183fd06b65be2052c037014e019c0fe92b30e120294083926d1f86059c1f9811682cf10fc1a841179f3e3f8c1a38fe0814b019c38480652566055c01b81fd02fe174c0f981f703760324225844f07c20c240e887c10f52082408240378bce00dc05287ac81c31c34a90849e814b00dc053806703fa05fc9688461022e029c03e8067006e07f40bf85e72df203846a4816703ae00bc08c81f703e2041c21f81c7047e029484d83b51301059e01b806701c2023434380a71a92179cb7c894b041503862f3803701c25be208bd77501160ca4a2d91e302122724021891d0bfe4872084c0070026047a070c06703fa06bcb3480a702fe06dc2cd803703c61a1c070816d00260372070c00701bb09341ad403780ce07f40bf85e70e1200dc4f783eb000200bc12380d703ae1d2c767832d0eba0a4c39e40378b4e05fc2f292b30e1200dcb6f811308c203740fe817f03ae1c2495986db1f86169c23c8117038e038430b40dd8c0e111c3629218814f019c0fe92d30b9a57fc211806703fa05fc053929703ee04242f388350f5a347c01795c50196030433140b183fa108ca7687bd0b3651dcaa68b6a814f07f42118b6b0652113a033c0b100ce059c06e406780ce179c05380b10461019e2f380b12e020374058816701ba179c05380b10ba601242158c4b03862d741f5969100ce15e40d640dd804e02c6acd80dd02b202c4053818703160544017418b8b1a1efc3d98b1300f9061e51a89ee82ef) (q (ReplayFast.packedGroup 6 0x3d547ae800b06c24aec79b4211a5364e0c0b4420f8ac60e1a106c20d21ee0d1c875420d86c20d5486e41df856e388a0edc1df03b50806376910d1c06322a00ec2010836007429f842084030ae41628970822b08041068349022a3d42106c3851ce5080623782b9058a0d2474341fd893a07ec1a481f683e707cc0fe915506ae463a0fec1f306c60d248b741fba2323a7c15b90e683ef11bc7ad41f39f2e3dcc1a58f7e8397249488c82c91d3d070679b8f47058a388a0d0c0051842012c634415782ae0d4c1af94eb057e43720abc373057e3d541a38f52827b5be466e8473014d03e639e83b92e764c72069c94d222502f61518d1e813b0014a928a80803f22d4477401da21639ea00dc0f92986417200ac13d12ce003600a801d004200bc002801f003608944aa800d089e02f44a08423119e072c04e40bd803a00bc0028955001a089c1118229066a23bcaa98bdd0eba0eac26c833911861cc4223400d801e001401786190c2a089c00f800d0036181c114843f0496250419a94c11261005600e8021005e088c00f801b0452012c00a893f11ae015403388f7039614d404e86e9087e254420c80de813b089c111801b01a633fc05e8318802b0074010802f044e088c1148015089e027419a88ef2aa61d7426c8339088e1cc4a0d409d87f200841f0802f044e088c00d88db00aa019c47c817b1b6602740698157034100564ac802f087e1ba4113801f001a006c1148015066a53040f98413038107ce21f8021044608a406f41ef875222aa00ec02f044e088c006801b045207cc00e83e900022c44a0d88af03fa083422181ee803b07cc1118229003a110c1bd81fd005e00040fb81fb291907de1138223045207dc82041fd8c32181c8fc93fb0e0107de113822303ed07ee00e844304520ca41a741f7868a0d3481d82c11cad00760178227044652bc00e817311b507ce4ac802f044e088c11483e903e64104000801d801a006c00e41f383e600bc1f4822307a22de20f9c02f07d2089c111822921be2e6c81e41ef818e52ba0f6d52b05fd03ae11281e9049901ee00a807b01d606ba0f5c08b2df607a610383291246022c07580d7139209542ff91b882130b4c82140eb801e004408440d7853a5a9414a40a5801e1d941dc859f2e4501460ba91dd15d6164441c85b115f61c0c2cf8050806307f4018804b15f6003c0bf88eb1f4e075c56f802f0b660a8c38492b30b4e01f419a926d2db6437421f83a901ae23bc5538da5048d00c62f3872501d5003e052898303d2003c2ca8b2f006107a605283cd087225f200ec3cf018d003e007801d11da01244b5806719b625f447880c703d502960f481ed014a00c429291ce833b057430f40a583d2115ca6e8cdb014a5cc40ce41ed88ae53740cec19d11d907ae018845708b617a20f4c96b009223b20f1c4d70bd906b60518066832b31340248ae082c3259c09ec04911d502c6058813d0e42182c0c181611bae065492883a104920cb20cacdd723de0cb20b0c5350b36060c05893cd0bc6177c1ec970081a32b9c1f18ade81630344058832d0279034609e87210c16060c124808707420344221925126ad0346058832f027902c6390860b0306166c0588249147e0e32058c183027a166c29a83110e42182c0ca8161035a4d2c0588b11040e012ca3b93570232049451f86d3251e078c65c8b87195e304464b80d11695078e5ab8b17195d06b62cd853507b24c44b8087212b421964978416387ea0fa41f78ad882c304f40b18160830b061481382fd1dbd061618182f71dc1058e010843f035905861ec868707b200140ca8183027a1c842cd8535030a196c32c857d02c64cdc3ae816103c604cc65941e38b7a058426f8125196506fe0618e12830b1c8497883d9000a5c020b1c7210c1628fa0b0c5e30d1d04f609e87210306166c29a8161251e092432a81950716058c3a085e3000a5be20b1c5e3000a1becb7c4161827a00142cd81830e42182c1d183a124a24cdc0da93570eba11040b085e50b7a332caad4161827a1c840c183a30c160e8492893570882166c2a780050a6a15f432c87d2827b1c843058609027a060c2cd85350766058c1d081850ca615f467d8487159e183c306859b0a6a52bc16784d90e6215343ab816126410616660802e82c71c849478249080e33045ab413d8306058a025c5e7005e4d2c0df818500420d6466e883500ce012c0f1405783d6034a025c0210b3651dc02b935702c2060c0b183b3027a1d7493785490096152c015809d068240541e88ff88097012c270413d8b3651dc02b822526ae05840c181630e624bfc22b8023027a07ac21f828703d107ae2a8886f0e9504f626c813d1255078e1d98021005e032c21f81d50eba21bc39884d90e950786124960a83bf077c16a82d31c91077e71a82d91f5d072611696d2837f4d2c017818507c200840e481bf2d6e019c09b8169143a05742a18f312b1a15c471082d71e39075621f82e3013907260e492bb030a1d74262813700ce54ac119921b2c2a4dd4437802f00420f849a581bf143a077c0ae843f0aaa3c8415b8f2283931a9c0c2802107c24d2c0df96b700ce04dc0b48a1d02ba18a4040c0811e4d06fe2f38cdd014e01542e981590332222404d41858bce00049a5802f0bce0614b5b806703770fa456f41b1ad9a039a0d6c18326ae) (ReplayFast.packedGroup 6 0x62419d8003013e0364725810703e20ce466885c70b9a1d7400781570da6006a00bd58d246a0054017824d2afa3524b5e8011009e04fc00b84d71199036e06d8052813b5be455380dd00aa2db45c9809d16e50076010801d087e07d4acd801d004210fc06d80a102421d740998147841a40e4824834b207504ce00e8021087e036c017959b0142048408f8005025a0a8c196800306fe347a096c75d002a001408286b30d6a03cc1084121803a008421f80db005e566c0508ece823f0ce43ae89190d8e055c1a481c08143008401780050d461f642b8952b046e59a423f85530e7a0d940f98137058a20bc0af815d0d12286a00ec02f023e1a8ca95922f046a59a43ec881f0aa6180c0058137249e007405081fb03ee228c1ab82b70835047e010811f005e21bc16f411f8042185a08dc9c100aa2682064c24d16d203240d48055028e2fba08cccc3007a507ca3c816501525da206dd4ed16d60cea007c00f01b500ee007803a821f003c1c040f3801e4c2a06ec00f1f4d035e007811e81ab003ca3840cf801e11f205cc00f085d02c600794948147003ca12409f801e035204cc00f2745023600792ac8107003c99c407b801e472a006c00f0c35000e0018329040e11440068b110006022c194892301ae00bc150807b0b36169409b8bd30106012c124839105520234b529375194e5854a518200811b0a7cb0486811159020e001832903d501ee001820701160ca4b7d94b903d10036001808b0652248c06b8207010651442d3835904422304462400380062c445c7800d00ce01ea006c00f1622000c103800d071201ec04689b1001e14d4b7c86fb02761bf4a6e820f26d21cf42449470811b4d2c03e80a3011a2c045b394d916b5023603f83f916ea00bc1fa833505460f5440892ab288e2c2a03dc003154d006e0c2903505d23ba2001c02f045a003c017801b00f6081c2d38a57035e4f5412b824d036e05f4a2880b1000625e404c8409236e00544378a0f208202341a282c12075026605c8099007a027c16c90752066099c6e840b985aa02e4700825b1bb902e6139825d2171026600780cf01ba099c83a8099058602e481d40dd801e40cc16c82c3011a02e481340cf801e374416c82c3011a371c05cc2272bad02c6511893a813f023416a8d9f04e63aa2046cd951c9e099c72b40838ac215bc0db407b80f6006c0018257005e2c4400083e90106043c082408382e63374017800107d2095c3d38b9103de308203dc00304ae081c017807b007e54ac40f878c80f7095c00182390c762b92011c00f141d006e00d81250006081c017802315da076a011c00f00f6006c2f78257011a008c34381330942000c0418125005e518c36c8015239608b4058800102e603cc0d1907280f7006c2f782070006049401780b70349008e007801b00060234041813300460ee42d3812500f61b14307838128c6033c2e185bd013e4d3203dc01b000604cc103844b023204948a1939b0b4e1d0c2bd807b0b9607c421a407b8e7a02342d3874328d60f5c26e4023955604cc0928ac28007003c103801b002a062c0018125026602340418119004601ec00c888d025901ee0078015037e4d32011c00f02fa074a001c0030316081c00d825708fe10fc002802f28a206bc03d80dd0aea05f40bf818100461ddc3af819902363c62011c00f002a17242e6923d2866048402280232d9a02e206ec207003610fc12b847f0316000c03d81af28a24d3c0db85630b3603740b392612865059e002802f0eee039c3af926f19ba1b1c1cf80670325037612b80030036081c9a78687087e11fc0d79451002605341cf80dc825b48f427194690ebd01ee00781af28a2005412b82032a5201ec1cb817d073e4d3c12689c48007062c2d380150036095c10381a10eb2000c30484c101da33e426f8f1b09e103b60078125018a06e2075c4e1025a136a001c00f003600540d086fb0df2081c2d38a5706b203ac017822d087e01fc7d3825708fe4ab49eb930b1176059c6b0820b1ef607e40d781b717a605f40768a0f0d8e3c6400183a928da06145f341f9824a07e2105d71707ae3ed20d0c00f0b4e1d7c39e873f0ea23c6c985863329f5062e00780150eba1acc35a8393003621bc017822d087e01fc103825708fe001468f818b06ea2dac0d08199054640fa0c5c01b087e01fc0028cdd005e08b4103825708fe062c033819318d2051c837418b801e006c21f807f0eba081c12b847f002a001499b838924da066406f4139a8665732079c3f504ae199c57d401b840e114412b8207005e00141ca822101e61d7400d83591bae043c343820b07223be41858d1e8037081c12b839501e61d7410b875b005e08b446e886f0d6a01ec00d860b04a6082c34185a7031604e200dc00f002a00bc00d833d141e497c0a58338842f095c2ba820f07164d3c34340f384ae0e5410b80b72d9a34bc0794217805e095c1ca8025078208b40028207042e0d64025810f1a3e550c635421784ae0e540178025075201f204cc2d505b2395a040c08101320d7c3364099a00e0dac7d14053842e014c04c42179e4a3c9c1a38f1c8103020479a41df83be34446bf83551ad5077e0ef8b0d1a51077e1a383611ae9034e1b280d30431006e497801b003e0d8c1b091b7042e077c79c40d386c60d5c069421987a620ba10bd1b70686)))) (q (q (ReplayFast.packedGroup 6 0x3bc2da804d004e1d940b480d102ba36aca1991ff285d01465738b3d00a201641048ae7267a009c2e0815b0baa073c3df8ae7026221149b6405980b24cf4537405995ce01440c8805923ba31d202cc59f00b22cbc63c405980d2056c2c385310a2a11ec02c807d0e2e1cfc373872b108e20cc974938680b3176c38581792612274a028c04d00a2014e9e580050df65dcca6e4051832204c499e93cb004e149c63a851d18f201a4029805900a220b202cc47b0b264f2c2889387092e1ccc22e8c2e80a71ebc028c837047a2fe2027c02d004a013c577819100a2086c59e405180921e0454c84630261013e0c88aef2eba234c02681310f024c44573932914dd0136579804918f900b6012802380460f3c58891dd009a2a1c4cc8a73005a1654597940114f228b40de806f14a900b60118b11005a01b42ea802f079e01344cc8a85150e1c140278a790ffa147435b85f3040a28b4534874906e2106403b404f9622013453483cf162201344cc802d150a47745398a8700c22952026c02d23ba008c017804d009e05d4060815907ea05441b387bf10763232027c02f00460134060802d23ba2c440ac83f502a21efc422804f0b2a50045a0807116a1013e01783f5000a01b40b4936d1e5208145a8404d805a008c1e7802f1416282402689b9040a4fec4f7806d03860fb4a9e404d94121c148ee89fd0b1e00bc0ba815907ea0f0c9948ddb17aa04dc3d785a90b2a4cec59789fe805b008c1e7802d141647e410289b9037a47744fe8f7713fe11ec58889990b22056401783f5009a23540e881370b525adc1d2807c809b26643dd918b00f2276a016d1cf0a2247e41028f771622008c0178005009a231c5438a2d14f200b43dd8065021e04da026c02323ba3ddc8fc8205239e144401780c102b20134034804f07ea04341878b24809f00bc0ba89d30f624a9c0a8404d805e323c5a08c87005a1eec0a84023879e2bf401189ab239e1444b988a99162228740028f7723ba2bc45758051019a013458d969880470f3c4d58afd000a2bec02782050be62b7c01181070895013e8ee8aeb1622287438289ab153205d441c8af1165e147425f85650bba2b7a012caa9005e2bdc1fa8025022e00bc57b83f5000200941fc8aa9005e2bdc1fa8c69009e32a49a5842700fa2d2c608833509560a8c540805307a9013e5548c69004a003401083f915ee00bc3a4805900fa013ca9283ad1502329c0018a0301824b845a585e5020e4acc0b581b105460c3c08c8e7080b3070c1fc8aa9005e108c5a58c11277e577c54080539022000c95594911405013e63487490ece070c1fc8aa9005e0fd403e821f124e1c2c19a934700062d2c0b88a03020e075cb414025955200bc57b83f500fe32a40008021001a0a84634874915ee070c554802f07ea0c241948c111406105c15195df0182203c40887e925560b6ca488b4b03ea02fc73c835f0232285a011c51d0a4e2bc40308aea803330cc00c82b50566345200ccd5705763422009c013059a0ad46cb40179d220b0486b40139b320b046ef400f90d600360068021005e005c0078003089e015c0ea958d018a1d6c3ae84d119fe020461685ba801f00840068017001e004a00bc02f2a5648d440f86dc80270084017844f00ae075466181452b1a1d6c3ae84d1002633fc0408c0714c100360078021000a10fc37480230032003402584eb01bd003600c8023002e0034374843f001e0084017800501be1d1c012804f045a3e847d1837706963ecc37d806701c22b32027c021087e1ba4011801916d2037a012c0df005e2da41168fa11c6a3e8c1bb83c1148e068a00cc0230042006436f802524da0202012c0190dbe18443058023002e0034374843f001e0084017800500960094065857f05563b4c943876d18d62be45a68a051956030402c402580321b7c011843f0042009200cc023001a0084017924f24a20064040875d05523b3a011c00d0dd248bc11a96770141005e00680170d4654ac09c401780060034374843f0042005c00d8ed300460096040926d02d2392c0a695090ad207fa011c02f0036001408f814702d204b423380bc803721bcb66875e802f000c00686e9004200bc002875d1da602dc15484e119f2002470d94690a9e04f2006c6e9087e003c010802f000a563400680170eba5b7402584eb01c5005e00b800d029a48d40108080801b005c29d832d2b1a000c91a86e9087e00840178005003605a40a48467001a051c00ec0bd020900360b480150eba151c2a486f70dfe03ac2de84c1001a4a3c1cd8556803748d40108052802f0cb406180c5246a005401080d700a6008419680c3002a031406b8003246a1ba40178005249e0cec6fc860b0e9e1d7c07c813c80271d6c3ae84d918060ce497c9528801f008400e8015001e10fc0098119246a036a009c0c5013d003e00e80212b1a48d4acd8015005e00140bb8017001e004ca76833b0046046400d875d2e32136409b81c9002a001404e401b831a554c26783530191004e083801d246a0084ac68177005e005c007959b0bca0014009853b038e330c001801b004a0cf4b6e874f24be1d7a012c00502aa05a42338ef90eba029cb7c83bf0049006e017830b006e2a9c03e8b75148a2e3a009d235002a00bc19d802302323344185830f0235003eacd8015004200bc0038013009e) (q (ReplayFast.packedGroup 6 0x128ca7880990e85018617683f6808b5b1c0124043808601fc43780438086473c002804509ae1f1c90f8764808b473c021802301f5010e021802323f2023c8e74043800a102400a859f00da18c40c3807a8047003c01140418b2a00142ef874d11a60774a32832f1b4100c6030843f07ed000e001800d07ed000e2d380310006351c9c1873d26d21c440da8291067a0ce2001c3f70062000c222976b0d51000e001802f0062169c004875d0eb2008403792db035e573c0338575011202b406340318062169c9bf8024806300c42d386fb0eba1d6404a807300621bec2d38759012a1d740358015011a130427083d7008a5cd4b6f95ba806301ac00a80410ada15cc04580a50e6e1bec046829f008600c2052c0410e2201ac00a80a481170104388806b002a022404580a58e7a19ec06a408b8ae615b400a86fb011a00c60b6814b00610106b9a85a70e7e0f5c035801529ba02343ae8759008254a4616803d0172052c04591d7004202940959418814b55c4018408b8116069c9ad84c110ce136a020c5a70e7e1d74b9a83d7000a0104045969280835cd42d3873f07ae5374020860527aa00bc00489c8813315cc2b6801501e602642634085810a212443040a18142029416682c11f9502963948fe481431c9c71d409d872e1cc492e40738b96052c7dc406f8366060c039406780de3342032c06700ca35b204acbd3002a507c09480ec812305a4040406f80de57ec432892505a20d24ae5406f85920b2c7548347039501ae2d38186805b01bc016806b134e00ec4fc933d012900b60358595005a27ec04e8bcb0121027604e93c313c502760c7806b06ea024400289a713d65dc409340958122280499489b700d6024409386e70e5621048c58db513c64f0c4eb89eb2bd626da03cc0a5014101c603c84c280df00b44fd4011800a004426b8e988023003c2f98129065d003ea6b802f0076001400785670e321c74008809b03c64774597868110de01c4111807a8023003c2b3863c801f535c017803b000a3a6496e92f110de47741e784a9001e110c2f9851d09ae12b4008809d00de391a008c011005e1eac037c73300dd00460178e111dae0b04768400f8076001474c91dd09520f3c978802f10de4d2c588874d29ae178c00880a7001e025445040a781ea00640e64011805e004414693ef053a003c00c80ad1b4100ee04d874d002a167c38987431346515c95886930075026e0028e9881230244016899d1152026c4cd80b1132e06b44c4409b805e00b44ce8993131e0a8cacd898b2696245c4c84091932a01244c4408f826a0cba038c07101d202440478e1107b61ccc25e409181d201e43998e1101220b04053407980f20b0404d40a381a60d9410c80a3056e44741a4912a8147034c0518eaa814f0b4c77040a590ba0adc16690fa8147034c41783491d41028642e82b51cf5021673f80851d65015657f80551955027e3ae801a813b384470a407980f23a8a037cffd1f9e0b0471f4059816e01bc02c408f82460242038c31300e20b04047409ba07639d416990ec8123386470b82bb1c39023e15d8e6080ff00143724017811e01fc16682c1002e1ccc867408f832e0f6c15b890f21fd01fe03f8e89056a39d203fc07f0e66021615a8e9080ff1ccc73f40799cea0aec72b4077816e5b3493d82a880e3042473f406f810a067a036c1ed1b4100c63008030808f14ec0a940098eba00249ba921f2946484c0fe80b709c1002602386a70012487ca51863f24260452023c6a7294202dc02340098eba528400482a9243e1272035c9f500aa269a034c3290019019e0338361068e35da033cd2b0696343a032cd8106aa344a030d2df004900ae017958d0055017e0248ade80b34dd427040519892012456e404b87ee00de0b180008063182426080a2804f00c4516802d150e009ca6b8036806300b4543803100fa2ad4537802f00fe29a452a83f907d20cd45174031805a2a1c9a58026805b1d9c012c025005a179c025807d00a22bf402c813700be000c01889ab153205ec20f8cdd29562bc40328001001a2b7c03081c502dd01960dd802e80c3024428d80f080bf0094016804b00fa014450e8059026e17442c08afd0bae05741d581790a621c2c474802f15be06ec19a84130e9206ac3fc87ff1006200437786eb0fea4d0c33887b70f26227c1b683d52726066c3b7822f054a1234324885480b30094016805111d6179c0278cdc80a30094016801500aa019c025807d0bce013c04d810516de53643a48cac809f14d437d85990dfa083c9b4813b02260352012c191004a2b9c625874907d6070c02985e70ba6015459e8b6f0b725c0403e8a6f1a8e0f64373979518f900960c880250f06013a012c1910f0601440124053804a013c028c0510322014c07781d90abe147463c91dd18ea2b9c0de806f17f1014e0b08781081a04c48e785110b3e012400291dd0a3a2bac57880cd2d361e8c0358aa7030e029404687512e4101468ee805903220144024805f00922bac3c08131239e1444029804d004e0124077815d0c9a140202cc19100a21e040988053009a012402f80270b0e473c28880ef000a01643b086e7077605748ee8aeb0b6a06743d787b10f66147441b867110362bc4017854508f6023c1f785ab0a4213ba02cd1dd01760584029800500b21d5c05240598092) (ReplayFast.packedGroup 5 0x31d201ac03500720102018c041055e00c2035c3e30009012e0178001009501a6940800880671d5c2e74003800600ca033c00301410196001808480c3000c03c40178006005a02bc0031141015600194e8809f000c07b4047800618c2020c003117100f60018da0806f000c663403180061f1a015c0031aad008e001914c8043000c898401f80063ac200ec0031b3900660018e08802b000c7454011800637aa007c6b327ae002600480248003000c01180008017000c3b14009800600240078001805e00040a781ba8013000c01780111b421f1c26b800b0012012c00180430942050437140098006005400887c71b42135c017855f0011002e00a80110032000c6d0802f0f8e1d3400585e3014d006600180110f8e1ad46d084d70e9a00bc00c8043024e4d549e5975b02c604443808565003d0066025802e802b000c017801100321f1c2f1874d1b42497c0b186b3002a1ad404184d7003a17cc002401d83ce4b72008c003002200dc017401180060074017804300220cbc988814100e10076001832f005e0074bad8036803b000c017832f003a256c153401d80061594017832f002a007403d816300560084008800080571d3408e801f80061c7c945877712ee00048fb8754803b15a400f801d005e0cac197874d0bc6182c043824903c210a49278047004204bc109829b23ba12a2010c0030349007e001802f06560cbc3a680151d32033c35987610e720234124829b024a04bc0d2401d800600bc195832f2eaa00da00dc0031d320092006c0031d3221bc020400b800602ac05495930032497a004c21500060b1a002c00100070094002800307ee00bc004801b269600340059615241e028a005c74d000a000c005802e801b1d340028003005e0024a7f875e801700243af400587ee1ba41fb8445000600bc184822b003600141f08069006200743d681051a3e337406082db0fce462c40494910286042c1778054800700bc001801b07ee008431583f70042020400f803d00161d6c26c809d0f12052c006400b8006006c3af800b1159007e00183f70042015a006c00300361d7c00f806503be497a005c74f24a1000e1fb844500ce00540028069001a1ba40358003009e01840b4802b2dba37e42bc800b198651a4b49402b80ce006cafd8157005607043638349123101ae00d8005020a28dc68f40678612006c00283e10d4e0fdc034875d0dd2018466e8105003a1eb406081c3028e0b7419987e70fd620243e183f107b9018622280150006013c048401b805e027c03080b7127257141fb801b27ae0aa4ac696cd016a1114a3e84df1806234403380691db1019e304860108d6))) (q (ReplayFast.packedGroup 4 0x1a400340038036001c26b8007003656442f38003002219dc33a800189520002008c003003617b42ce859f0d01001e00b8027009e00749018027009e004400c801d002a132c00285df0a4e147401e80670bd6007c31d8033015e079407287e500b6001c02e8239053a1cdcb0f401f800a049c012401d804e011c0088019000a177c03b4019805603f401b40118022007418d80c10059005600c801f004203fc00a401f820603f400f401980220064080801c800712c40018038805321bc01e402780be005e012804b00a600a401d80172622009c036804d024e00bc373805500c601241e3830d15be06ec0494063805a11a40314029816600a2029d6f3001900060008052809b0004026405f80022bba02ac0010cdd0146000832e805b0004573402980022cf2011c0010abd005e0008130801b012c000803900764f0c093933d0dce008c0068029002e30ac5388ae902f21cac0ad884b0f2a274c10d802c802f086c000803b013612a43a685e3005e039c197800929fe005a006c0010019008e02f93c300a20ef402a83e300460cd403e405f80be018e0008c4a80a3012401c806300a22be49e1933d15aa287c564806b043626b2035c001032a0c5403a83e5005d0146000803b00d60142031c5e7009500e6031803880db234c02540398002) (q (ReplayFast.packedGroup 2 0x2c0228751294200c2001c001012e003a000c003000256340044003800a000401480408003005c000862d00b200060258043000a001c02585e70006004c02391dd00720034269806109260004032400d8096477400b8025001a008a003c03f00ad000e0018005802e0142001c0070036136400280030036) (ReplayFast.packedGroup 0 0x5e00040028003006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36329 : (runProg 6 (evenMask 217) (s36329,get4 s36329 0) p36329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 17] [40] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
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
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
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
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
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
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h26 h56 h64 h78 h86 h87 h90 h92 h93 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36329 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,(R (R Z7355 u16 16) u92 92),(R u1 Z3 1)⟩,⟨Z811,(R (R Z4890 u56 56) u120 120),Z811,Z811⟩,⟨Z1576,(R Z5558 u87 87),Z1576,Z1576⟩,⟨(R u113 Z2507 113),(R Z6844 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z176,Z3818,Z7456,Z176⟩,⟨Z1016,(R (R Z5047 u56 56) u120 120),Z1016,Z1016⟩,⟨(R u107 Z1819 107),(R (R Z5779 u56 56) u120 120),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2675 u120 120),Z6967,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z369,Z4252,Z7601,Z369⟩,⟨Z1166,(R Z5194 u87 87),Z1166,Z1166⟩,⟨Z2035,(R Z6278 u16 16),Z2035,Z2035⟩,⟨(R Z2996 u90 90),Z7120,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4710 u56 56) u120 120),(R Z7744 u92 92),(R u107 Z547 107)⟩,⟨Z1369,Z5381,Z1369,Z1369⟩,⟨(R u43 Z2243 43),(R Z6564 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u64 Z3271 64),(R Z7254 u92 92),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R Z7388 u16 16),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4920 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1592,(R (R (R Z5659 u56 56) u93 93) u120 120),Z1592,Z1592⟩,⟨(R u49 Z2525 49),(R Z6901 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3884,Z7498,(R u1 Z200 1)⟩,⟨Z1042,(R Z5078 u78 78),Z1042,Z1042⟩,⟨Z1873,(R (R Z5857 u56 56) u120 120),Z1873,Z1873⟩,⟨(R u113 Z2725 113),Z6990,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z389,(R (R Z4378 u87 87) u93 93),(R Z7644 u92 92),Z389⟩,⟨(R Z1224 u56 56),(R (R Z5224 u87 87) u93 93),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2080,Z6334,Z2080,Z2080⟩,⟨(R u107 Z3045 107),(R Z7175 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z592,(R Z4752 u78 78),Z7778,Z592⟩,⟨(R Z1410 u92 92),(R (R (R (R Z5427 u56 56) u86 86) u87 87) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2275 107),(R Z6732 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3388,(R Z7296 u16 16),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3707,Z7417,(R u65 Z68 65)⟩,⟨Z957,(R (R Z4955 u86 86) u93 93),Z957,Z957⟩,⟨Z1654,(R (R Z5702 u56 56) u120 120),Z1654,Z1654⟩,⟨(R u113 Z2558 113),(R Z6923 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z261,Z4100,Z7534,Z261⟩,⟨Z1103,(R (R Z5108 u78 78) u87 87),Z1103,Z1103⟩,⟨(R u109 (R u102 Z1924 102) 109),Z6056,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R Z2809 u56 56),Z7031,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z405,Z4494,Z7669,Z405⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R Z5281 u56 56) u120 120),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2176,(R Z6410 u92 92),Z2176,Z2176⟩,⟨(R Z3102 u92 92),Z7194,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u45 Z627 45),Z4794,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u26 Z1428 26),(R Z5480 u86 86),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u109 Z2321 109),(R Z6775 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3455,(R Z7313 u16 16),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,Z7435,(R u65 Z128 65)⟩,⟨Z994,Z4999,Z994,Z994⟩,⟨Z1746,(R Z5738 u93 93),Z1746,Z1746⟩,⟨Z2626,Z6941,Z2626,Z2626⟩⟩,⟨⟨Z344,(R Z4156 u78 78),Z7580,Z344⟩,⟨Z1149,(R (R Z5145 u78 78) u93 93),Z1149,Z1149⟩,⟨(R (R u102 Z1994 102) u110 110),Z6140,(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,⟨(R u113 Z2934 113),Z7069,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z489,(R Z4544 u93 93),Z7703,Z489⟩,⟨(R u26 Z1322 26),(R Z5334 u87 87),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2226 107),Z6476,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u126 (R Z3207 u110 110) 126) u128 128),(R Z7228 u92 92),(R (R u126 (R Z3207 u110 110) 126) u128 128),(R (R u126 (R Z3207 u110 110) 126) u128 128)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4838 u93 93),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1519,(R Z5527 u87 87),Z1519,Z1519⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6807,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3517,(R Z7332 u16 16),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R Z7363 u16 16),(R u65 Z20 65)⟩,⟨Z821,(R (R Z4898 u56 56) u120 120),Z821,Z821⟩,⟨Z1580,(R Z5572 u87 87),Z1580,Z1580⟩,⟨(R u113 Z2511 113),Z6850,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z181,Z3843,Z7464,Z181⟩,⟨Z1022,Z5055,Z1022,Z1022⟩,⟨Z1833,(R (R Z5803 u56 56) u120 120),Z1833,Z1833⟩,⟨(R Z2680 u120 120),(R Z6972 u92 92),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4298 u56 56) u120 120),Z7610,(R Z377 u16 16)⟩,⟨Z1201,Z5203,Z1201,Z1201⟩,⟨Z2044,Z6302,Z2044,Z2044⟩,⟨(R u43 Z3015 43),(R Z7128 u92 92),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4733 u78 78),(R Z7756 u92 92),(R u107 Z556 107)⟩,⟨Z1381,(R (R Z5404 u56 56) u120 120),Z1381,Z1381⟩,⟨(R u43 Z2247 43),Z6616,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3317,Z7261,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,Z7399,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4926 u93 93),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1617,(R (R Z5668 u56 56) u120 120),Z1617,Z1617⟩,⟨(R u49 Z2529 49),Z6906,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3974,Z7507,(R u65 Z225 65)⟩,⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R Z5085 u78 78),(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨Z1880,(R (R Z5865 u56 56) u120 120),Z1880,Z1880⟩,⟨(R (R (R Z2755 u38 38) u56 56) u62 62),(R Z6997 u92 92),(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R (R Z2755 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z393,(R Z4394 u87 87),(R Z7649 u92 92),Z393⟩,⟨Z1244,(R Z5247 u93 93),Z1244,Z1244⟩,⟨(R u102 Z2088 102),Z6342,(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R u64 Z3059 64),(R Z7179 u16 16),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z604,(R Z4763 u78 78),Z7784,Z604⟩,⟨(R u26 Z1415 26),(R Z5449 u86 86),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u45 Z2298 45),Z6751,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3395,(R Z7300 u16 16),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z87,Z3713,Z7421,Z87⟩,⟨Z971,(R Z4963 u86 86),Z971,Z971⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z5712 u93 93),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u49 Z2587 49),(R Z6928 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z300,(R (R Z4108 u56 56) u120 120),Z7552,Z300⟩,⟨Z1107,(R (R Z5112 u78 78) u87 87),Z1107,Z1107⟩,⟨(R u102 Z1970 102),Z6068,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2827,Z7040,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4499 u56 56) u120 120),Z7682,(R u65 Z434 65)⟩,⟨(R u26 Z1310 26),Z5302,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2201,Z6440,Z2201,Z2201⟩,⟨(R u45 Z3121 45),Z7199,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4801 u86 86),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1438,(R Z5494 u86 86),Z1438,Z1438⟩,⟨(R u109 Z2325 109),Z6781,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3462,(R Z7318 u16 16),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z159,Z3762,Z7441,Z159⟩,⟨Z998,(R (R (R Z5008 u56 56) u93 93) u120 120),Z998,Z998⟩,⟨(R Z1756 u38 38),(R (R (R Z5743 u56 56) u93 93) u120 120),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R Z2650 u56 56),Z6947,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R Z350 u87 87),(R (R (R Z4173 u56 56) u78 78) u120 120),Z7585,(R Z350 u87 87)⟩,⟨Z1154,(R Z5154 u78 78),Z1154,Z1154⟩,⟨Z2006,(R Z6170 u16 16),Z2006,Z2006⟩,⟨Z2949,Z7079,Z2949,Z2949⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z4575 u56 56) u120 120),Z7710,(R (R Z508 u78 78) u90 90)⟩,⟨(R u26 Z1326 26),(R Z5339 u87 87),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2230 107),Z6488,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u64 Z3216 64),Z7236,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z756,Z4848,Z756,Z756⟩,⟨(R u26 Z1524 26),(R (R Z5533 u87 87) u93 93),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R Z2457 u16 16),(R Z6819 u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3531,(R Z7337 u16 16),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R Z7367 u16 16),(R u65 Z24 65)⟩,⟨(R Z825 u78 78),(R Z4905 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1584,(R (R (R Z5577 u56 56) u87 87) u120 120),Z1584,Z1584⟩,⟨(R u113 Z2515 113),Z6860,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z187,Z3866,Z7481,Z187⟩,⟨Z1031,(R Z5061 u78 78),Z1031,Z1031⟩,⟨Z1850,Z5815,Z1850,Z1850⟩,⟨(R u49 Z2694 49),Z6977,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z381,(R (R Z4326 u86 86) u93 93),Z7628,Z381⟩,⟨Z1206,(R (R Z5208 u86 86) u87 87),Z1206,Z1206⟩,⟨Z2049,(R Z6310 u92 92),Z2049,Z2049⟩,⟨(R u107 Z3028 107),Z7139,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z573,Z4739,(R Z7766 u92 92),Z573⟩,⟨Z1397,Z5409,Z1397,Z1397⟩,⟨(R u43 Z2251 43),Z6704,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3325,Z7270,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3654,Z7406,(R u1 Z44 1)⟩,⟨Z906,Z4936,Z906,Z906⟩,⟨(R (R Z1622 u87 87) u93 93),Z5690,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2550 113),Z6913,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3992 u86 86),Z7516,(R u65 Z232 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R (R Z5091 u78 78) u86 86) u93 93),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1886,Z5972,Z1886,Z1886⟩,⟨(R (R (R Z2760 u38 38) u56 56) u62 62),Z7003,(R (R (R Z2760 u38 38) u56 56) u62 62),(R (R (R Z2760 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z397,(R Z4402 u87 87),Z7654,Z397⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z5262 u93 93),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6364 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3067,(R Z7184 u16 16),Z3067,Z3067⟩⟩,⟨⟨Z613,(R Z4770 u87 87),Z7792,Z613⟩,⟨Z1420,(R (R Z5455 u86 86) u93 93),Z1420,Z1420⟩,⟨(R u45 Z2306 45),(R Z6765 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3433,(R Z7304 u16 16),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3721,Z7426,(R u1 Z104 1)⟩,⟨(R Z985 u87 87),(R Z4973 u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z5720 u93 93),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2603 113),Z6933,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z320,(R Z4128 u78 78),Z7569,Z320⟩,⟨Z1111,(R Z5133 u78 78),Z1111,Z1111⟩,⟨(R u102 Z1979 102),Z6094,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7055 u16 16),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4510,(R Z7691 u92 92),(R u65 Z446 65)⟩,⟨(R u26 Z1314 26),(R (R Z5307 u56 56) u120 120),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2205,(R Z6454 u92 92),Z2205,Z2205⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7215,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4810 u86 86),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1477,(R Z5500 u86 86),Z1477,Z1477⟩,⟨(R u45 Z2330 45),Z6789,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3467,(R Z7323 u16 16),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z163,Z3773,(R Z7447 u92 92),Z163⟩,⟨Z1002,Z5018,Z1002,Z1002⟩,⟨Z1772,(R (R (R Z5749 u56 56) u93 93) u120 120),Z1772,Z1772⟩,⟨(R Z2654 u56 56),Z6959,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z354,(R Z4188 u78 78),(R Z7592 u92 92),Z354⟩,⟨Z1158,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1158,Z1158⟩,⟨Z2018,Z6176,Z2018,Z2018⟩,⟨(R Z2967 u62 62),Z7098,(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨Z512,Z4620,(R Z7733 u92 92),Z512⟩,⟨(R u26 Z1332 26),Z5362,(R u26 Z1332 26),(R u26 Z1332 26)⟩,⟨(R u107 Z2235 107),Z6518,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3252,Z7242,Z3252,Z3252⟩⟩,⟨⟨Z772,(R Z4856 u93 93),Z772,Z772⟩,⟨(R u26 Z1531 26),(R (R (R (R Z5538 u56 56) u87 87) u93 93) u120 120),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R (R Z2484 u110 110) u128 128),Z6825,(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩,⟨Z3546,(R (R Z7343 u16 16) u92 92),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3615,(R Z7377 u16 16),(R u65 Z28 65)⟩,⟨(R Z829 u78 78),(R (R Z4910 u78 78) u93 93),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1588,(R (R (R Z5583 u56 56) u87 87) u120 120),Z1588,Z1588⟩,⟨(R u113 Z2519 113),Z6888,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z191,Z3880,Z7490,Z191⟩,⟨Z1038,(R (R (R Z5069 u56 56) u78 78) u120 120),Z1038,Z1038⟩,⟨Z1862,(R (R Z5847 u56 56) u120 120),Z1862,Z1862⟩,⟨(R u113 Z2714 113),(R Z6982 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z385,(R Z4360 u86 86),Z7639,Z385⟩,⟨Z1213,(R (R (R Z5218 u56 56) u86 86) u120 120),Z1213,Z1213⟩,⟨Z2067,Z6318,Z2067,Z2067⟩,⟨(R u107 Z3037 107),Z7149,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4747 u56 56) u120 120),Z7773,(R Z588 u16 16)⟩,⟨Z1404,Z5416,Z1404,Z1404⟩,⟨(R u107 Z2271 107),Z6719,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3351,Z7290,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3682,Z7412,(R u65 Z64 65)⟩,⟨(R Z932 u86 86),(R (R Z4948 u56 56) u120 120),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u64 Z1638 64),Z5697,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2554 113),(R Z6919 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z244,Z4056,(R Z7527 u92 92),Z244⟩,⟨Z1099,(R (R Z5101 u78 78) u86 86),Z1099,Z1099⟩,⟨Z1890,Z6012,Z1890,Z1890⟩,⟨Z2803,Z7011,Z2803,Z2803⟩⟩,⟨⟨Z401,(R Z4410 u87 87),Z7658,Z401⟩,⟨Z1266,(R Z5267 u93 93),Z1266,Z1266⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6384,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3092,Z7190,Z3092,Z3092⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4780 u56 56) u120 120),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u26 Z1424 26),(R (R Z5463 u86 86) u93 93),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u45 Z2311 45),(R Z6770 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3439,(R Z7309 u16 16),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3737,Z7430,(R u65 Z118 65)⟩,⟨Z990,(R Z4978 u87 87),Z990,Z990⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5732 u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2613 113),Z6937,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z331,(R Z4144 u78 78),Z7574,Z331⟩,⟨Z1115,(R (R Z5138 u78 78) u93 93),Z1115,Z1115⟩,⟨(R u102 Z1988 102),Z6120,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2893,(R Z7061 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R u26 Z471 26),(R (R (R Z4538 u56 56) u93 93) u120 120),(R Z7695 u92 92),(R u26 Z471 26)⟩,⟨(R u26 Z1318 26),(R Z5328 u87 87),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u43 Z2214 43),Z6459,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 Z3191 126),Z7219,(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨Z724,(R Z4821 u87 87),Z724,Z724⟩,⟨Z1489,(R (R Z5521 u87 87) u93 93),Z1489,Z1489⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6797,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3501,(R Z7327 u16 16),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z167,Z3799,(R Z7451 u92 92),Z167⟩,⟨Z1006,(R (R Z5038 u56 56) u120 120),Z1006,Z1006⟩,⟨Z1784,(R (R Z5770 u56 56) u120 120),Z1784,Z1784⟩,⟨Z2668,Z6963,Z2668,Z2668⟩⟩,⟨⟨Z360,(R Z4210 u93 93),Z7597,Z360⟩,⟨Z1162,(R Z5184 u78 78),Z1162,Z1162⟩,⟨Z2026,(R Z6236 u16 16),Z2026,Z2026⟩,⟨(R u126 Z2983 126),Z7114,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u43 Z522 43),Z4692,(R Z7737 u92 92),(R u43 Z522 43)⟩,⟨Z1362,(R Z5372 u93 93),Z1362,Z1362⟩,⟨(R u107 Z2239 107),(R Z6534 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3261 u128 128),(R Z7249 u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z776,Z4865,Z776,Z776⟩,⟨Z1572,(R (R (R Z5547 u56 56) u87 87) u120 120),Z1572,Z1572⟩,⟨(R u49 Z2491 49),Z6833,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3569,(R Z7349 u16 16),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3578,(R (R Z7357 u16 16) u92 92),(R u1 Z8 1)⟩,⟨Z812,(R (R Z4894 u56 56) u120 120),Z812,Z812⟩,⟨Z1577,(R Z5566 u87 87),Z1577,Z1577⟩,⟨(R u113 Z2508 113),(R Z6846 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z178,Z3823,Z7457,Z178⟩,⟨Z1018,Z5050,Z1018,Z1018⟩,⟨(R u107 Z1827 107),(R (R Z5783 u56 56) u120 120),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2676 u120 120),Z6968,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z372,(R Z4258 u87 87),Z7602,Z372⟩,⟨Z1167,Z5196,Z1167,Z1167⟩,⟨Z2038,Z6296,Z2038,Z2038⟩,⟨Z2999,Z7123,Z2999,Z2999⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4712 u56 56) u120 120),(R Z7746 u92 92),(R u107 Z548 107)⟩,⟨Z1371,(R (R Z5386 u56 56) u120 120),Z1371,Z1371⟩,⟨(R u43 Z2244 43),Z6586,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u64 Z3274 64),(R Z7255 u92 92),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R Z7390 u16 16),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4921,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1604,(R Z5660 u93 93),Z1604,Z1604⟩,⟨(R u49 Z2526 49),Z6902,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z205 1),Z3885,(R Z7502 u92 92),(R u1 Z205 1)⟩,⟨Z1044,(R Z5082 u78 78),Z1044,Z1044⟩,⟨Z1875,(R (R Z5859 u56 56) u120 120),Z1875,Z1875⟩,⟨(R u113 Z2726 113),(R Z6992 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z390,(R (R Z4380 u87 87) u93 93),(R Z7646 u92 92),Z390⟩,⟨(R Z1225 u56 56),(R Z5230 u87 87),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2082,Z6336,Z2082,Z2082⟩,⟨Z3047,(R Z7176 u16 16),Z3047,Z3047⟩⟩,⟨⟨Z593,(R Z4756 u78 78),Z7779,Z593⟩,⟨(R Z1411 u92 92),(R (R Z5428 u86 86) u87 87),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2276 107),Z6739,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3392,(R (R Z7297 u16 16) u92 92),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,Z7418,(R u65 Z69 65)⟩,⟨Z959,(R Z4960 u86 86),Z959,Z959⟩,⟨Z1659,(R (R Z5704 u56 56) u120 120),Z1659,Z1659⟩,⟨(R u49 Z2576 49),(R Z6924 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u102 Z277 102),Z4102,Z7535,(R u102 Z277 102)⟩,⟨Z1104,(R (R Z5109 u78 78) u87 87),Z1104,Z1104⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z6062 u92 92),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R Z2810 u56 56),Z7032,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z406,Z4496,Z7673,Z406⟩,⟨(R Z1306 u93 93),(R (R Z5294 u56 56) u120 120),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2177,(R Z6412 u92 92),Z2177,Z2177⟩,⟨(R (R Z3103 u92 92) u128 128),Z7195,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4795 u56 56) u120 120),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u26 Z1429 26),(R Z5489 u86 86),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u109 Z2322 109),(R Z6777 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3456,(R Z7315 u16 16),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,Z7436,(R u65 Z130 65)⟩,⟨Z995,Z5001,Z995,Z995⟩,⟨(R Z1752 u38 38),(R (R (R Z5739 u56 56) u93 93) u120 120),(R Z1752 u38 38),(R Z1752 u38 38)⟩,⟨Z2628,Z6942,Z2628,Z2628⟩⟩,⟨⟨(R Z347 u87 87),(R Z4166 u78 78),Z7581,(R Z347 u87 87)⟩,⟨Z1150,(R (R Z5147 u78 78) u93 93),Z1150,Z1150⟩,⟨(R (R u102 Z1995 102) u110 110),Z6148,(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,⟨(R u113 Z2937 113),Z7070,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z500,(R Z4549 u93 93),Z7705,Z500⟩,⟨(R u26 Z1323 26),(R Z5335 u87 87),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2227 107),Z6480,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R u126 (R Z3208 u110 110) 126) u128 128),Z7229,(R (R u126 (R Z3208 u110 110) 126) u128 128),(R (R u126 (R Z3208 u110 110) 126) u128 128)⟩⟩,⟨⟨Z750,Z4839,Z750,Z750⟩,⟨(R u26 Z1520 26),(R (R (R Z5528 u56 56) u87 87) u120 120),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6809,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3519,(R (R Z7333 u16 16) u92 92),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R Z7364 u16 16),(R u65 Z21 65)⟩,⟨Z822,(R (R Z4900 u56 56) u120 120),Z822,Z822⟩,⟨Z1581,(R (R (R Z5573 u56 56) u87 87) u120 120),Z1581,Z1581⟩,⟨(R u113 Z2512 113),Z6851,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z184,Z3852,Z7466,Z184⟩,⟨Z1025,(R Z5057 u78 78),Z1025,Z1025⟩,⟨Z1837,(R (R Z5807 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u49 Z2682 49),Z6973,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4300 u56 56) u120 120),Z7614,(R Z378 u16 16)⟩,⟨Z1202,(R (R Z5204 u56 56) u120 120),Z1202,Z1202⟩,⟨Z2046,Z6304,Z2046,Z2046⟩,⟨(R u43 Z3018 43),(R Z7132 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z557 107),Z4734,(R Z7760 u92 92),(R u107 Z557 107)⟩,⟨Z1382,Z5405,Z1382,Z1382⟩,⟨(R u43 Z2248 43),Z6620,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3320,Z7262,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,(R Z7401 u92 92),(R u1 Z38 1)⟩,⟨Z883,Z4931,Z883,Z883⟩,⟨(R (R Z1619 u87 87) u93 93),Z5669,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u49 Z2530 49),(R Z6907 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3976,Z7508,(R u65 Z226 65)⟩,⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(R Z5087 u78 78),(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨Z1882,Z5867,Z1882,Z1882⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z6999 u92 92),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z394,(R Z4396 u87 87),(R Z7650 u92 92),Z394⟩,⟨(R (R (R Z1249 u86 86) u87 87) u120 120),Z5253,(R (R (R Z1249 u86 86) u87 87) u120 120),(R (R (R Z1249 u86 86) u87 87) u120 120)⟩,⟨(R u102 Z2090 102),Z6344,(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z3061,(R Z7180 u16 16),Z3061,Z3061⟩⟩,⟨⟨Z606,(R (R (R Z4764 u56 56) u78 78) u120 120),Z7787,Z606⟩,⟨(R u26 Z1416 26),(R (R (R Z5450 u56 56) u86 86) u120 120),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u45 Z2299 45),Z6755,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3399,(R Z7301 u16 16),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3715,Z7423,(R u1 Z89 1)⟩,⟨Z982,(R Z4965 u86 86),Z982,Z982⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R (R Z5713 u56 56) u93 93) u120 120),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2588 49),(R Z6929 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z308,Z4120,Z7554,Z308⟩,⟨Z1108,(R (R Z5114 u78 78) u87 87),Z1108,Z1108⟩,⟨(R u102 Z1972 102),Z6070,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2830,Z7044,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4500 u56 56) u120 120),Z7683,(R u65 Z437 65)⟩,⟨(R u26 Z1311 26),(R (R Z5303 u56 56) u120 120),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2202 u110 110),Z6444,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R Z3127 u62 62),Z7200,(R Z3127 u62 62),(R Z3127 u62 62)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4802 u86 86) u93 93),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1467,(R (R (R Z5495 u56 56) u86 86) u120 120),Z1467,Z1467⟩,⟨(R u109 Z2326 109),(R Z6783 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3463,(R Z7320 u16 16),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z160,Z3763,Z7442,Z160⟩,⟨Z999,(R Z5009 u93 93),Z999,Z999⟩,⟨(R u102 Z1768 102),(R Z5744 u93 93),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R Z2651 u56 56),(R Z6949 u92 92),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z351 u87 87),(R (R (R Z4174 u56 56) u78 78) u120 120),Z7586,(R Z351 u87 87)⟩,⟨Z1155,(R (R (R Z5161 u56 56) u78 78) u120 120),Z1155,Z1155⟩,⟨Z2012,(R Z6172 u16 16),Z2012,Z2012⟩,⟨(R u26 Z2956 26),Z7086,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4576 u56 56) u120 120),Z7725,(R Z509 u90 90)⟩,⟨(R u26 Z1327 26),(R Z5352 u93 93),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2232 107),(R Z6494 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 Z3220 64),(R Z7238 u92 92),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z758,(R Z4849 u93 93),Z758,Z758⟩,⟨(R u26 Z1525 26),(R (R Z5535 u87 87) u93 93),(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨Z2479,Z6820,Z2479,Z2479⟩,⟨Z3533,(R Z7338 u16 16),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,(R Z7368 u16 16),(R u65 Z25 65)⟩,⟨(R Z826 u78 78),(R (R Z4906 u78 78) u86 86),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1585,(R Z5578 u87 87),Z1585,Z1585⟩,⟨(R u113 Z2516 113),Z6872,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z188,Z3867,Z7483,Z188⟩,⟨Z1034,(R (R Z5062 u78 78) u93 93),Z1034,Z1034⟩,⟨Z1853,(R (R Z5839 u56 56) u120 120),Z1853,Z1853⟩,⟨(R u113 Z2708 113),Z6978,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z382,(R (R (R Z4354 u56 56) u86 86) u120 120),(R Z7633 u92 92),Z382⟩,⟨Z1207,(R Z5210 u86 86),Z1207,Z1207⟩,⟨Z2054,(R Z6312 u92 92),Z2054,Z2054⟩,⟨(R u107 Z3031 107),Z7140,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z579,(R Z4740 u93 93),Z7770,Z579⟩,⟨Z1400,Z5411,Z1400,Z1400⟩,⟨(R u43 Z2252 43),(R Z6715 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3327,Z7278,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3656,Z7407,(R u1 Z45 1)⟩,⟨Z925,(R Z4938 u87 87),Z925,Z925⟩,⟨(R Z1623 u87 87),Z5693,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2551 113),Z6915,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4036 u56 56) u120 120),(R Z7522 u92 92),(R u65 Z233 65)⟩,⟨Z1096,(R (R Z5097 u78 78) u86 86),Z1096,Z1096⟩,⟨Z1887,Z5976,Z1887,Z1887⟩,⟨(R u126 (R u102 Z2768 102) 126),Z7004,(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨Z398,(R Z4404 u87 87),Z7655,Z398⟩,⟨Z1254,(R Z5263 u93 93),Z1254,Z1254⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6366,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u64 Z3070 64),(R Z7185 u16 16),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z614 u92 92),Z4772,Z7813,(R Z614 u92 92)⟩,⟨Z1421,(R (R Z5459 u86 86) u93 93),Z1421,Z1421⟩,⟨(R u45 Z2308 45),(R Z6766 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3434,(R Z7305 u16 16),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z113,Z3722,Z7427,Z113⟩,⟨Z986,(R Z4974 u87 87),Z986,Z986⟩,⟨Z1678,(R (R (R Z5721 u56 56) u93 93) u120 120),Z1678,Z1678⟩,⟨(R u113 Z2604 113),Z6934,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z321,(R (R Z4130 u78 78) u86 86),Z7570,Z321⟩,⟨Z1112,(R (R (R Z5134 u56 56) u78 78) u120 120),Z1112,Z1112⟩,⟨(R u102 Z1981 102),Z6102,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z7056 u16 16),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z449 65),Z4512,(R Z7692 u92 92),(R u65 Z449 65)⟩,⟨(R u26 Z1315 26),(R (R Z5309 u56 56) u120 120),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R Z2206 u110 110),(R Z6456 u92 92),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u109 Z3143 109),Z7216,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4812 u86 86),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1481,(R Z5502 u86 86),Z1481,Z1481⟩,⟨(R u45 Z2333 45),Z6791,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3496,(R Z7324 u16 16),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z164,Z3793,(R Z7448 u92 92),Z164⟩,⟨Z1003,(R (R Z5025 u56 56) u120 120),Z1003,Z1003⟩,⟨(R u102 Z1774 102),(R Z5751 u93 93),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨Z2662,Z6960,Z2662,Z2662⟩⟩,⟨⟨Z356,(R Z4194 u86 86),(R Z7593 u92 92),Z356⟩,⟨Z1159,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1159,Z1159⟩,⟨Z2020,Z6182,Z2020,Z2020⟩,⟨(R u126 Z2973 126),Z7104,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4660 u56 56) u120 120),(R Z7734 u92 92),(R u43 Z516 43)⟩,⟨(R u26 Z1333 26),(R Z5368 u93 93),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u107 Z2236 107),Z6520,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3255,Z7244,Z3255,Z3255⟩⟩,⟨⟨Z773,(R Z4858 u93 93),Z773,Z773⟩,⟨Z1533,(R (R Z5539 u87 87) u93 93),Z1533,Z1533⟩,⟨(R (R Z2485 u110 110) u128 128),Z6826,(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,⟨Z3547,(R Z7344 u16 16),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3616,(R Z7378 u16 16),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4916 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1589,(R Z5585 u87 87),Z1589,Z1589⟩,⟨(R u113 Z2521 113),Z6889,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z192,Z3881,(R Z7491 u92 92),Z192⟩,⟨(R Z1039 u92 92),(R Z5070 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1863,(R (R Z5849 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u113 Z2718 113),Z6983,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z386,(R Z4366 u86 86),Z7640,Z386⟩,⟨Z1215,(R Z5219 u86 86),Z1215,Z1215⟩,⟨(R u102 Z2076 102),Z6320,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u107 Z3041 107),Z7165,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z589,Z4748,Z7774,Z589⟩,⟨(R Z1407 u92 92),(R (R (R Z5420 u86 86) u87 87) u93 93),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2272 107),(R Z6721 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3357,(R Z7293 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3683,(R Z7413 u92 92),(R u65 Z65 65)⟩,⟨(R (R Z934 u86 86) u90 90),Z4951,(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨(R u64 Z1643 64),(R (R Z5698 u56 56) u120 120),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2555 113),(R Z6920 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z247,(R Z4064 u86 86),Z7531,Z247⟩,⟨Z1100,(R (R Z5103 u78 78) u87 87),Z1100,Z1100⟩,⟨(R u45 Z1904 45),Z6036,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2806,Z7012,Z2806,Z2806⟩⟩,⟨⟨Z402,(R Z4412 u87 87),Z7662,Z402⟩,⟨(R (R Z1301 u90 90) u93 93),Z5271,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6404,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3099 u128 128),Z7191,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z618,Z4781,Z618,Z618⟩,⟨(R u26 Z1425 26),(R (R (R Z5469 u56 56) u86 86) u120 120),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u45 Z2312 45),(R Z6772 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3451,(R (R Z7310 u16 16) u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3739,Z7431,(R u65 Z125 65)⟩,⟨Z991,(R Z4991 u93 93),Z991,Z991⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5733 u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2614 113),Z6938,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z333,(R (R Z4146 u78 78) u93 93),Z7576,Z333⟩,⟨Z1116,(R (R Z5142 u78 78) u93 93),Z1116,Z1116⟩,⟨(R (R u102 Z1990 102) u110 110),Z6124,(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨(R u49 Z2898 49),(R Z7063 u16 16),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z472,(R (R (R Z4539 u56 56) u93 93) u120 120),Z7697,Z472⟩,⟨(R u26 Z1319 26),(R (R Z5329 u87 87) u93 93),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u43 Z2223 43),Z6460,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 Z3193 126),Z7223,(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4822 u56 56) u87 87) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1490,(R Z5523 u87 87),Z1490,Z1490⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6801,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3503,(R Z7328 u16 16),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z172,Z3800,Z7453,Z172⟩,⟨Z1007,Z5042,Z1007,Z1007⟩,⟨(R u43 Z1789 43),Z5771,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2669,Z6964,Z2669,Z2669⟩⟩,⟨⟨Z363,Z4220,Z7598,Z363⟩,⟨Z1163,(R (R (R Z5187 u56 56) u78 78) u120 120),Z1163,Z1163⟩,⟨Z2028,(R Z6242 u16 16),Z2028,Z2028⟩,⟨(R u126 Z2984 126),Z7115,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4694 u56 56) u120 120),(R Z7738 u92 92),(R u43 Z531 43)⟩,⟨Z1364,Z5377,Z1364,Z1364⟩,⟨(R u107 Z2240 107),(R Z6552 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3262 u128 128),(R Z7251 u92 92),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z808,Z4867,Z808,Z808⟩,⟨Z1573,(R Z5553 u87 87),Z1573,Z1573⟩,⟨(R u49 Z2495 49),(R Z6839 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3570,(R Z7351 u16 16),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3582,(R (R Z7358 u16 16) u92 92),(R u1 Z18 1)⟩,⟨Z813,Z4895,Z813,Z813⟩,⟨Z1578,(R (R (R Z5568 u56 56) u87 87) u120 120),Z1578,Z1578⟩,⟨(R u113 Z2509 113),Z6848,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z179,Z3825,Z7458,Z179⟩,⟨Z1019,(R (R Z5051 u56 56) u120 120),Z1019,Z1019⟩,⟨(R u107 Z1828 107),(R (R Z5785 u56 56) u120 120),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2677 u120 120),Z6969,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z374 u16 16),Z4266,Z7608,(R Z374 u16 16)⟩,⟨Z1168,(R Z5197 u93 93),Z1168,Z1168⟩,⟨Z2041,Z6298,Z2041,Z2041⟩,⟨(R u43 Z3005 43),Z7125,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4718 u56 56) u120 120),(R Z7752 u92 92),(R u107 Z551 107)⟩,⟨Z1372,Z5389,Z1372,Z1372⟩,⟨(R u43 Z2245 43),Z6588,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u64 Z3283 64),Z7257,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨Z35,Z3635,(R Z7393 u16 16),Z35⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4922 u86 86),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1605,(R Z5662 u93 93),Z1605,Z1605⟩,⟨(R u49 Z2527 49),Z6904,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3887,Z7503,(R u1 Z206 1)⟩,⟨Z1051,(R Z5083 u78 78),Z1051,Z1051⟩,⟨Z1877,Z5861,Z1877,Z1877⟩,⟨Z2731,(R Z6993 u92 92),Z2731,Z2731⟩⟩,⟨⟨Z391,(R Z4386 u87 87),(R Z7647 u92 92),Z391⟩,⟨(R Z1226 u56 56),(R (R (R Z5231 u56 56) u87 87) u120 120),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2084,Z6338,Z2084,Z2084⟩,⟨Z3052,(R Z7177 u16 16),Z3052,Z3052⟩⟩,⟨⟨Z596,(R (R Z4757 u78 78) u93 93),Z7782,Z596⟩,⟨Z1412,(R Z5445 u86 86),Z1412,Z1412⟩,⟨(R u107 Z2277 107),(R Z6748 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3393,(R Z7298 u16 16),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3710,Z7419,(R u65 Z70 65)⟩,⟨Z960,(R Z4961 u86 86),Z960,Z960⟩,⟨Z1665,Z5706,Z1665,Z1665⟩,⟨(R u49 Z2579 49),(R Z6925 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u102 Z286 102),Z4104,Z7536,(R u102 Z286 102)⟩,⟨Z1105,(R (R Z5110 u78 78) u87 87),Z1105,Z1105⟩,⟨(R u109 Z1931 109),(R Z6064 u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2811 u56 56),Z7034,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4497 u56 56) u120 120),Z7675,(R u1 Z414 1)⟩,⟨(R u26 Z1308 26),(R (R Z5299 u56 56) u120 120),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2178,Z6416,Z2178,Z2178⟩,⟨(R (R Z3104 u92 92) u128 128),Z7196,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u45 Z634 45),Z4798,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1430,(R (R (R Z5490 u56 56) u86 86) u120 120),Z1430,Z1430⟩,⟨(R u109 Z2323 109),Z6779,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3458,(R Z7316 u16 16),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z141,Z3760,Z7438,Z141⟩,⟨Z996,(R Z5006 u93 93),Z996,Z996⟩,⟨(R Z1754 u38 38),(R Z5740 u93 93),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2642,Z6943,Z2642,Z2642⟩⟩,⟨⟨Z348,(R Z4168 u78 78),Z7583,Z348⟩,⟨Z1151,(R Z5151 u78 78),Z1151,Z1151⟩,⟨Z1996,Z6152,Z1996,Z1996⟩,⟨Z2942,Z7073,Z2942,Z2942⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z4573 u56 56) u120 120),Z7707,(R (R Z506 u78 78) u90 90)⟩,⟨(R u26 Z1324 26),(R (R (R Z5336 u56 56) u87 87) u120 120),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2228 107),Z6484,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),Z7230,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨Z752,(R (R Z4845 u56 56) u120 120),Z752,Z752⟩,⟨Z1521,(R Z5529 u87 87),Z1521,Z1521⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6810,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3525,(R Z7334 u16 16),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R Z7365 u16 16),(R u65 Z22 65)⟩,⟨Z823,Z4902,Z823,Z823⟩,⟨Z1582,(R Z5574 u87 87),Z1582,Z1582⟩,⟨(R u113 Z2513 113),Z6852,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z185,Z3854,Z7477,Z185⟩,⟨Z1027,(R (R Z5058 u78 78) u86 86),Z1027,Z1027⟩,⟨Z1841,(R (R Z5811 u56 56) u120 120),Z1841,Z1841⟩,⟨(R u49 Z2688 49),Z6974,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z379 u16 16),Z4310,Z7625,(R Z379 u16 16)⟩,⟨Z1203,Z5205,Z1203,Z1203⟩,⟨Z2047,Z6306,Z2047,Z2047⟩,⟨(R u43 Z3019 43),Z7137,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u107 Z558 107),Z4735,(R Z7763 u92 92),(R u107 Z558 107)⟩,⟨Z1383,Z5407,Z1383,Z1383⟩,⟨(R u43 Z2249 43),Z6624,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3321,Z7263,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3652,Z7402,(R u1 Z39 1)⟩,⟨(R u26 Z894 26),(R (R Z4933 u56 56) u120 120),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z5676 u56 56) u120 120),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u49 Z2532 49),Z6908,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3980 u78 78),(R Z7512 u92 92),(R u65 Z227 65)⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R (R Z5088 u78 78) u86 86) u87 87),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1884,(R (R Z5870 u56 56) u120 120),Z1884,Z1884⟩,⟨(R (R Z2757 u38 38) u56 56),Z7001,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨Z395,(R Z4398 u87 87),Z7652,Z395⟩,⟨(R (R (R Z1250 u86 86) u87 87) u120 120),(R (R Z5254 u56 56) u120 120),(R (R (R Z1250 u86 86) u87 87) u120 120),(R (R (R Z1250 u86 86) u87 87) u120 120)⟩,⟨Z2093,Z6352,Z2093,Z2093⟩,⟨(R u64 Z3063 64),(R Z7181 u16 16),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z609,(R Z4765 u78 78),Z7788,Z609⟩,⟨(R u26 Z1417 26),(R Z5451 u86 86),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u45 Z2300 45),Z6758,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3405,(R Z7302 u16 16),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,(R Z7424 u92 92),(R u1 Z91 1)⟩,⟨(R Z983 u87 87),(R Z4967 u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1675 u128 128),(R Z5714 u93 93),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2591 49),(R Z6930 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z309,(R Z4122 u78 78),Z7567,Z309⟩,⟨Z1109,(R (R Z5127 u78 78) u93 93),Z1109,Z1109⟩,⟨(R u102 Z1975 102),Z6072,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2834 u120 120),(R Z7053 u16 16),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4502,(R Z7688 u92 92),(R u65 Z440 65)⟩,⟨(R u26 Z1312 26),Z5304,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R Z2203 u110 110),Z6450,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7205 u92 92),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4806 u86 86),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1471,(R Z5498 u86 86),Z1471,Z1471⟩,⟨(R u109 Z2327 109),Z6784,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3464,(R Z7321 u16 16),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z161,Z3764,(R Z7444 u92 92),Z161⟩,⟨Z1000,(R Z5011 u93 93),Z1000,Z1000⟩,⟨(R u102 Z1770 102),(R Z5746 u93 93),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨Z2652,Z6950,Z2652,Z2652⟩⟩,⟨⟨(R Z352 u87 87),(R (R (R Z4176 u56 56) u78 78) u120 120),(R Z7588 u92 92),(R Z352 u87 87)⟩,⟨Z1156,(R Z5162 u78 78),Z1156,Z1156⟩,⟨Z2015,Z6173,Z2015,Z2015⟩,⟨(R u26 Z2962 26),Z7092,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4598,Z7727,(R (R Z510 u78 78) u90 90)⟩,⟨(R u26 Z1328 26),Z5358,(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨(R u107 Z2233 107),(R Z6496 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3222,Z7239,Z3222,Z3222⟩⟩,⟨⟨Z764,(R Z4854 u93 93),Z764,Z764⟩,⟨Z1527,(R (R Z5536 u87 87) u93 93),Z1527,Z1527⟩,⟨(R (R Z2482 u110 110) u128 128),Z6821,(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,⟨Z3540,(R Z7339 u16 16),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R Z7373 u16 16),(R u65 Z26 65)⟩,⟨(R Z827 u78 78),(R (R Z4907 u78 78) u87 87),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1586,(R Z5580 u87 87),Z1586,Z1586⟩,⟨(R u113 Z2517 113),(R Z6885 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z189,Z3868,Z7484,Z189⟩,⟨(R Z1036 u92 92),(R Z5067 u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1856,Z5842,Z1856,Z1856⟩,⟨(R u113 Z2712 113),Z6979,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z383,(R (R (R Z4356 u56 56) u86 86) u120 120),Z7634,Z383⟩,⟨Z1209,(R (R Z5211 u86 86) u93 93),Z1209,Z1209⟩,⟨Z2056,Z6314,Z2056,Z2056⟩,⟨(R u107 Z3033 107),Z7141,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z586 u16 16),Z4741,Z7771,(R Z586 u16 16)⟩,⟨Z1401,(R (R Z5412 u56 56) u120 120),Z1401,Z1401⟩,⟨(R u107 Z2269 107),Z6716,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3339,Z7285,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3660,Z7408,(R u65 Z62 65)⟩,⟨(R (R Z930 u86 86) u90 90),Z4946,(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z5694 u56 56) u120 120),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2552 113),(R Z6917 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4048,(R Z7525 u92 92),(R u65 Z237 65)⟩,⟨Z1097,(R (R (R (R Z5098 u56 56) u78 78) u86 86) u120 120),Z1097,Z1097⟩,⟨Z1888,Z5984,Z1888,Z1888⟩,⟨(R u126 (R u102 Z2777 102) 126),Z7005,(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨Z399,(R (R (R Z4406 u56 56) u87 87) u120 120),Z7656,Z399⟩,⟨(R u26 Z1255 26),(R (R (R Z5264 u56 56) u93 93) u120 120),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6368,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u64 Z3071 64),(R Z7186 u16 16),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4773 u93 93),Z7844,(R Z615 u92 92)⟩,⟨Z1422,(R (R (R (R Z5460 u56 56) u86 86) u93 93) u120 120),Z1422,Z1422⟩,⟨(R u45 Z2309 45),(R Z6767 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3436,(R Z7307 u16 16),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3724,Z7428,(R u65 Z115 65)⟩,⟨(R Z988 u87 87),(R (R (R Z4975 u56 56) u87 87) u120 120),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5722 u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2605 113),Z6935,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z328,(R (R Z4132 u78 78) u86 86),Z7571,Z328⟩,⟨Z1113,(R Z5135 u78 78),Z1113,Z1113⟩,⟨(R u102 Z1982 102),(R Z6108 u16 16),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R (R Z2838 u87 87) u120 120),(R (R Z7058 u16 16) u92 92),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z455,(R Z4534 u93 93),(R Z7693 u92 92),Z455⟩,⟨(R u26 Z1316 26),Z5311,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2212 43),Z6457,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3145 109),(R Z7217 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z696,(R (R Z4815 u87 87) u93 93),Z696,Z696⟩,⟨Z1487,(R (R (R Z5503 u56 56) u86 86) u120 120),Z1487,Z1487⟩,⟨(R u45 Z2336 45),Z6794,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3498,(R Z7325 u16 16),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z165,Z3794,(R Z7449 u92 92),Z165⟩,⟨Z1004,Z5028,Z1004,Z1004⟩,⟨(R u102 Z1775 102),(R (R Z5757 u56 56) u120 120),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨Z2663,(R Z6961 u92 92),Z2663,Z2663⟩⟩,⟨⟨Z357,(R Z4196 u86 86),(R Z7594 u92 92),Z357⟩,⟨Z1160,(R Z5180 u78 78),Z1160,Z1160⟩,⟨Z2021,Z6188,Z2021,Z2021⟩,⟨Z2975,(R Z7108 u92 92),Z2975,Z2975⟩⟩,⟨⟨(R u43 Z519 43),Z4676,(R Z7735 u92 92),(R u43 Z519 43)⟩,⟨Z1360,(R (R (R Z5369 u56 56) u93 93) u120 120),Z1360,Z1360⟩,⟨(R u107 Z2237 107),Z6526,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3258 u128 128),Z7245,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z774,Z4863,Z774,Z774⟩,⟨(R u26 Z1536 26),(R (R Z5541 u87 87) u93 93),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R Z2486 u128 128),Z6830,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3564,(R Z7345 u16 16),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3618,(R Z7379 u16 16),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4917 u56 56) u78 78) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1590,(R Z5657 u93 93),Z1590,Z1590⟩,⟨(R u49 Z2523 49),Z6892,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z193,Z3882,Z7492,Z193⟩,⟨(R Z1040 u92 92),(R Z5072 u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1866,(R (R Z5853 u56 56) u120 120),Z1866,Z1866⟩,⟨(R u113 Z2719 113),Z6984,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z387,(R Z4368 u86 86),Z7641,Z387⟩,⟨Z1218,(R Z5221 u86 86),Z1218,Z1218⟩,⟨(R u102 Z2077 102),Z6328,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R u107 Z3042 107),(R Z7173 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z590 u16 16),Z4750,Z7776,(R Z590 u16 16)⟩,⟨(R Z1408 u92 92),(R (R Z5424 u86 86) u87 87),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2273 107),Z6722,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3359,(R Z7294 u16 16),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3684,Z7414,(R u65 Z66 65)⟩,⟨Z936,(R (R Z4952 u86 86) u87 87),Z936,Z936⟩,⟨(R Z1646 u16 16),Z5699,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2556 113),(R Z6921 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z249,Z4076,Z7532,Z249⟩,⟨Z1101,(R (R (R Z5104 u78 78) u87 87) u93 93),Z1101,Z1101⟩,⟨(R u45 Z1905 45),Z6042,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2807,Z7014,Z2807,Z2807⟩⟩,⟨⟨Z403,(R Z4418 u87 87),Z7663,Z403⟩,⟨(R (R Z1302 u90 90) u93 93),(R (R Z5273 u56 56) u120 120),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2155,Z6406,Z2155,Z2155⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7192 u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u45 Z622 45),Z4783,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u26 Z1426 26),(R (R (R Z5477 u56 56) u86 86) u120 120),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u109 Z2319 109),(R Z6773 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3452,(R Z7311 u16 16),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3741,Z7432,(R u65 Z126 65)⟩,⟨Z992,Z4996,Z992,Z992⟩,⟨Z1731,(R (R (R Z5734 u56 56) u93 93) u120 120),Z1731,Z1731⟩,⟨(R u113 Z2616 113),Z6939,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z335,(R (R Z4148 u78 78) u93 93),(R Z7578 u92 92),Z335⟩,⟨Z1119,(R (R Z5143 u78 78) u93 93),Z1119,Z1119⟩,⟨(R (R u102 Z1991 102) u110 110),(R Z6132 u92 92),(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨(R u49 Z2902 49),(R Z7065 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u26 Z475 26),(R (R (R Z4540 u56 56) u93 93) u120 120),Z7701,(R u26 Z475 26)⟩,⟨(R u26 Z1320 26),(R Z5331 u87 87),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u43 Z2224 43),Z6462,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 Z3202 126),Z7225,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4823 u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1491,(R Z5525 u87 87),Z1491,Z1491⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6802,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3505,(R Z7329 u16 16),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z174,Z3811,Z7454,Z174⟩,⟨Z1008,(R (R Z5043 u56 56) u120 120),Z1008,Z1008⟩,⟨(R u107 Z1815 107),(R (R Z5775 u56 56) u120 120),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2670,Z6965,Z2670,Z2670⟩⟩,⟨⟨Z365,(R (R Z4238 u56 56) u120 120),Z7599,Z365⟩,⟨Z1164,(R (R (R Z5189 u56 56) u78 78) u120 120),Z1164,Z1164⟩,⟨Z2029,(R Z6244 u16 16),Z2029,Z2029⟩,⟨Z2986,(R Z7118 u92 92),Z2986,Z2986⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4696 u56 56) u120 120),(R Z7739 u92 92),(R u107 Z542 107)⟩,⟨Z1365,(R (R Z5378 u56 56) u120 120),Z1365,Z1365⟩,⟨(R u107 Z2241 107),(R Z6556 u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3263,(R Z7252 u92 92),Z3263,Z3263⟩⟩,⟨⟨Z809,(R (R Z4872 u56 56) u120 120),Z809,Z809⟩,⟨Z1574,(R Z5554 u87 87),Z1574,Z1574⟩,⟨(R u49 Z2505 49),(R Z6842 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3572,(R (R Z7353 u16 16) u92 92),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3585,(R (R Z7360 u16 16) u92 92),(R u65 Z19 65)⟩,⟨Z820,Z4897,Z820,Z820⟩,⟨Z1579,(R Z5571 u87 87),Z1579,Z1579⟩,⟨(R u113 Z2510 113),Z6849,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z180,Z3830,Z7459,Z180⟩,⟨Z1021,(R (R Z5053 u56 56) u120 120),Z1021,Z1021⟩,⟨(R u107 Z1830 107),(R (R Z5798 u56 56) u120 120),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2679 u120 120),Z6971,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R Z375 u16 16),Z4280,Z7609,(R Z375 u16 16)⟩,⟨Z1174,Z5202,Z1174,Z1174⟩,⟨Z2043,Z6300,Z2043,Z2043⟩,⟨(R u43 Z3009 43),Z7126,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4720 u56 56) u120 120),(R Z7754 u92 92),(R u107 Z554 107)⟩,⟨Z1375,(R (R Z5399 u56 56) u120 120),Z1375,Z1375⟩,⟨(R u43 Z2246 43),Z6592,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),Z7260,(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,Z7398,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4925,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1608,Z5663,Z1608,Z1608⟩,⟨(R u49 Z2528 49),Z6905,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3889,Z7506,(R u65 Z221 65)⟩,⟨Z1065,(R (R (R Z5084 u56 56) u78 78) u120 120),Z1065,Z1065⟩,⟨Z1878,(R (R Z5863 u56 56) u120 120),Z1878,Z1878⟩,⟨Z2734,(R Z6994 u92 92),Z2734,Z2734⟩⟩,⟨⟨Z392,(R Z4388 u87 87),(R Z7648 u92 92),Z392⟩,⟨(R Z1227 u56 56),(R Z5232 u87 87),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u102 Z2086 102),Z6340,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z3056,(R (R Z7178 u16 16) u92 92),Z3056,Z3056⟩⟩,⟨⟨Z602,(R Z4758 u78 78),Z7783,Z602⟩,⟨(R u26 Z1414 26),(R Z5447 u86 86),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2278 107),Z6749,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3394,(R Z7299 u16 16),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3712,Z7420,(R u65 Z71 65)⟩,⟨Z970,(R (R (R Z4962 u56 56) u86 86) u120 120),Z970,Z970⟩,⟨(R Z1672 u92 92),(R Z5708 u93 93),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u49 Z2586 49),(R Z6927 u16 16),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4106 u56 56) u120 120),Z7543,(R (R Z294 u78 78) u86 86)⟩,⟨Z1106,(R (R (R (R Z5111 u56 56) u78 78) u87 87) u120 120),Z1106,Z1106⟩,⟨(R u109 Z1936 109),Z6066,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2812 u56 56),Z7038,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z429,(R (R Z4498 u56 56) u120 120),Z7680,Z429⟩,⟨(R u26 Z1309 26),Z5300,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2197,Z6428,Z2197,Z2197⟩,⟨Z3105,Z7198,Z3105,Z3105⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4799 u86 86) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1432,(R Z5493 u86 86),Z1432,Z1432⟩,⟨(R u109 Z2324 109),Z6780,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3460,(R Z7317 u16 16),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z158,Z3761,Z7440,Z158⟩,⟨Z997,(R Z5007 u93 93),Z997,Z997⟩,⟨Z1755,(R Z5742 u93 93),Z1755,Z1755⟩,⟨Z2648,Z6944,Z2648,Z2648⟩⟩,⟨⟨(R Z349 u87 87),(R Z4172 u78 78),Z7584,(R Z349 u87 87)⟩,⟨Z1152,(R (R (R Z5153 u56 56) u78 78) u120 120),Z1152,Z1152⟩,⟨Z1999,Z6160,Z1999,Z1999⟩,⟨Z2946,Z7078,Z2946,Z2946⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4574 u56 56) u120 120),Z7708,(R Z507 u78 78)⟩,⟨(R u26 Z1325 26),(R Z5337 u87 87),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2229 107),Z6486,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3211,Z7234,Z3211,Z3211⟩⟩,⟨⟨Z753,Z4846,Z753,Z753⟩,⟨Z1522,(R Z5531 u87 87),Z1522,Z1522⟩,⟨Z2435,Z6815,Z2435,Z2435⟩,⟨Z3527,(R Z7336 u16 16),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,(R Z7366 u16 16),(R u65 Z23 65)⟩,⟨(R Z824 u78 78),(R Z4904 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1583,(R Z5576 u87 87),Z1583,Z1583⟩,⟨(R u113 Z2514 113),Z6853,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z186,Z3861,Z7479,Z186⟩,⟨Z1028,(R (R Z5059 u78 78) u87 87),Z1028,Z1028⟩,⟨Z1849,(R (R Z5813 u56 56) u120 120),Z1849,Z1849⟩,⟨(R u49 Z2692 49),Z6975,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z380,(R Z4322 u86 86),Z7627,Z380⟩,⟨Z1204,Z5207,Z1204,Z1204⟩,⟨Z2048,Z6308,Z2048,Z2048⟩,⟨Z3021,Z7138,Z3021,Z3021⟩⟩,⟨⟨Z565,(R Z4737 u87 87),(R Z7764 u92 92),Z565⟩,⟨Z1385,(R (R Z5408 u56 56) u120 120),Z1385,Z1385⟩,⟨(R u43 Z2250 43),Z6664,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3322,Z7268,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3653,Z7405,(R u1 Z42 1)⟩,⟨(R u26 Z900 26),Z4934,(R u26 Z900 26),(R u26 Z900 26)⟩,⟨(R Z1621 u93 93),(R (R Z5689 u56 56) u120 120),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2549 113),Z6909,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z231 65),(R Z3990 u86 86),Z7513,(R u65 Z231 65)⟩,⟨(R (R Z1093 u86 86) u93 93),(R (R Z5090 u78 78) u86 86),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z1885,Z5960,Z1885,Z1885⟩,⟨(R (R (R Z2758 u38 38) u56 56) u62 62),Z7002,(R (R (R Z2758 u38 38) u56 56) u62 62),(R (R (R Z2758 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z396,(R Z4400 u87 87),Z7653,Z396⟩,⟨(R (R (R Z1251 u86 86) u87 87) u120 120),Z5255,(R (R (R Z1251 u86 86) u87 87) u120 120),(R (R (R Z1251 u86 86) u87 87) u120 120)⟩,⟨(R Z2100 u120 120),Z6356,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u64 Z3065 64),(R Z7183 u16 16),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z612 u92 92),Z4768,Z7791,(R Z612 u92 92)⟩,⟨Z1419,(R Z5453 u86 86),Z1419,Z1419⟩,⟨(R u45 Z2301 45),(R Z6764 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3432,(R Z7303 u16 16),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,Z7425,(R u1 Z100 1)⟩,⟨(R Z984 u87 87),(R (R Z4968 u87 87) u93 93),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z5719 u93 93),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2602 113),Z6932,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z310,(R Z4124 u78 78),(R Z7568 u92 92),Z310⟩,⟨Z1110,(R Z5132 u78 78),Z1110,Z1110⟩,⟨(R u102 Z1976 102),Z6092,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z7054 u16 16),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z443 65),Z4504,(R Z7689 u92 92),(R u65 Z443 65)⟩,⟨(R u26 Z1313 26),Z5306,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2204 u110 110),Z6452,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7206,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4809 u56 56) u86 86) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1473,(R (R (R Z5499 u56 56) u86 86) u120 120),Z1473,Z1473⟩,⟨(R (R u109 Z2328 109) u110 110),Z6785,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3465,(R (R Z7322 u16 16) u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z162,Z3765,(R Z7445 u92 92),Z162⟩,⟨Z1001,(R (R Z5017 u56 56) u120 120),Z1001,Z1001⟩,⟨Z1771,(R (R (R Z5747 u56 56) u93 93) u120 120),Z1771,Z1771⟩,⟨(R Z2653 u56 56),Z6955,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z353,(R Z4180 u78 78),(R Z7589 u92 92),Z353⟩,⟨Z1157,(R Z5172 u78 78),Z1157,Z1157⟩,⟨Z2017,Z6174,Z2017,Z2017⟩,⟨(R u26 Z2966 26),(R Z7097 u92 92),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z4608 u56 56) u120 120),Z7728,(R (R Z511 u78 78) u90 90)⟩,⟨(R u26 Z1330 26),(R (R Z5359 u56 56) u120 120),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u107 Z2234 107),Z6511,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3237,Z7240,Z3237,Z3237⟩⟩,⟨⟨Z767,(R (R (R Z4855 u56 56) u93 93) u120 120),Z767,Z767⟩,⟨(R u26 Z1530 26),(R (R Z5537 u87 87) u93 93),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R Z2483 u110 110),Z6824,(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨Z3545,(R Z7341 u16 16),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,(R Z7374 u16 16),(R u65 Z27 65)⟩,⟨Z828,(R Z4909 u78 78),Z828,Z828⟩,⟨Z1587,(R (R (R Z5581 u56 56) u87 87) u120 120),Z1587,Z1587⟩,⟨(R u113 Z2518 113),Z6886,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z190,Z3875,Z7486,Z190⟩,⟨(R Z1037 u92 92),(R Z5068 u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1859,(R (R Z5843 u56 56) u120 120),Z1859,Z1859⟩,⟨(R u113 Z2713 113),Z6980,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z384,(R Z4358 u86 86),Z7635,Z384⟩,⟨Z1212,(R Z5217 u86 86),Z1212,Z1212⟩,⟨Z2058,Z6316,Z2058,Z2058⟩,⟨(R u107 Z3035 107),Z7142,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z587 u16 16),Z4746,Z7772,(R Z587 u16 16)⟩,⟨Z1403,(R (R Z5414 u56 56) u120 120),Z1403,Z1403⟩,⟨(R u107 Z2270 107),Z6718,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3349,Z7288,Z3349,Z3349⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3680,Z7411,(R u65 Z63 65)⟩,⟨(R (R Z931 u86 86) u90 90),Z4947,(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1625,Z5695,Z1625,Z1625⟩,⟨(R u113 Z2553 113),(R Z6918 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4052 u78 78),(R Z7526 u92 92),(R u65 Z239 65)⟩,⟨Z1098,(R (R Z5099 u78 78) u86 86),Z1098,Z1098⟩,⟨Z1889,(R Z5992 u92 92),Z1889,Z1889⟩,⟨Z2787,Z7006,Z2787,Z2787⟩⟩,⟨⟨Z400,(R (R (R Z4408 u56 56) u87 87) u120 120),Z7657,Z400⟩,⟨(R u26 Z1257 26),(R Z5265 u93 93),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6372,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3080,Z7189,Z3080,Z3080⟩⟩,⟨⟨(R Z616 u92 92),Z4774,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1423,(R (R Z5461 u86 86) u93 93),Z1423,Z1423⟩,⟨(R u45 Z2310 45),(R (R Z6769 u16 16) u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3437,(R Z7308 u16 16),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,Z7429,(R u65 Z117 65)⟩,⟨Z989,(R Z4976 u87 87),Z989,Z989⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5724 u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2612 113),(R Z6936 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z330,(R Z4142 u78 78),Z7573,Z330⟩,⟨Z1114,(R Z5137 u78 78),Z1114,Z1114⟩,⟨(R u102 Z1985 102),Z6112,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R Z2839 u87 87),(R Z7059 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z459,(R (R (R Z4537 u56 56) u93 93) u120 120),(R Z7694 u92 92),Z459⟩,⟨(R u26 Z1317 26),(R (R (R Z5323 u56 56) u86 86) u120 120),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2213 43),Z6458,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 Z3189 126),Z7218,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R Z697 u16 16),(R Z4816 u87 87),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1488,(R (R (R Z5505 u56 56) u86 86) u120 120),Z1488,Z1488⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6796 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3500,(R Z7326 u16 16),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z166,Z3795,(R Z7450 u92 92),Z166⟩,⟨Z1005,Z5036,Z1005,Z1005⟩,⟨Z1781,Z5758,Z1781,Z1781⟩,⟨Z2664,Z6962,Z2664,Z2664⟩⟩,⟨⟨Z359,Z4206,(R Z7595 u92 92),Z359⟩,⟨Z1161,(R (R (R Z5183 u56 56) u78 78) u120 120),Z1161,Z1161⟩,⟨Z2025,(R Z6234 u16 16),Z2025,Z2025⟩,⟨(R u126 Z2978 126),Z7109,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4680 u56 56) u120 120),(R Z7736 u92 92),(R u43 Z521 43)⟩,⟨Z1361,(R Z5370 u93 93),Z1361,Z1361⟩,⟨(R u107 Z2238 107),Z6528,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3260 u128 128),Z7246,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z775,(R (R Z4864 u56 56) u120 120),Z775,Z775⟩,⟨(R (R (R (R Z1566 u78 78) u86 86) u90 90) u93 93),(R Z5542 u87 87),(R (R (R (R Z1566 u78 78) u86 86) u90 90) u93 93),(R (R (R (R Z1566 u78 78) u86 86) u90 90) u93 93)⟩,⟨(R u49 Z2490 49),Z6831,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3566,(R Z7348 u16 16),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3620,(R Z7381 u16 16),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4918 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1591,(R Z5658 u93 93),Z1591,Z1591⟩,⟨(R u49 Z2524 49),Z6897,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3883,Z7493,(R u1 Z195 1)⟩,⟨(R Z1041 u92 92),(R (R Z5074 u78 78) u87 87),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1869,Z5856,Z1869,Z1869⟩,⟨(R u113 Z2720 113),Z6988,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z388,(R Z4374 u87 87),(R Z7643 u92 92),Z388⟩,⟨(R Z1223 u56 56),(R Z5223 u87 87),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u102 Z2079 102),Z6332,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨(R u107 Z3044 107),(R Z7174 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4751 u78 78),Z7777,(R Z591 u16 16)⟩,⟨(R Z1409 u92 92),(R (R Z5426 u86 86) u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2274 107),Z6727,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3385,(R Z7295 u16 16),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3688,Z7415,(R u65 Z67 65)⟩,⟨Z941,(R Z4954 u86 86),Z941,Z941⟩,⟨Z1653,Z5701,Z1653,Z1653⟩,⟨(R u113 Z2557 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z258,Z4098,Z7533,Z258⟩,⟨Z1102,(R (R Z5106 u78 78) u87 87),Z1102,Z1102⟩,⟨(R u109 (R u102 Z1918 102) 109),Z6044,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R Z2808 u56 56),Z7027,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z404,(R Z4470 u93 93),Z7665,Z404⟩,⟨(R Z1304 u90 90),Z5274,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2175,Z6408,Z2175,Z2175⟩,⟨(R (R Z3101 u92 92) u128 128),Z7193,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u45 Z625 45),(R Z4785 u87 87),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u26 Z1427 26),(R Z5478 u86 86),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u109 Z2320 109),(R Z6774 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3454,(R Z7312 u16 16),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R Z7434 u92 92),(R u65 Z127 65)⟩,⟨Z993,(R (R Z4998 u56 56) u120 120),Z993,Z993⟩,⟨Z1745,(R Z5735 u93 93),Z1745,Z1745⟩,⟨(R u113 Z2617 113),Z6940,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z341,(R Z4152 u78 78),Z7579,Z341⟩,⟨Z1120,(R (R (R (R Z5144 u56 56) u78 78) u93 93) u120 120),Z1120,Z1120⟩,⟨(R (R u102 Z1993 102) u110 110),Z6134,(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,⟨(R u113 Z2928 113),Z7068,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4542 u93 93),Z7702,(R u26 Z478 26)⟩,⟨(R u26 Z1321 26),(R Z5333 u87 87),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2225 43),Z6464,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R u126 (R Z3205 u110 110) 126) u128 128),Z7227,(R (R u126 (R Z3205 u110 110) 126) u128 128),(R (R u126 (R Z3205 u110 110) 126) u128 128)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4825 u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1492,(R Z5526 u87 87),Z1492,Z1492⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6806,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3506,(R Z7330 u16 16),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z175,Z3813,Z7455,Z175⟩,⟨Z1009,Z5046,Z1009,Z1009⟩,⟨(R u107 Z1818 107),Z5776,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2674,Z6966,Z2674,Z2674⟩⟩,⟨⟨Z366,(R (R Z4240 u56 56) u120 120),Z7600,Z366⟩,⟨Z1165,(R Z5191 u78 78),Z1165,Z1165⟩,⟨Z2032,(R Z6248 u16 16),Z2032,Z2032⟩,⟨(R u126 Z2989 126),Z7119,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u107 Z545 107),Z4708,(R Z7743 u92 92),(R u107 Z545 107)⟩,⟨Z1368,Z5379,Z1368,Z1368⟩,⟨Z2242,(R Z6562 u92 92),Z2242,Z2242⟩,⟨(R u64 Z3270 64),(R Z7253 u92 92),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z810,(R (R Z4885 u56 56) u120 120),Z810,Z810⟩,⟨Z1575,(R (R (R Z5555 u56 56) u87 87) u120 120),Z1575,Z1575⟩,⟨(R u113 Z2506 113),(R Z6843 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3574,(R (R Z7354 u16 16) u92 92),Z3574,Z3574⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36329 ok36329)
