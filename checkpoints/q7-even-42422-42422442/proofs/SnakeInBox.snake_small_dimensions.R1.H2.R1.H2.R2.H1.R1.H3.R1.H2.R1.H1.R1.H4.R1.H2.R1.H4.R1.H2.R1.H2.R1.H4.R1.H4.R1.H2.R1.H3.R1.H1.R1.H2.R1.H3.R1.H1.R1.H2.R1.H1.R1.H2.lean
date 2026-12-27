import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s28332 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293461) (lf 7010591507102250238000) (lf 57349)) (node (lf 31338833174565) (lf 1335372) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691405495) (lf 13825065006) (lf 106115691405495) (lf 106115691405495)) (node (lf 876647) (lf 1099008066416705644) (lf 876647) (lf 876647))) (node (node (lf 84122371432583) (lf 3424585) (lf 8707908152260916215888) (lf 84122371432583)) (node (lf 59927477755949) (lf 900825488254632000) (lf 59927477755949) (lf 59927477755949)) (node (lf 57729796874249) (lf 15033172044) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205487591464) (lf 130851414065166) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 114910844559503) (lf 3424633) (lf 114910844559503) (lf 114910844559503)) (node (lf 1466419) (lf 1008889885857775640) (lf 1466419) (lf 1466419)) (node (lf 12396716465226540220488) (lf 14161412144) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129856946281) (lf 17181311024) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3959676955) (lf 11274838056) (lf 3959676955) (lf 3959676955)) (node (lf 12416639145) (lf 8264979106917989695528) (lf 12416639145) (lf 12416639145)) (node (lf 5973286937) (lf 950360688256548912) (lf 5973286937) (lf 5973286937)) (node (lf 16577781943) (lf 7674638258362913259556) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1204363) (lf 3309861) (lf 8707800048277673082928) (lf 1204363)) (node (lf 57728186064937) (lf 16107724912) (lf 57728186064937) (lf 57728186064937)) (node (lf 1441187619047702584) (lf 131953610063926) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 129751499767816) (lf 1990851) (lf 1990851))) (node (node (lf 7379454317793767399558) (lf 3473749) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 61026184060971) (lf 1008919575893114958) (lf 61026184060971) (lf 61026184060971)) (node (lf 8560262142083443769540) (lf 14966390792) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8855486620552901755048) (lf 8560172037099036901396) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1243006692703223812) (lf 13086605347) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16443138213) (lf 6715389548831227346974) (lf 16443138213) (lf 16443138213)) (node (lf 696403) (lf 16376389748) (lf 696403) (lf 696403)) (node (lf 141303419363561) (lf 17181376568) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1288063580369010702) (lf 116559171977262) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 136902151184553) (lf 819749693805674540) (lf 136902151184553) (lf 136902151184553)) (node (lf 761883) (lf 116010422599730) (lf 761883) (lf 761883)) (node (lf 9445854497302812229816) (lf 7674728330355460833316) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 13221568645) (lf 3244337) (lf 1153029269094957112) (lf 13221568645)) (node (lf 128105521225897) (lf 900806796556959774) (lf 128105521225897) (lf 128105521225897)) (node (lf 1614019) (lf 136351925076026) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 7674611221371986198536) (lf 15638241477) (lf 15638241477))) (node (node (lf 11611021451) (lf 3514795) (lf 11611021451) (lf 11611021451)) (node (lf 61027123585039) (lf 756688303369289752) (lf 61027123585039) (lf 61027123585039)) (node (lf 12249052440094493458500) (lf 1099000913752653832) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 15772246187) (lf 101166210285606) (lf 15772246187) (lf 15772246187))) (node (node (lf 3691192343) (lf 89620398587928) (lf 3691192343) (lf 3691192343)) (node (lf 93694038668630720082395158) (lf 7379535385880762466334) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 974937) (lf 1071979317867429924) (lf 974937) (lf 974937)) (node (lf 9445818464107210014896) (lf 127556503011396) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1368227) (lf 1116999922186387510) (lf 1368227) (lf 1368227)) (node (lf 138001528610987) (lf 136350985551916) (lf 138001528610987) (lf 138001528610987)) (node (lf 1826971) (lf 122608297689148) (lf 1826971) (lf 1826971)) (node (lf 141303956250849) (lf 882796790993616934) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 11208302727) (lf 3244349) (lf 1062977062656868412) (lf 11208302727)) (node (lf 102815948431499) (lf 94567664042028) (lf 102815948431499) (lf 102815948431499)) (node (lf 1630279) (lf 1080973869248512072) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 8560145008904202862600) (lf 15638257863) (lf 15638257863))) (node (node (lf 87420906365063) (lf 3260781) (lf 87420906365063) (lf 87420906365063)) (node (lf 106114751766697) (lf 7084369463003828371480) (lf 106114751766697) (lf 106114751766697)) (node (lf 8781650092566125297862) (lf 1062972117136277518) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211023) (lf 114360618450986) (lf 7584211023) (lf 7584211023))) (node (node (lf 10330573011789929414664) (lf 107212987531294) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653869361651826838) (lf 819747494782418984) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827015) (lf 1071979318001647654) (lf 1827015) (lf 1827015)) (node (lf 1675405039932047444) (lf 6272640672762163413028) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 56628540153895) (lf 1116999922857476160) (lf 56628540153895) (lf 56628540153895)) (node (lf 35738356211759) (lf 927847081589604398) (lf 35738356211759) (lf 35738356211759)) (node (lf 1827023) (lf 1062972120357503038) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 1044928579018129450) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155655) (lf 3490073) (lf 855780690384879664) (lf 155655)) (node (lf 26940786663433) (lf 1008922877850550356) (lf 26940786663433) (lf 26940786663433)) (node (lf 864796144299327646) (lf 16643981358) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1892581) (lf 639585917903945736) (lf 1892581) (lf 1892581))) (node (node (lf 110512261111943) (lf 3440973) (lf 1153051260938453072) (lf 110512261111943)) (node (lf 11879686315) (lf 109960827076680) (lf 11879686315) (lf 11879686315)) (node (lf 99135754527527676485861384) (lf 123159127523406) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835915945) (lf 882783596854083598) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 936845489248256136) (lf 3539321) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 11289920813158002606098) (lf 9150539907251877609496) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 132506252353743) (lf 14161477688) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856913457) (lf 114361155321906) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1532059) (lf 11544059948) (lf 1532059) (lf 1532059)) (node (lf 106115288719513) (lf 7600923341861002149928) (lf 106115288719513) (lf 106115288719513)) (node (lf 16711885013) (lf 1004407182319927344) (lf 16711885013) (lf 16711885013)) (node (lf 13872496543863466164312) (lf 1153019372147982372) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1597587) (lf 3227943) (lf 8781695110963702595632) (lf 1597587)) (node (lf 92919941079177) (lf 83572547764248) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197744825) (lf 9150449853951027707962) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315726437) (lf 6272631650169745866760) (lf 7315726437) (lf 7315726437))) (node (node (lf 2885902347) (lf 3424599) (lf 2885902347) (lf 2885902347)) (node (lf 34637904994319) (lf 14228258900) (lf 34637904994319) (lf 34637904994319)) (node (lf 8560262142083443769480) (lf 1004399483054063624) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1925227) (lf 96768029491236) (lf 1925227) (lf 1925227))) (node (node (lf 1220755) (lf 107213659177000) (lf 1220755) (lf 1220755)) (node (lf 16443187349) (lf 837756396002197534) (lf 16443187349) (lf 16443187349)) (node (lf 1728659) (lf 1004396186398179364) (lf 1728659) (lf 1728659)) (node (lf 132507191877809) (lf 15570108476) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 105014031999119) (lf 131952334995502) (lf 105014031999119) (lf 105014031999119)) (node (lf 1531963) (lf 1080958476085477420) (lf 1531963) (lf 1531963)) (node (lf 1007691) (lf 950373882530496562) (lf 1007691) (lf 1007691)) (node (lf 2056315) (lf 1153035864822644772) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11074183301) (lf 3277107) (lf 1153051259327840312) (lf 11074183301)) (node (lf 8560118009301034123428) (lf 92368640786472) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 46734412161093) (lf 1080969471202000960) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 7231916385199915925512) (lf 15906676901) (lf 15906676901))) (node (node (lf 1417361) (lf 3260771) (lf 1417361) (lf 1417361)) (node (lf 35737416622121) (lf 7379454317788934766616) (lf 35737416622121) (lf 35737416622121)) (node (lf 61028331806735) (lf 1004393985898496014) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722466349) (lf 114360350015526) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671562903) (lf 107212584878104) (lf 10671562903) (lf 10671562903)) (node (lf 93696104730989123407757334) (lf 7822284265248361283614) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 974919) (lf 950356289538883622) (lf 974919) (lf 974919)) (node (lf 9445818463007429755056) (lf 129756331606096) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10773096719422698307588) (lf 107214866579514) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1126004372998013082) (lf 100060658843694) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2056395) (lf 122609505796156) (lf 2056395) (lf 2056395)) (node (lf 141303889133792) (lf 1153035864956862502) (lf 141303889133792) (lf 141303889133792)))) (node (node (node (lf 13355835527) (lf 3440961) (lf 140753461166140) (lf 13355835527)) (node (lf 1053936882281627786) (lf 109960827043886) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893181639) (lf 9150512912042392404040) (lf 13893181639) (lf 13893181639)) (node (lf 16577781927) (lf 8707800026287440527368) (lf 16577781927) (lf 16577781927))) (node (node (lf 113810124955783) (lf 3375473) (lf 113810124955783) (lf 113810124955783)) (node (lf 132504104607917) (lf 7379535382582227583000) (lf 132504104607917) (lf 132504104607917)) (node (lf 8781650092016033906830) (lf 1004396185324437524) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927759) (lf 134151828045866) (lf 7449927759) (lf 7449927759))) (node (node (lf 84122774184073) (lf 1116999920575774750) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524816023607) (lf 1008898681950552104) (lf 66524816023607) (lf 66524816023607)) (node (lf 1630359) (lf 1004403883382341674) (lf 1630359) (lf 1630359)) (node (lf 16712114389) (lf 7010510435711887654948) (lf 16712114389) (lf 16712114389))) (node (node (lf 88859811120682653817520134) (lf 927851487487967304) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592303) (lf 109956263641134) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401323098192) (lf 1062965523690389572) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3482023) (lf 8707718980185845383210) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 1062946276330930224) (lf 1138821)) (node (lf 57727112241161) (lf 1080987068958376032) (lf 57727112241161) (lf 57727112241161)) (node (lf 105565935550622) (lf 9150449851752004452406) (lf 105565935550622) (lf 105565935550622)) (node (lf 1876131) (lf 96766150443016) (lf 1876131) (lf 1876131))) (node (node (lf 92919001391241) (lf 3440975) (lf 1153052362060709992) (lf 92919001391241)) (node (lf 15906218155) (lf 1080973871396290632) (lf 15906218155) (lf 15906218155)) (node (lf 114912455614601) (lf 123159530176596) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835899561) (lf 93468420816916) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (node (lf 16308953267) (lf 131951596797976) (lf 16308953267) (lf 16308953267)) (node (lf 123709085524113) (lf 14161526846) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129722499121) (lf 17181327410) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12550627475) (lf 107214866432046) (lf 12550627475) (lf 12550627475)) (node (lf 136901614297241) (lf 109962437656616) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101272217) (lf 1062965522348212272) (lf 15101272217) (lf 15101272217)) (node (lf 141303956300009) (lf 882795691481989156) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 2483101701) (lf 3162411) (lf 1153052358302613552) (lf 2483101701)) (node (lf 128104984289447) (lf 1008889889079164952) (lf 128104984289447) (lf 128104984289447)) (node (lf 1153027620231119024) (lf 109963645616186) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852630117) (lf 8560027915313891016712) (lf 7852630117) (lf 7852630117))) (node (node (lf 1400971) (lf 3391835) (lf 1400971) (lf 1400971)) (node (lf 25841409253391) (lf 16107307120) (lf 25841409253391) (lf 25841409253391)) (node (lf 7181279307) (lf 116007604027400) (lf 7181279307) (lf 7181279307)) (node (lf 16040960235) (lf 107763145932836) (lf 16040960235) (lf 16040960235))) (node (node (lf 14295441557) (lf 109964250185800) (lf 14295441557) (lf 14295441557)) (node (lf 134152768077972) (lf 954849988058660894) (lf 134152768077972) (lf 134152768077972)) (node (lf 102762089264516544363790356) (lf 1004403882979688484) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419347153) (lf 2097212) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 999903581552427150) (lf 1335342) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 33539064487963) (lf 102266124582956) (lf 33539064487963) (lf 33539064487963)) (node (lf 1827037) (lf 1071979318806954034) (lf 1827037) (lf 1827037)) (node (lf 16846315707) (lf 8781713118765142343716) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1006706695) (lf 3424567) (lf 936856480001851452) (lf 1006706695)) (node (lf 1400875) (lf 900812294115098664) (lf 1400875) (lf 1400875)) (node (lf 97926681079912863791333380) (lf 113262583201856) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 8560117987306438590472) (lf 1892455) (lf 1892455))) (node (node (lf 25840603750411) (lf 3211625) (lf 25840603750411) (lf 25840603750411)) (node (lf 62125695672361) (lf 8855193843688383250456) (lf 62125695672361) (lf 62125695672361)) (node (lf 12322785372643846045710) (lf 1004400582968360974) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 132507057823917) (lf 134151559610406) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12282159251) (lf 10201096216) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669479) (lf 109961766567966) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777875) (lf 116009617293350) (lf 1777875) (lf 1777875)) (node (lf 16443662515) (lf 130857453863016) (lf 16443662515) (lf 16443662515))) (node (node (lf 11611218085) (lf 12482797626) (lf 11611218085) (lf 11611218085)) (node (lf 1423172670715281452) (lf 12214255662) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1810525) (lf 129757338239036) (lf 1810525) (lf 1810525)) (node (lf 1157561459784024256) (lf 8560081977201117233194) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1122313) (lf 3195205) (lf 8560226103384309628990) (lf 1122313)) (node (lf 26941055131685) (lf 837769595913191478) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893165191) (lf 123158724870216) (lf 13893165191) (lf 13893165191)) (node (lf 66527500754985) (lf 91268994875406) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 927828394321764490) (lf 3178869) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 132503030800529) (lf 7600923333064909127704) (lf 132503030800529) (lf 132503030800529)) (node (lf 62127843434573) (lf 1004410478975811604) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192090831) (lf 11811651632) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 972861642219094152) (lf 92369915854888) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953443865) (lf 6863008542915004121128) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510288981) (lf 1004417077522071594) (lf 6510288981) (lf 6510288981)) (node (lf 8121147447) (lf 7010528450110397169700) (lf 8121147447) (lf 8121147447))) (node (node (lf 127005875298439) (lf 1117002671837872200) (lf 127005875298439) (lf 127005875298439)) (node (lf 4228341815) (lf 13422362670) (lf 4228341815) (lf 4228341815)) (node (lf 9445746397716005191888) (lf 1071979320820219984) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3211529) (lf 8560226092389193351210) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 7674728336952530599984) (lf 1138823)) (node (lf 31338833158153) (lf 15033172035) (lf 31338833158153) (lf 31338833158153)) (node (lf 35738356260913) (lf 12214435894) (lf 35738356260913) (lf 35738356260913)) (node (lf 1892515) (lf 104462731952136) (lf 1892515) (lf 1892515))) (node (node (lf 6198790635083801870468) (lf 3244369) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15906218149) (lf 123154966773836) (lf 15906218149) (lf 15906218149)) (node (lf 128106595131529) (lf 136354475212896) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789159081) (lf 127553281785876) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7748434236364146507923) (lf 3473791) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8929061901273685835922) (lf 6862945487022662680606) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1080978823360086160) (lf 15839420524) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132507192107241) (lf 114361557975096) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14765211796) (lf 10939367470) (lf 14765211796) (lf 14765211796)) (node (lf 12416524441) (lf 116559507521576) (lf 12416524441) (lf 12416524441)) (node (lf 9150593986187708924056) (lf 1099000916437008432) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 141303956185273) (lf 1071946878650122276) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 4630814725) (lf 3309867) (lf 8707718987882426777656) (lf 4630814725)) (node (lf 97318121808009) (lf 86871082647582) (lf 97318121808009) (lf 97318121808009)) (node (lf 140750441873584) (lf 9150539925943575281722) (lf 140750441873584) (lf 140750441873584)) (node (lf 7852564517) (lf 8560036922513145774088) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624270987) (lf 3408225) (lf 13624270987) (lf 13624270987)) (node (lf 61026049810447) (lf 6862900447727854010392) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535388921925) (lf 1044957718224109576) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846282987) (lf 17181212708) (lf 16846282987) (lf 16846282987))) (node (node (lf 14295408773) (lf 136352529252472) (lf 14295408773) (lf 14295408773)) (node (lf 34638441930803) (lf 7084369466302363254814) (lf 34638441930803) (lf 34638441930803)) (node (lf 9003002018649834406036) (lf 1004417077119418404) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419314353) (lf 129755123646526) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 319523) (lf 900827140072210486) (lf 319523) (lf 319523)) (node (lf 94905178124557991190806554) (lf 113261241024556) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810587) (lf 1044957721445335096) (lf 1810587) (lf 1810587)) (node (lf 210014909153342) (lf 6789194543922755797030) (lf 210014909153342) (lf 210014909153342)))) (node (node (node (lf 4764852231) (lf 3277113) (lf 1044949469739221052) (lf 4764852231)) (node (lf 90068884532267570048622626) (lf 1008898685172187176) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 954873085387358340) (lf 131954281152576) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449927719) (lf 1062924286098374664) (lf 7449927719) (lf 7449927719))) (node (node (lf 43433863667727) (lf 3342697) (lf 43433863667727) (lf 43433863667727)) (node (lf 91882494649641645491191848) (lf 837753097467314200) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 114912858300559) (lf 1004407180038225934) (lf 114912858300559) (lf 114912858300559)) (node (lf 131957302050988) (lf 101166478721066) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 6715326495144419672198) (lf 819744752982736926) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7010591510958326464662) (lf 123155906297886) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777815) (lf 1004417077253636134) (lf 1777815) (lf 1777815)) (node (lf 66528306159701) (lf 134156257230956) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 15369347237) (lf 954870336271843392) (lf 15369347237) (lf 15369347237)) (node (lf 35738356244535) (lf 1008908577555300398) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305045) (lf 17181597756) (lf 15101305045) (lf 15101305045)) (node (lf 3195139) (lf 8707691958588081111082) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9740205152082650513412) (lf 3342661) (lf 1153035866970128452) (lf 9740205152082650513412)) (node (lf 59926403964965) (lf 864793392700719162) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259986953) (lf 1080977167783411788) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 104463134605326) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11879456911) (lf 3309941) (lf 11879456911) (lf 11879456911)) (node (lf 1080961228892078224) (lf 900803493458673688) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 53331750395977) (lf 14966620196) (lf 53331750395977) (lf 53331750395977)) (node (lf 131957436268750) (lf 127555160834096) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 972878684850651272) (lf 1008913530189774888) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 11511056563710617518104) (lf 100066832859176) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 6510288969) (lf 1099000916034355242) (lf 6510288969) (lf 6510288969)) (node (lf 7986798647) (lf 1153014974101405732) (lf 7986798647) (lf 7986798647))) (node (node (lf 8486322021408760414342) (lf 116561319460940) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 34638307647519) (lf 622638) (lf 34638307647519) (lf 34638307647519)) (node (lf 1153045214564909264) (lf 1099005867393450088) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3244303) (lf 1153049059365027882) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 90117) (lf 3375385) (lf 7231952435987167510576) (lf 90117)) (node (lf 22542605918217) (lf 1597516) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691405471) (lf 14227767342) (lf 106115691405471) (lf 106115691405471)) (node (lf 942183) (lf 140753327775852) (lf 942183) (lf 942183))) (node (node (lf 92918464454791) (lf 3457353) (lf 8781695128555888640080) (lf 92918464454791)) (node (lf 59927477723173) (lf 927847086018904128) (lf 59927477723173) (lf 59927477723173)) (node (lf 99135754527527676485877828) (lf 16107044940) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205353373736) (lf 7010501416418004992014) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11879456905) (lf 3449251) (lf 11879456905) (lf 11879456905)) (node (lf 63225878470707) (lf 10201169944) (lf 63225878470707) (lf 63225878470707)) (node (lf 123709085573321) (lf 14966718512) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946257) (lf 101167015591986) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1302683) (lf 13087604776) (lf 1302683) (lf 1302683)) (node (lf 12416639129) (lf 8855274917277769089064) (lf 12416639129) (lf 12416639129)) (node (lf 8120901657) (lf 1004403883784994864) (lf 8120901657) (lf 8120901657)) (node (lf 1117028513516142774) (lf 8560081973902582349860) (lf 1117028513516142774) (lf 1117028513516142774)))) (node (node (node (lf 1335435) (lf 3326245) (lf 8781587024572645507120) (lf 1335435)) (node (lf 57727649128457) (lf 16644595832) (lf 57727649128457) (lf 57727649128457)) (node (lf 1441187619047702576) (lf 136351656640566) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1597603) (lf 134149546344456) (lf 1597603) (lf 1597603))) (node (node (lf 7379454317793767399556) (lf 3539285) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 34637904994343) (lf 1080977169931173966) (lf 34637904994343) (lf 34637904994343)) (node (lf 7969930299079227113608) (lf 1004392885984198664) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150634525732254580904) (lf 1153049057888632852) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1243039678052057092) (lf 10939293742) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16443138197) (lf 6862963501421172195358) (lf 16443138197) (lf 16443138197)) (node (lf 1745107) (lf 2097363) (lf 1745107) (lf 1745107)) (node (lf 132507192074417) (lf 12751192124) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1288063580368977934) (lf 116561319460910) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 136902151184537) (lf 837764092583591980) (lf 136902151184537) (lf 136902151184537)) (node (lf 680011) (lf 1004407182454145074) (lf 680011) (lf 680011)) (node (lf 9187586568371679461560) (lf 8560172045895129923620) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1220741) (lf 3162419) (lf 1153035866164822072) (lf 1220741)) (node (lf 128104984289417) (lf 1008893187614048286) (lf 128104984289417) (lf 128104984289417)) (node (lf 1630403) (lf 8265042170506912530496) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 8560054936911655288840) (lf 15638241445) (lf 15638241445))) (node (node (lf 1417355) (lf 3539297) (lf 1417355) (lf 1417355)) (node (lf 1450033) (lf 6715371531134182948888) (lf 1450033) (lf 1450033)) (node (lf 12249124497688531386436) (lf 140752454746120) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9224444023324234301610) (lf 11140562982) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2080563219) (lf 107212584632344) (lf 2080563219) (lf 2080563219)) (node (lf 93696104730989123407855654) (lf 7822257243650597011486) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 729111) (lf 140751649669156) (lf 729111) (lf 729111)) (node (lf 8892402629997261095088) (lf 129755526299716) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1400995) (lf 12215148598) (lf 1400995) (lf 1400995)) (node (lf 855786745484361882) (lf 837769590141796398) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1728715) (lf 116011630624828) (lf 1728715) (lf 1728715)) (node (lf 141303956250817) (lf 140748628918310) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 13355786375) (lf 3277117) (lf 140753058463804) (lf 13355786375)) (node (lf 129205167038635) (lf 11543904300) (lf 129205167038635) (lf 129205167038635)) (node (lf 5302198343) (lf 13422395464) (lf 5302198343) (lf 5302198343)) (node (lf 15638257831) (lf 7674728314962298044424) (lf 15638257831) (lf 15638257831))) (node (node (lf 113809185431687) (lf 3342701) (lf 113809185431687) (lf 113809185431687)) (node (lf 97318390276241) (lf 7379517368183718068248) (lf 97318390276241) (lf 97318390276241)) (node (lf 8191291231262545068174) (lf 1071979316391034894) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584210991) (lf 127554758180906) (lf 7584210991) (lf 7584210991))) (node (node (lf 10330573028832560988180) (lf 954870333990141982) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1515577) (lf 837761893560336424) (lf 1515577) (lf 1515577)) (node (lf 2023647) (lf 1099000915765919782) (lf 2023647) (lf 2023647)) (node (lf 16712114419) (lf 6494001601647080685604) (lf 16712114419) (lf 16712114419))) (node (node (lf 88858040197222780681601030) (lf 12886237248) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356211743) (lf 1080969471201902638) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826975) (lf 1071979319612260414) (lf 1826975) (lf 1826975)) (node (lf 3293443) (lf 1062942977796046890) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 155659) (lf 3522841) (lf 882802288551755824) (lf 155659)) (node (lf 57727649128487) (lf 1080980471888609364) (lf 57727649128487) (lf 57727649128487)) (node (lf 105565935583414) (lf 7084387493895012302902) (lf 105565935583414) (lf 105565935583414)) (node (lf 1925349) (lf 90169080578056) (lf 1925349) (lf 1925349))) (node (node (lf 84122371432581) (lf 3457357) (lf 1153052360450097232) (lf 84122371432581)) (node (lf 130304007577771) (lf 927851484065415240) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455614661) (lf 131955220676686) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108608430249) (lf 140747018305550) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 11289920815357025861650) (lf 116558433779736) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709085573265) (lf 14966784056) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856716849) (lf 127555295051826) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671579283) (lf 13087637548) (lf 10671579283) (lf 10671579283)) (node (lf 136902151184567) (lf 9150449844055423057960) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564368537) (lf 950367285326413872) (lf 14564368537) (lf 14564368537)) (node (lf 13872496543863466033208) (lf 7231952429390097743908) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 7158066364012550996100) (lf 3260711) (lf 1153049059767681072) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 837753103238774808) (lf 128104447402149) (lf 128104447402149)) (node (lf 141300197744817) (lf 105565599039546) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852597349) (lf 6493992579054663139336) (lf 7852597349) (lf 7852597349))) (node (node (lf 5033517067) (lf 3473751) (lf 5033517067) (lf 5033517067)) (node (lf 61027123601455) (lf 1080987065535823968) (lf 61027123601455) (lf 61027123601455)) (node (lf 8560262142083443753096) (lf 950357387037261832) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449976939) (lf 101166076067876) (lf 7449976939) (lf 7449976939))) (node (node (lf 14295408787) (lf 13087408174) (lf 14295408787) (lf 14295408787)) (node (lf 16443023509) (lf 864777994169073694) (lf 16443023509) (lf 16443023509)) (node (lf 1744981) (lf 950356289404665892) (lf 1744981) (lf 1744981)) (node (lf 141303419347177) (lf 15838576700) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 999886538786652302) (lf 131954482479150) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 34638710399027) (lf 1116987273641312300) (lf 34638710399027) (lf 34638710399027)) (node (lf 614427) (lf 1044951123972915250) (lf 614427) (lf 614427)) (node (lf 1007731) (lf 8707908128071660404772) (lf 1007731) (lf 1007731)))) (node (node (node (lf 13221666949) (lf 3309875) (lf 1153052358839484472) (lf 13221666949)) (node (lf 8560081976655523119240) (lf 819747500822282280) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 55530505183301) (lf 12885524544) (lf 55530505183301) (lf 55530505183301)) (node (lf 16443547845) (lf 7674638242969750470664) (lf 16443547845) (lf 16443547845))) (node (node (lf 1417349) (lf 3309923) (lf 1417349) (lf 1417349)) (node (lf 62125695688745) (lf 756688305382555672) (lf 62125695688745) (lf 62125695688745)) (node (lf 61028197556239) (lf 1004396184921784334) (lf 61028197556239) (lf 61028197556239)) (node (lf 13429734148749317144620) (lf 127554489745446) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10268893319) (lf 1008913529116033048) (lf 10268893319) (lf 10268893319)) (node (lf 101717107957927) (lf 8265006123018195828766) (lf 101717107957927) (lf 101717107957927)) (node (lf 581655) (lf 1004399485067329574) (lf 581655) (lf 581655)) (node (lf 1990771) (lf 130855843250256) (lf 1990771) (lf 1990771))) (node (node (lf 10773348923201055662114) (lf 1008913531397734458) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1126002723126591642) (lf 927841584031383598) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1663131) (lf 127557509644348) (lf 1663131) (lf 1663131)) (node (lf 141303889133760) (lf 792726996932493354) (lf 141303889133760) (lf 141303889133760)))) (node (node (node (lf 11208417415) (lf 3506497) (lf 7674728344649111994430) (lf 11208417415)) (node (lf 8633913990596238000266) (lf 131951059927086) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15503794375) (lf 113263120072776) (lf 15503794375) (lf 15503794375)) (node (lf 15503777959) (lf 1153035862943596552) (lf 15503777959) (lf 15503777959))) (node (node (lf 711647915559436422) (lf 3441009) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 132503030833297) (lf 9150422813661565763608) (lf 132503030833297) (lf 132503030833297)) (node (lf 1712209) (lf 1004399483859370004) (lf 1712209) (lf 1712209)) (node (lf 7449927727) (lf 17181261866) (lf 7449927727) (lf 7449927727))) (node (node (lf 101715094462601) (lf 10940039198) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339772715033) (lf 1080956277062221864) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023575) (lf 122606955495466) (lf 2023575) (lf 2023575)) (node (lf 16443547861) (lf 8560036937906308562980) (lf 16443547861) (lf 16443547861))) (node (node (lf 88859811120685952352403462) (lf 954873085252239432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592287) (lf 927851479636181038) (lf 4362592287) (lf 4362592287)) (node (lf 193520556802136) (lf 1062972120760156228) (lf 193520556802136) (lf 193520556802136)) (node (lf 3514795) (lf 8781505956480817807402) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 1071953475719888944) (lf 1204357)) (node (lf 31339370061861) (lf 1117015865977405536) (lf 31339370061861) (lf 31339370061861)) (node (lf 105015844192414) (lf 105565330604086) (lf 105015844192414) (lf 105015844192414)) (node (lf 1925351) (lf 97865662087176) (lf 1925351) (lf 1925351))) (node (node (lf 110511187435657) (lf 3457359) (lf 1153055660595642472) (lf 110511187435657)) (node (lf 11879686309) (lf 1117002668415320136) (lf 11879686309) (lf 11879686309)) (node (lf 128106595147913) (lf 131955623329876) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108474212521) (lf 96766955749396) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 136349643374616) (lf 12550824083) (lf 12550824083)) (node (lf 132505178546321) (lf 14966833214) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129454063665) (lf 12348522552) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12550627467) (lf 107215269134382) (lf 12550627467) (lf 12550627467)) (node (lf 12953526441) (lf 11274911784) (lf 12953526441) (lf 12953526441)) (node (lf 16711885001) (lf 1062972119417978928) (lf 16711885001) (lf 16711885001)) (node (lf 141303956283625) (lf 936838887815741476) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 4630585349) (lf 3195179) (lf 1062947375842558002) (lf 4630585349)) (node (lf 101716168335497) (lf 1116976280136253464) (lf 101716168335497) (lf 101716168335497)) (node (lf 140750441922744) (lf 1008908577555447866) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315693637) (lf 8707601867903835865096) (lf 7315693637) (lf 7315693637))) (node (node (lf 1663115) (lf 3490139) (lf 1663115) (lf 1663115)) (node (lf 61026049810471) (lf 16644178040) (lf 61026049810471) (lf 61026049810471)) (node (lf 15772278987) (lf 122604673794056) (lf 15772278987) (lf 15772278987)) (node (lf 16846266603) (lf 114360215797796) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268876933) (lf 13087408204) (lf 10268876933) (lf 10268876933)) (node (lf 134152365310100) (lf 1080950779504082974) (lf 134152365310100) (lf 134152365310100)) (node (lf 102762974726248130400632852) (lf 116009483075620) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419347121) (lf 107764890763326) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 8191210140077751713934) (lf 1597486) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 67624059232299) (lf 105564659515436) (lf 67624059232299) (lf 67624059232299)) (node (lf 1810643) (lf 116010825252920) (lf 1810643) (lf 1810643)) (node (lf 16846250171) (lf 1153051257985663012) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2617319431) (lf 3506487) (lf 1044942872669356092) (lf 2617319431)) (node (lf 32438747504683) (lf 92368641032232) (lf 32438747504683) (lf 32438747504683)) (node (lf 97926681115941660810297348) (lf 116561118134336) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 882780298319200264) (lf 7449944167) (lf 7449944167))) (node (node (lf 43432789794827) (lf 3228009) (lf 43432789794827) (lf 43432789794827)) (node (lf 62126769446957) (lf 9150341748868272947224) (lf 62126769446957) (lf 62126769446957)) (node (lf 12322920481182758551566) (lf 1004403881503293454) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 131957302051044) (lf 17181229094) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10671546503) (lf 13087473688) (lf 10671546503) (lf 10671546503)) (node (lf 105015642841255) (lf 10603823134) (lf 105015642841255) (lf 105015642841255)) (node (lf 1827033) (lf 122606687060006) (lf 1827033) (lf 1827033)) (node (lf 16577880243) (lf 134155988795496) (lf 16577880243) (lf 16577880243))) (node (node (lf 11342749829) (lf 13087752250) (lf 11342749829) (lf 11342749829)) (node (lf 173726931304492) (lf 864793387331960878) (lf 173726931304492) (lf 173726931304492)) (node (lf 6510321749) (lf 130856044576828) (lf 6510321749) (lf 6510321749)) (node (lf 1157561459784024256) (lf 8707655929791062081578) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 40133852209157) (lf 3227973) (lf 1153051259730493502) (lf 40133852209157)) (node (lf 33538393350187) (lf 900819990696493110) (lf 33538393350187) (lf 33538393350187)) (node (lf 1646665) (lf 131954818023496) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 93468018163726) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 927828394321764486) (lf 3195253) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 132504104607889) (lf 7822284261949826400280) (lf 132504104607889) (lf 132504104607889)) (node (lf 53331750412361) (lf 1044957719029415956) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192058063) (lf 104465416306736) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 972878684850667668) (lf 107213658374184) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 66524816023593) (lf 7084369471799921393704) (lf 66524816023593) (lf 66524816023593)) (node (lf 5973385289) (lf 1044957720505810986) (lf 5973385289) (lf 5973385289)) (node (lf 974963) (lf 7674611236765148987428) (lf 974963) (lf 974963))) (node (node (lf 819747502366670982) (lf 13423108168) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 34638576082975) (lf 123151745384494) (lf 34638576082975) (lf 34638576082975)) (node (lf 1013431976714764496) (lf 1062977069569114216) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260681) (lf 8707800044979138199594) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 8560172052492199690288) (lf 1204359)) (node (lf 57728185999397) (lf 15033983072) (lf 57728185999397) (lf 57728185999397)) (node (lf 35738356228145) (lf 113261912113206) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990891) (lf 107761266884616) (lf 1990891) (lf 1990891))) (node (node (lf 7379382255801213173892) (lf 3375445) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1062946280693907620) (lf 131951059927116) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128107668971721) (lf 136355548954736) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835670185) (lf 129752305074196) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1220629) (lf 3506559) (lf 1220629) (lf 1220629)) (node (lf 12416606373) (lf 7379454321087469649950) (lf 12416606373) (lf 12416606373)) (node (lf 1080987069898670224) (lf 15839518828) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 141303419363565) (lf 127555697705016) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1302559) (lf 13086851118) (lf 1302559) (lf 1302559)) (node (lf 16711622825) (lf 123156577386536) (lf 16711622825) (lf 16711622825)) (node (lf 761939) (lf 140752455073840) (lf 761939) (lf 761939)) (node (lf 141303956054201) (lf 140748494700580) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1122437) (lf 3391789) (lf 1153025970560024632) (lf 1122437)) (node (lf 128104984289445) (lf 819742003264143390) (lf 128104984289445) (lf 128104984289445)) (node (lf 1597507) (lf 116560715481146) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 6494019600652427411464) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476885643) (lf 3440993) (lf 11476885643) (lf 11476885643)) (node (lf 34637770711055) (lf 7084261376612771282968) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928820162635) (lf 1062965519663857672) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943819) (lf 93469628776486) (lf 16040943819) (lf 16040943819))) (node (node (lf 1745045) (lf 1335440) (lf 1745045) (lf 1745045)) (node (lf 31339772796967) (lf 7822239229252087496734) (lf 31339772796967) (lf 31339772796967)) (node (lf 9002984002601856041108) (lf 1044957720103157796) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132506789224625) (lf 130854635290686) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 352291) (lf 100066497495094) (lf 352291) (lf 352291)) (node (lf 105015911276715) (lf 116559775957036) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827027) (lf 1062965522885083192) (lf 1827027) (lf 1827027)) (node (lf 210014909087806) (lf 792724797909237798) (lf 210014909087806) (lf 210014909087806)))) (node (node (node (lf 4765048839) (lf 3391803) (lf 1062963868517138492) (lf 4765048839)) (node (lf 90068884478223274941366282) (lf 1080956279210246184) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1026930679425286276) (lf 136352327729216) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6912794663) (lf 1071931485487333384) (lf 6912794663) (lf 6912794663))) (node (node (lf 9961593105863866925062) (lf 3178861) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11216124826914795126824) (lf 83567984361496) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 131405666967695) (lf 1004410478573158414) (lf 131405666967695) (lf 131405666967695)) (node (lf 130307833233580) (lf 11408998442) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1253401) (lf 878301993499017246) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 131951999451166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728711) (lf 1044957720237375526) (lf 1728711) (lf 1728711)) (node (lf 66528306045013) (lf 17181802604) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 8412490009117514285188) (lf 1008911880586788928) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356244527) (lf 1080966172666970158) (lf 35738356244527) (lf 35738356244527)) (node (lf 1843421) (lf 17181696060) (lf 1843421) (lf 1843421)) (node (lf 3227907) (lf 855777391849996330) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79791760605869319544422404) (lf 3293511) (lf 8707908145663846449220) (lf 79791760605869319544422404)) (node (lf 59927477723179) (lf 1008908580776837178) (lf 59927477723179) (lf 59927477723179)) (node (lf 57729796874309) (lf 13825065036) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487820840) (lf 107761669537806) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 14026940559) (lf 3252619) (lf 14026940559) (lf 14026940559)) (node (lf 1080969475564863632) (lf 8265042148516679974936) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 62127843418185) (lf 14966636582) (lf 62127843418185) (lf 62127843418185)) (node (lf 131957436235982) (lf 129754184122416) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1269787) (lf 1080971124227833896) (lf 1269787) (lf 1269787)) (node (lf 11511308769138242404392) (lf 7379535391378320605224) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 8120967257) (lf 140752455024682) (lf 8120967257) (lf 8120967257)) (node (lf 16712130803) (lf 6789194542823244169252) (lf 16712130803) (lf 16712130803))) (node (node (lf 1035927981061849222) (lf 123158389325900) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4228309039) (lf 1008919572671741998) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 140753059438696) (lf 843877) (lf 843877)) (node (lf 3293455) (lf 8781713122063677227050) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 155653) (lf 3408153) (lf 8560118009296671146032) (lf 155653)) (node (lf 57727112241189) (lf 1008919579315667022) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691372703) (lf 15033172014) (lf 106115691372703) (lf 106115691372703)) (node (lf 942187) (lf 140753327874156) (lf 942187) (lf 942187))) (node (node (lf 110510650499207) (lf 3375437) (lf 1153049061915164752) (lf 110510650499207)) (node (lf 11068532859376786292772) (lf 1008911879311720512) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 99135164195684672269221896) (lf 16643981388) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789404873) (lf 8560027918612425900046) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14026940553) (lf 3473785) (lf 14026940553) (lf 14026940553)) (node (lf 11289668611578869858322) (lf 113259898847256) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 132505178595529) (lf 14966734898) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946225) (lf 11945869362) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1269907) (lf 927848737165393964) (lf 1269907) (lf 1269907)) (node (lf 16711622839) (lf 9150422822457658785832) (lf 16711622839) (lf 16711622839)) (node (lf 15101272277) (lf 116010288382000) (lf 15101272277) (lf 15101272277)) (node (lf 2039929) (lf 8707655926492527198244) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597579) (lf 3162407) (lf 1153035865627951152) (lf 1597579)) (node (lf 57728185999369) (lf 711652313672171544) (lf 57728185999369) (lf 57728185999369)) (node (lf 1441187619047669808) (lf 864793388137316410) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8929278100447367282850) (lf 17180983304) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1138699) (lf 3359063) (lf 1138699) (lf 1138699)) (node (lf 26941189316623) (lf 1117005966950203470) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560226109437932765320) (lf 1004393985495842824) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150666052579047833768) (lf 91270471270436) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10268876947) (lf 107212988088350) (lf 10268876947) (lf 10268876947)) (node (lf 12416491669) (lf 94568603549726) (lf 12416491669) (lf 12416491669)) (node (lf 1728707) (lf 2097375) (lf 1728707) (lf 1728707)) (node (lf 141303419363537) (lf 13153894460) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10551816850382935736334) (lf 123156241842222) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 136901614182553) (lf 927836086473179180) (lf 136901614182553) (lf 136901614182553)) (node (lf 1007699) (lf 950367285460631602) (lf 1007699) (lf 1007699)) (node (lf 9445854497302006923448) (lf 8560226089090658467876) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1351813) (lf 3195187) (lf 8707908139066776682552) (lf 1351813)) (node (lf 128105521160329) (lf 1116979578671136798) (lf 128105521160329) (lf 128105521160329)) (node (lf 1663171) (lf 109964048269376) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 8707628889501600137224) (lf 16443613413) (lf 16443613413))) (node (node (lf 1187973) (lf 3162467) (lf 1187973) (lf 1187973)) (node (lf 35737416622125) (lf 6862945483724127797272) (lf 35737416622125) (lf 35737416622125)) (node (lf 12249124504285802504266) (lf 14966439950) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1941613) (lf 104464745218086) (lf 1941613) (lf 1941613))) (node (node (lf 3691241495) (lf 878307490654584856) (lf 3691241495) (lf 3691241495)) (node (lf 93696104730989123407855638) (lf 102265185058846) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 974931) (lf 140752454975524) (lf 974931) (lf 974931)) (node (lf 9445818464107209818288) (lf 17181474884) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1466531) (lf 13087719478) (lf 1466531) (lf 1466531)) (node (lf 1126004372998078634) (lf 864791188308672558) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056403) (lf 122608700391484) (lf 2056403) (lf 2056403)) (node (lf 141303956119745) (lf 8781505954281794551846) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 10134610055) (lf 3350935) (lf 1071986461069115452) (lf 10134610055)) (node (lf 837764100167843978) (lf 102264245534766) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6912860231) (lf 8265069196502723313736) (lf 6912860231) (lf 6912860231)) (node (lf 16040911047) (lf 8707745983091911983112) (lf 16040911047) (lf 16040911047))) (node (node (lf 113810124972175) (lf 3285391) (lf 113810124972175) (lf 113810124972175)) (node (lf 132503030833321) (lf 9150404799263056248856) (lf 132503030833321) (lf 132503030833321)) (node (lf 8781650092566125297806) (lf 140752454795278) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856700463) (lf 129753781469226) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 84628054252196339615170568) (lf 1008913529518686238) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35737953558569) (lf 864783491727212584) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826967) (lf 140752454991910) (lf 1826967) (lf 1826967)) (node (lf 16443662549) (lf 6789149506826970382372) (lf 16443662549) (lf 16443662549))) (node (node (lf 88859811120685952419553314) (lf 13087801408) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362592311) (lf 1116998268757737518) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 1099000917376532542) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 1071950177185005610) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359007) (lf 936845484885508144) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 1117009268907638868) (lf 31338833174537) (lf 31338833174537)) (node (lf 864796144299327646) (lf 7379535399074901999670) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1990885) (lf 91268592222216) (lf 1990885) (lf 1990885))) (node (node (lf 92918464454789) (lf 3359055) (lf 8781713156148537688168) (lf 92918464454789)) (node (lf 11611234469) (lf 954873081829687368) (lf 11611234469) (lf 11611234469)) (node (lf 128106595147973) (lf 136353267253326) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789388489) (lf 8781505941087655018510) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3422724115) (lf 3219847) (lf 3422724115) (lf 3422724115)) (node (lf 12550856883) (lf 9150593950447406153752) (lf 12550856883) (lf 12550856883)) (node (lf 132505178595473) (lf 1728572) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129722695761) (lf 129754318340146) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671579275) (lf 107214597963822) (lf 10671579275) (lf 10671579275)) (node (lf 101717107875993) (lf 105564391079976) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101272265) (lf 1004410480854859824) (lf 15101272265) (lf 15101272265)) (node (lf 13872496543862660726840) (lf 8560118002699601379364) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1089541) (lf 3309863) (lf 8781713125362212110384) (lf 1089541)) (node (lf 101716705222823) (lf 864774701003046936) (lf 101716705222823) (lf 101716705222823)) (node (lf 141300197695665) (lf 8265042167208377647162) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047258181) (lf 738665109706276872) (lf 7047258181) (lf 7047258181))) (node (node (lf 1171595) (lf 3490135) (lf 1171595) (lf 1171595)) (node (lf 61026184060943) (lf 1117015862554853472) (lf 61026184060943) (lf 61026184060943)) (node (lf 1663051) (lf 1004400582565707784) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 11006345252) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268876933) (lf 107214598701110) (lf 10268876933) (lf 10268876933)) (node (lf 101167016476820) (lf 900806791724908574) (lf 101167016476820) (lf 101167016476820)) (node (lf 64327135043605) (lf 1004399484933111844) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856721) (lf 15972810812) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 999903581552459926) (lf 136350381572142) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 34638710399019) (lf 11543101484) (lf 34638710399019) (lf 34638710399019)) (node (lf 1007643) (lf 1044957721042681906) (lf 1007643) (lf 1007643)) (node (lf 1007723) (lf 8781695104366632828964) (lf 1007723) (lf 1007723)))) (node (node (node (lf 13221798021) (lf 3326259) (lf 1062953972912341052) (lf 13221798021)) (node (lf 8560118009301034123400) (lf 837761899331797032) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 55531042086981) (lf 8265069192104676802624) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547813) (lf 8560081958509419560968) (lf 16443547813) (lf 16443547813))) (node (node (lf 94567664795780) (lf 3342691) (lf 94567664795780) (lf 94567664795780)) (node (lf 62126769446959) (lf 7822176175558769311768) (lf 62126769446959) (lf 62126769446959)) (node (lf 61028197523471) (lf 950356287928270862) (lf 61028197523471) (lf 61028197523471)) (node (lf 110016382146554406048989228) (lf 129753513033766) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12282175639) (lf 10200834072) (lf 12282175639) (lf 12282175639)) (node (lf 105015777091751) (lf 105563719991326) (lf 105015777091751) (lf 105015777091751)) (node (lf 974871) (lf 1004400584578973734) (lf 974871) (lf 974871)) (node (lf 7852679219) (lf 17181573200) (lf 7852679219) (lf 7852679219))) (node (node (lf 88255274378863047984037892) (lf 12482723875) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738222026797) (lf 1008906378532012078) (lf 35738222026797) (lf 35738222026797)) (node (lf 2056347) (lf 127558314950716) (lf 2056347) (lf 2056347)) (node (lf 141303889002688) (lf 7010555475006696325162) (lf 141303889002688) (lf 141303889002688)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 8560172060188781084734) (lf 13356032135)) (node (lf 1053944578863022218) (lf 136349106503726) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13490512007) (lf 116561655005256) (lf 13490512007) (lf 13490512007)) (node (lf 9076870068535266164902) (lf 8707908112678497615880) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7600770206283894702214) (lf 3457393) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 106114751733905) (lf 102264782405656) (lf 106114751733905) (lf 106114751733905)) (node (lf 44535523156041) (lf 116008409333780) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449731119) (lf 97868346441776) (lf 7449731119) (lf 7449731119))) (node (node (lf 119307280490633) (lf 10603749406) (lf 119307280490633) (lf 119307280490633)) (node (lf 66524279136297) (lf 1116985074618056744) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798002143725928598) (lf 1004407181917274154) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1117027414004498644) (lf 6494019616045590200356) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 100616656707719) (lf 1008916280780783688) (lf 100616656707719) (lf 100616656707719)) (node (lf 34638576148527) (lf 1008916274136809518) (lf 34638576148527) (lf 34638576148527)) (node (lf 193520556802128) (lf 1099000917779185732) (lf 193520556802128) (lf 193520556802128)) (node (lf 3547567) (lf 7674728333653995716650) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 140749300006960) (lf 1335429)) (node (lf 26940786647049) (lf 15033172003) (lf 26940786647049) (lf 26940786647049)) (node (lf 1581121) (lf 900819986133090358) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 101164197019656) (lf 1990887) (lf 1990887))) (node (node (lf 110512261177481) (lf 3490127) (lf 1153052362329145452) (lf 110512261177481)) (node (lf 130304007577765) (lf 13422952520) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035269) (lf 136353669906516) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803273) (lf 9932603412) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12013707411) (lf 3408255) (lf 12013707411) (lf 12013707411)) (node (lf 16308986035) (lf 756691601904173086) (lf 16308986035) (lf 16308986035)) (node (lf 132506252353681) (lf 14966980688) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488242360368) (lf 104465953177656) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1269909) (lf 109962102112302) (lf 1269909) (lf 1269909)) (node (lf 12953526425) (lf 8265069178910537269288) (lf 12953526425) (lf 12953526425)) (node (lf 14564270233) (lf 1071972721602969648) (lf 14564270233) (lf 14564270233)) (node (lf 141303956283577) (lf 1044925280483246116) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 2483200005) (lf 3244331) (lf 8707718984583891894322) (lf 2483200005)) (node (lf 128104447402121) (lf 10201727000) (lf 128104447402121) (lf 128104447402121)) (node (lf 140750441922736) (lf 12482871354) (lf 140750441922736) (lf 140750441922736)) (node (lf 7315693605) (lf 6494001586253917896712) (lf 7315693605) (lf 7315693605))) (node (node (lf 10403045515) (lf 3318163) (lf 10403045515) (lf 10403045515)) (node (lf 34637770743823) (lf 6198817661073102192664) (lf 34637770743823) (lf 34637770743823)) (node (lf 13893197963) (lf 1004407179635572744) (lf 13893197963) (lf 13893197963)) (node (lf 15906726091) (lf 127554355527716) (lf 15906726091) (lf 15906726091))) (node (node (lf 14295441557) (lf 123158389719136) (lf 14295441557) (lf 14295441557)) (node (lf 134152767963284) (lf 10603577374) (lf 134152767963284) (lf 134152767963284)) (node (lf 134704470204565) (lf 122606552842276) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057660081) (lf 114361960628286) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1335331) (lf 878304194132918326) (lf 1335331) (lf 1335331)) (node (lf 34638576115755) (lf 109962706092076) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810635) (lf 122607895019576) (lf 1810635) (lf 1810635)) (node (lf 138004951548090) (lf 6494019617145101828134) (lf 138004951548090) (lf 138004951548090)))) (node (node (node (lf 4764803079) (lf 3522871) (lf 1071964470836232252) (lf 4764803079)) (node (lf 58827831877675) (lf 927833891879370792) (lf 58827831877675) (lf 58827831877675)) (node (lf 117111478853765) (lf 9150593972437638709312) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274567) (lf 936823494652952584) (lf 7047274567) (lf 7047274567))) (node (node (lf 25840603750407) (lf 3260777) (lf 25840603750407) (lf 25840603750407)) (node (lf 62126769446953) (lf 92369177608216) (lf 62126769446953) (lf 62126769446953)) (node (lf 12322920481182758518798) (lf 116008006680590) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1080994218402152620) (lf 96768432144426) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12282224791) (lf 878296495940796446) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841239) (lf 113260301500446) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777863) (lf 1004407181648838694) (lf 1777863) (lf 1777863)) (node (lf 9224480056519836713138) (lf 17181769832) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15369314469) (lf 900827140743299136) (lf 15369314469) (lf 15369314469)) (node (lf 173727132655660) (lf 900822184887795758) (lf 173727132655660) (lf 173727132655660)) (node (lf 6510321741) (lf 130856849883196) (lf 6510321741) (lf 6510321741)) (node (lf 3162371) (lf 1153018273038991402) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40134926082057) (lf 3260741) (lf 8560226106682844512324) (lf 40134926082057)) (node (lf 59926672416811) (lf 1116992772810670134) (lf 59926672416811) (lf 59926672416811)) (node (lf 40136939708425) (lf 136352864600136) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642281) (lf 96766553096206) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 927828394254614662) (lf 3228021) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 864788446778294416) (lf 9150449835259330035736) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 62127843434569) (lf 1062965520469164052) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080995317913796814) (lf 107763951239216) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 7969822186296669536392) (lf 900827139132686376) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 66524816023577) (lf 7822239234749645635624) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120901717) (lf 1062972119015325738) (lf 8120901717) (lf 8120901717)) (node (lf 7986896951) (lf 8560054952304818077732) (lf 7986896951) (lf 7986896951))) (node (node (lf 1035927981128999074) (lf 13423370312) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 4228341807) (lf 131948912148526) (lf 4228341807) (lf 4228341807)) (node (lf 1153045214564942040) (lf 1062977070374420584) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293449) (lf 1153035865225297962) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335431) (lf 3227941) (lf 1153029268558086192) (lf 1335431)) (node (lf 57727112224777) (lf 1117024662070427760) (lf 57727112224777) (lf 57727112224777)) (node (lf 35738222010417) (lf 116560447045686) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925315) (lf 114358336749576) (lf 1925315) (lf 1925315))) (node (node (lf 7379454313395251101828) (lf 3391829) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26941189349415) (lf 136349106503756) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311039013001) (lf 1004380791356112904) (lf 119311039013001) (lf 119311039013001)) (node (lf 9150666052579048063176) (lf 17181081620) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 46730922074131) (lf 3539327) (lf 46730922074131) (lf 46730922074131)) (node (lf 12416606357) (lf 92369580261406) (lf 12416606357) (lf 12416606357)) (node (lf 8855446076609906933904) (lf 15973638254) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507192107217) (lf 129754720993336) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1288046537603203086) (lf 113260637044782) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 16711622809) (lf 131952670539816) (lf 16711622809) (lf 16711622809)) (node (lf 761931) (lf 950360688390766642) (lf 761931) (lf 761931)) (node (lf 136904835801273) (lf 8707718976887310499876) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 10000343173) (lf 3178801) (lf 7674728341350577111096) (lf 10000343173)) (node (lf 128105521160357) (lf 837756401773658142) (lf 128105521160357) (lf 128105521160357)) (node (lf 565315) (lf 123157785346106) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 765686707470549000) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624500363) (lf 3473761) (lf 13624500363) (lf 13624500363)) (node (lf 61027123585063) (lf 7379409281792660979736) (lf 61027123585063) (lf 61027123585063)) (node (lf 59928820162629) (lf 1062972116733624328) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 96768163708966) (lf 16040943787) (lf 16040943787))) (node (node (lf 1237015) (lf 1597584) (lf 1237015) (lf 1237015)) (node (lf 34638441930791) (lf 100066161770526) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002017000365523092) (lf 1062965521542905892) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419117745) (lf 17181425726) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 417827) (lf 107214598144054) (lf 417827) (lf 417827)) (node (lf 138001528610995) (lf 123156845821996) (lf 138001528610995) (lf 138001528610995)) (node (lf 1827019) (lf 1071979319209607224) (lf 1827019) (lf 1827019)) (node (lf 210014640652350) (lf 8560081975002093977638) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 9597689991) (lf 3178813) (lf 1071971067906097212) (lf 9597689991)) (node (lf 90068884532266470469812234) (lf 1116985076229275688) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8412670170696942895236) (lf 927851479636213832) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 140746615652360) (lf 16040927463) (lf 16040927463))) (node (node (lf 87420906365067) (lf 3195245) (lf 87420906365067) (lf 87420906365067)) (node (lf 11216124835161333678120) (lf 1116976278525034520) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 131405532717199) (lf 1004417075643023374) (lf 131405532717199) (lf 131405532717199)) (node (lf 131957302001836) (lf 104465013653546) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 13745439023113) (lf 878307491057238046) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 136350046027806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023635) (lf 1062965521677123622) (lf 2023635) (lf 2023635)) (node (lf 1675405039932162148) (lf 17181818990) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1368103) (lf 1008913531800387648) (lf 1368103) (lf 1368103)) (node (lf 35738356244511) (lf 12482723886) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810645) (lf 1004410481794383934) (lf 1810645) (lf 1810645)) (node (lf 3252619) (lf 882798990016872490) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205152083657170950) (lf 3375433) (lf 1153049061109858372) (lf 9740205152083657170950)) (node (lf 33538393350181) (lf 1116994971833925690) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535120437257) (lf 14227767372) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807456308923179341512744) (lf 114358739402766) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 97316511015049) (lf 3375481) (lf 97316511015049) (lf 97316511015049)) (node (lf 1080969475564830864) (lf 9150485864056349065240) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 62128917192781) (lf 14161362986) (lf 62128917192781) (lf 62128917192781)) (node (lf 131407344877774) (lf 130853695766576) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 2080595987) (lf 11274616867) (lf 2080595987) (lf 2080595987)) (node (lf 11511308769138242289688) (lf 837761894768394280) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 6510288921) (lf 950357389721616432) (lf 6510288921) (lf 6510288921)) (node (lf 16712130791) (lf 792723698397610020) (lf 16712130791) (lf 16712130791))) (node (node (lf 1384489) (lf 131954482479180) (lf 1384489) (lf 1384489)) (node (lf 4228309023) (lf 1080977167783411758) (lf 4228309023) (lf 4228309023)) (node (lf 876645) (lf 1071986468652433516) (lf 876645) (lf 876645)) (node (lf 3178773) (lf 9003074050948594499626) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 90119) (lf 3424537) (lf 8707691961886615994416) (lf 90119)) (node (lf 31339370061863) (lf 13826023502) (lf 31339370061863) (lf 31339370061863)) (node (lf 105015911309471) (lf 16107044910) (lf 105015911309471) (lf 105015911309471)) (node (lf 106994141370981130044981282) (lf 140753462091886) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187370119) (lf 3391821) (lf 8781713142954398154832) (lf 110511187370119)) (node (lf 97318390292645) (lf 12886081600) (lf 97318390292645) (lf 97318390292645)) (node (lf 99135754527527676485877768) (lf 8855446074954330406990) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789404841) (lf 765690006005432334) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14027202705) (lf 3506553) (lf 14027202705) (lf 14027202705)) (node (lf 11289920815357227327522) (lf 8265096191712208519192) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 114912858284177) (lf 12348710968) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856913489) (lf 104465550524466) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1269899) (lf 1080971124496269356) (lf 1269899) (lf 1269899)) (node (lf 106115288719529) (lf 102265856147496) (lf 106115288719529) (lf 106115288719529)) (node (lf 14564368585) (lf 122607358148656) (lf 14564368585) (lf 14564368585)) (node (lf 66528306077753) (lf 1153018272636338212) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1335443) (lf 3211559) (lf 8707908134668730171440) (lf 1335443)) (node (lf 97318121824421) (lf 756688309945958424) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115691389105) (lf 7600923351756606799930) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 6125057697579801018376) (lf 1876069) (lf 1876069))) (node (node (lf 2885804043) (lf 3408215) (lf 2885804043) (lf 2885804043)) (node (lf 61026184060967) (lf 13825605710) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262138234951729288) (lf 1004396184519131144) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150666052578913616040) (lf 93469494558756) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10268876947) (lf 92369916657704) (lf 10268876947) (lf 10268876947)) (node (lf 16443187365) (lf 819741997224280094) (lf 16443187365) (lf 16443187365)) (node (lf 1990867) (lf 1004393987374891044) (lf 1990867) (lf 1990867)) (node (lf 141303419363505) (lf 13959299132) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 105014032031887) (lf 123158389325870) (lf 105014032031887) (lf 105014032031887)) (node (lf 9150449853405433495704) (lf 1008900880973807660) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 679963) (lf 1004410480989077554) (lf 679963) (lf 679963)) (node (lf 9445854496202495295672) (lf 8707800041680603316260) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1613957) (lf 3227955) (lf 9003074058645175894072) (lf 1613957)) (node (lf 6789194545579406164104) (lf 10604380190) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1613893) (lf 1008911876090331200) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 792708305234821128) (lf 15906676933) (lf 15906676933))) (node (node (lf 11611021445) (lf 3195235) (lf 11611021445) (lf 11611021445)) (node (lf 62125695688749) (lf 7084306412609045069848) (lf 62125695688749) (lf 62125695688749)) (node (lf 12249124504285802504260) (lf 1004392886386851854) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 59930564993069) (lf 107763280150566) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10268893331) (lf 900827138058944536) (lf 10268893331) (lf 10268893331)) (node (lf 93696104703966975552176150) (lf 7600923336363444011038) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 679959) (lf 1004396186532397094) (lf 679959) (lf 679959)) (node (lf 9445818464106941382832) (lf 127557308317776) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1351717) (lf 900827140340645946) (lf 1351717) (lf 1351717)) (node (lf 1126004372998078618) (lf 900819985864507438) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1728667) (lf 116012436029500) (lf 1728667) (lf 1728667)) (node (lf 141303419248833) (lf 7674728331454972461094) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 11208351879) (lf 3375425) (lf 140753326932028) (lf 11208351879)) (node (lf 1053944578930204834) (lf 105562780467246) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 98531217785703672605851654) (lf 8855365006862502707272) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 1153029265873731592) (lf 16040911015) (lf 16040911015))) (node (node (lf 113810124955787) (lf 3342703) (lf 113810124955787) (lf 113810124955787)) (node (lf 106114751766673) (lf 100065759117336) (lf 106114751766673) (lf 106114751766673)) (node (lf 8781650092566125265038) (lf 1004393986301149204) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449960527) (lf 130853293113386) (lf 7449960527) (lf 7449960527))) (node (node (lf 10330573028832560988168) (lf 1080971123556745246) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953558553) (lf 900812289283047464) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023623) (lf 1004399485335765034) (lf 2023623) (lf 2023623)) (node (lf 16712114405) (lf 747687702123823140) (lf 16712114405) (lf 16712114405))) (node (node (lf 88859811084653856798556166) (lf 109964249628744) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356146207) (lf 12885426222) (lf 35738356146207) (lf 35738356146207)) (node (lf 1585320401323098192) (lf 140752455188542) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3350935) (lf 140748897353770) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3408159) (lf 1044931877553012784) (lf 1106053)) (node (lf 57728185999399) (lf 14228676692) (lf 57728185999399) (lf 57728185999399)) (node (lf 105565935583390) (lf 102266795671606) (lf 105565935583390) (lf 105565935583390)) (node (lf 1876163) (lf 93467615510536) (lf 1876163) (lf 1876163))) (node (node (lf 92919001325701) (lf 3408207) (lf 1153051262549065832) (lf 92919001325701)) (node (lf 130303739125925) (lf 1008916277358231624) (lf 130303739125925) (lf 130303739125925)) (node (lf 110514274869385) (lf 9150593983432754987092) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388457) (lf 91269397528596) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3422740499) (lf 3416479) (lf 3422740499) (lf 3422740499)) (node (lf 12282388627) (lf 123155503644696) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353737) (lf 1826876) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722695729) (lf 130853829984306) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12550660251) (lf 102265520603182) (lf 12550660251) (lf 12550660251)) (node (lf 136901614297257) (lf 7600959370658021179432) (lf 136901614297257) (lf 136901614297257)) (node (lf 16711950553) (lf 1044957720908464176) (lf 16711950553) (lf 16711950553)) (node (lf 13872496542763149099064) (lf 855774093315112996) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1409359877) (lf 3326247) (lf 1153051258790969392) (lf 1409359877)) (node (lf 97318121824393) (lf 83572548010008) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115624272048) (lf 9150485882748046737466) (lf 106115624272048) (lf 106115624272048)) (node (lf 7047258149) (lf 7231862342004387381256) (lf 7047258149) (lf 7047258149))) (node (node (lf 1269899) (lf 3359067) (lf 1269899) (lf 1269899)) (node (lf 34637770743847) (lf 15033565280) (lf 34637770743847) (lf 34637770743847)) (node (lf 5302231115) (lf 1004403881100640264) (lf 5302231115) (lf 5302231115)) (node (lf 7449960491) (lf 104464611000356) (lf 7449960491) (lf 7449960491))) (node (node (lf 1253525) (lf 107215269789760) (lf 1253525) (lf 1253525)) (node (lf 134152768077988) (lf 927828389891784734) (lf 134152768077988) (lf 134152768077988)) (node (lf 102762974726248130400632900) (lf 1004400584444756004) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057856689) (lf 16375513148) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 999903581552459918) (lf 136352529055790) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 33539064487979) (lf 100067101294636) (lf 33539064487979) (lf 33539064487979)) (node (lf 12765696388744587329562) (lf 1062965522482430002) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 1007675) (lf 1153049058962374692) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1105927) (lf 3359031) (lf 140750239547452) (lf 1105927)) (node (lf 8560118009301034107016) (lf 864783497096069160) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 55531042021381) (lf 9150512907644345892928) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369543845) (lf 8707655911099364409352) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171471) (lf 3178857) (lf 1171471) (lf 1171471)) (node (lf 35737416605737) (lf 8264898033328603856920) (lf 35737416605737) (lf 35737416605737)) (node (lf 12322920481182758551622) (lf 1004399483456716814) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 132507057873069) (lf 130853024677926) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671546515) (lf 10939990040) (lf 10671546515) (lf 10671546515)) (node (lf 135802505339063) (lf 7822320294045380313118) (lf 135802505339063) (lf 135802505339063)) (node (lf 12618104419557378146326) (lf 1004403883113906214) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 8255332403) (lf 129757942218856) (lf 8255332403) (lf 8255332403))) (node (node (lf 10773348921001831055364) (lf 12483584058) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1423172670715281452) (lf 1116992771199516718) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 9224371956932425629850) (lf 129756532932668) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141303352131776) (lf 7674638261661448142890) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 1153029269497610302) (lf 7305658333200028598407)) (node (lf 1417261) (lf 1179694) (lf 1417261) (lf 1417261)) (node (lf 15503843527) (lf 8855446071655795523656) (lf 15503843527) (lf 15503843527)) (node (lf 1908841) (lf 1153049057083326472) (lf 1908841) (lf 1908841))) (node (node (lf 927820697673220230) (lf 3482023) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 132504104607913) (lf 864774696439644184) (lf 132504104607913) (lf 132504104607913)) (node (lf 53331750412365) (lf 1004407180440879124) (lf 53331750412365) (lf 53331750412365)) (node (lf 110620845065368920025317422) (lf 101166881374256) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 828746454143238280) (lf 13087522846) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 66524279136281) (lf 11274666024) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777753) (lf 1004410480452206634) (lf 1777753) (lf 1777753)) (node (lf 991351) (lf 765702100633337892) (lf 991351) (lf 991351))) (node (node (lf 127005875314855) (lf 1080973874818842696) (lf 127005875314855) (lf 127005875314855)) (node (lf 34638576148511) (lf 1080973869248479278) (lf 34638576148511) (lf 34638576148511)) (node (lf 193520556769360) (lf 1062972121565462608) (lf 193520556769360) (lf 193520556769360)) (node (lf 3178761) (lf 8560172049193664806954) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 8707718983484380266544) (lf 1597573)) (node (lf 57727649128485) (lf 15033720928) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738356260921) (lf 109963377180726) (lf 35738356260921) (lf 35738356260921)) (node (lf 1892547) (lf 9127297032) (lf 1892547) (lf 1892547))) (node (node (lf 110512261243017) (lf 3539279) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906250925) (lf 113259361976396) (lf 15906250925) (lf 15906250925)) (node (lf 114912455598217) (lf 131956428636256) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803241) (lf 104463537258516) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 12013723795) (lf 3441023) (lf 12013723795) (lf 12013723795)) (node (lf 102816619585683) (lf 6715371534432717832222) (lf 102816619585683) (lf 102816619585683)) (node (lf 1080987069898670280) (lf 15571083368) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 13577312604388730732592) (lf 107764488110136) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1810581) (lf 109964249595950) (lf 1810581) (lf 1810581)) (node (lf 16711688377) (lf 9150539916047970631720) (lf 16711688377) (lf 16711688377)) (node (lf 16711884953) (lf 1071979318672736304) (lf 16711884953) (lf 16711884953)) (node (lf 141303956185305) (lf 1062939679261163556) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 4630683653) (lf 3260715) (lf 1153035865762168882) (lf 4630683653)) (node (lf 101716705222821) (lf 756691608480841758) (lf 101716705222821) (lf 101716705222821)) (node (lf 1153027620231119024) (lf 113262180548666) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852564549) (lf 747672308961034248) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476787339) (lf 3375457) (lf 11476787339) (lf 11476787339)) (node (lf 61027123585067) (lf 711652307095502872) (lf 61027123585067) (lf 61027123585067)) (node (lf 1053955576127045770) (lf 1004417075240370184) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906726059) (lf 129753378816036) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220741) (lf 131954482741360) (lf 1220741) (lf 1220741)) (node (lf 1499191) (lf 6863008537417445982238) (lf 1499191) (lf 1499191)) (node (lf 8117540287063797563540) (lf 1004407181514620964) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419314385) (lf 127556100358206) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 303139) (lf 878307492667850806) (lf 303139) (lf 303139)) (node (lf 32439015923739) (lf 11543347244) (lf 32439015923739) (lf 32439015923739)) (node (lf 2056413) (lf 1004407182856798264) (lf 2056413) (lf 2056413)) (node (lf 210014909153390) (lf 765703200144965670) (lf 210014909153390) (lf 210014909153390)))) (node (node (node (lf 2617368583) (lf 3178809) (lf 140750642249788) (lf 2617368583)) (node (lf 90067113590792198824411146) (lf 954855489643642920) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1026937276696404162) (lf 123158187999296) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047274535) (lf 1044909887320457224) (lf 7047274535) (lf 7047274535))) (node (node (lf 43432789794823) (lf 3309929) (lf 43432789794823) (lf 43432789794823)) (node (lf 11215908654132681343016) (lf 94568200896536) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12322920480632667160590) (lf 122605076447246) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1080994218402152620) (lf 97867943788586) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12282159239) (lf 107212987285534) (lf 12282159239) (lf 12282159239)) (node (lf 135802505322675) (lf 116558836432926) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023641) (lf 1004410480183771174) (lf 2023641) (lf 2023641)) (node (lf 2007157) (lf 130857722298476) (lf 2007157) (lf 2007157))) (node (node (lf 11611185285) (lf 107215269232704) (lf 11611185285) (lf 11611185285)) (node (lf 1564735) (lf 927843783054671918) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 134154579509308) (lf 6241820749) (lf 6241820749)) (node (lf 3187075) (lf 8707664936990316838954) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740061028098481635332) (lf 3293509) (lf 8707800059272789360708) (lf 9740061028098481635332)) (node (lf 33538124898341) (lf 12214992950) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729796874311) (lf 1008919572671742028) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129453998121) (lf 9529950222) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9731956873) (lf 3277173) (lf 9731956873) (lf 9731956873)) (node (lf 1080969475564863656) (lf 105563317338136) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 62128917192783) (lf 1062972117538930708) (lf 62128917192783) (lf 62128917192783)) (node (lf 131957436268774) (lf 114361021104176) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 972878684850667656) (lf 107213658619944) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 66524279021593) (lf 9150404808059149271080) (lf 66524279021593) (lf 66524279021593)) (node (lf 5973385241) (lf 1071979318270083114) (lf 5973385241) (lf 5973385241)) (node (lf 974903) (lf 8707628904894762926116) (lf 974903) (lf 974903))) (node (node (lf 1035920284480454790) (lf 113262784528460) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4228341791) (lf 136347495530542) (lf 4228341791) (lf 4228341791)) (node (lf 1153045214564942032) (lf 1071984269629177960) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326217) (lf 8707908131370195288106) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597575) (lf 3260709) (lf 8560226095687728234544) (lf 1597575)) (node (lf 31339370061833) (lf 16107462768) (lf 31339370061833) (lf 31339370061833)) (node (lf 11806208975238779568176) (lf 123157516910646) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925283) (lf 127552476479496) (lf 1925283) (lf 1925283))) (node (node (lf 7379454317793297612932) (lf 3424597) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941189349391) (lf 1179724) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107132035209) (lf 1004384089891045384) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150666052579048063144) (lf 8560081965106489327636) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 46730922074117) (lf 107213658325027) (lf 46730922074117) (lf 46730922074117)) (node (lf 12013838485) (lf 774706000413687838) (lf 12013838485) (lf 12013838485)) (node (lf 1080987069898621072) (lf 15973736558) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132507192107185) (lf 130854232637496) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1288063580369010710) (lf 113262784528430) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 106115288604825) (lf 136350717116456) (lf 106115288604825) (lf 106115288604825)) (node (lf 1007709) (lf 1004403883919212594) (lf 1007709) (lf 1007709)) (node (lf 9445854497302812360888) (lf 8781505953182282924068) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 11074084997) (lf 3211569) (lf 8560172056890246201400) (lf 11074084997)) (node (lf 128104447385737) (lf 864777999537930270) (lf 128104447385737) (lf 128104447385737)) (node (lf 581699) (lf 131953878499386) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 7231889363602151653384) (lf 16443580645) (lf 16443580645))) (node (node (lf 1187979) (lf 3490145) (lf 1187979) (lf 1187979)) (node (lf 61026049777679) (lf 86871619387416) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947140) (lf 1071979315988381704) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846250155) (lf 97867675353126) (lf 16846250155) (lf 16846250155))) (node (node (lf 2080579607) (lf 878288798956634136) (lf 2080579607) (lf 2080579607)) (node (lf 34638307680295) (lf 7084387480700872769566) (lf 34638307680295) (lf 34638307680295)) (node (lf 729159) (lf 1062972118612672548) (lf 729159) (lf 729159)) (node (lf 9445818464107210014928) (lf 114362363281476) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1351843) (lf 1008913531129298998) (lf 1351843) (lf 1351843)) (node (lf 105015911211163) (lf 131952938975276) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056415) (lf 140752455139384) (lf 2056415) (lf 2056415)) (node (lf 1720442135784570942) (lf 8560118003799113007142) (lf 1720442135784570942) (lf 1720442135784570942)))) (node (node (node (lf 10134560903) (lf 3195197) (lf 140751447654460) (lf 10134560903)) (node (lf 90068884532267569981440010) (lf 11275468840) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1026937276495052932) (lf 1008916274136842312) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577798375) (lf 7231979435594699227144) (lf 16577798375) (lf 16577798375))) (node (node (lf 113809185431691) (lf 3244397) (lf 113809185431691) (lf 113809185431691)) (node (lf 11216124835161333661736) (lf 10200924184) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 131405532684431) (lf 1044957718626762766) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 107763548586026) (lf 1957999) (lf 1957999))) (node (node (lf 31337759285257) (lf 900827138461597726) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076626847213796245654) (lf 94569274638376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728663) (lf 1062972118746890278) (lf 1728663) (lf 1728663)) (node (lf 1675403390463279188) (lf 17181868148) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 30239724216359) (lf 1080971125838446656) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592315) (lf 105558217064494) (lf 4362592315) (lf 4362592315)) (node (lf 1843423) (lf 1044957721847988286) (lf 1843423) (lf 1843423)) (node (lf 3260675) (lf 936842186350624810) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9740205152083657170948) (lf 3408201) (lf 1153051260133146692) (lf 9740205152083657170948)) (node (lf 59926672416805) (lf 12483428410) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259970569) (lf 1080987063388209228) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751456828358694338600) (lf 129751902421006) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 114908697059465) (lf 3408249) (lf 114908697059465) (lf 114908697059465)) (node (lf 8855301943827363070096) (lf 109961363914776) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 62128917192777) (lf 14966669354) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 134152230699056) (lf 1974385) (lf 1974385))) (node (node (lf 2080595979) (lf 11275624488) (lf 2080595979) (lf 2080595979)) (node (lf 12953526455) (lf 7822257249148155150376) (lf 12953526455) (lf 12953526455)) (node (lf 8120901705) (lf 1004400585250062384) (lf 8120901705) (lf 8120901705)) (node (lf 16712130743) (lf 7010555471708161441828) (lf 16712130743) (lf 16712130743))) (node (node (lf 26940786663461) (lf 136352529055820) (lf 26940786663461) (lf 26940786663461)) (node (lf 4228243487) (lf 1117005965339246638) (lf 4228243487) (lf 4228243487)) (node (lf 942181) (lf 1099008065611399276) (lf 942181) (lf 942181)) (node (lf 3277077) (lf 1153051258388316202) (lf 3277077) (lf 3277077)))))))
set_option maxRecDepth 524288 in
private def p28332 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2464449c8ef1125479e1ca816ea3cb461c2f551e38a2a17da8f0c57f0ce61e328efc3ff233d4776200842ea32f060c8cb45e78af213fc2f351db8a4e173a8ecc6630d41475e84d802aa3ab1be468f516b8bbe45aa8e9c50d09cd474609b81daa39f04bc0b951cd8a9605828e4c5e3239146ee8dd909ea397158c2b591c9880642aa8d4c86710d6244c460880d117e46a40cf51c7a2e204fc8e2c8c3033e205e4378816a38703fc0bb51c1a30e179a428c90310a146fe45d877d9206201a3bdc77d0ef618928dec5db236946ee8579174a2a7454c0cf51b990ce21ac48988c1101a22fc0cf919b8b4217aa8b5c58f22d504b61f2812d2301453e8a7891091eb1d7443088fb11e946660c085e9116e244c09f83f32331462e8cd880ca16b42d40cf4815902a462c21151b781ca138a8dac5230a7146ce78a841d1de546c60388166a35f230445f50b5a16a058a8d6c13f22cd028e236856c8143028400780a2a3570d9c21251a98a8617aa8d3c7630ece18928d2c2cd0849468e18683c6a343165c0b9519f8dc61eea8cec177015a0174092519b922622da8ccc80d033d465e2f1840502aa06b28cac5eb116e464e489880d122245728c8c59722b11a9e0a986a6a31f063406e81aaa31b176c0cc517f900645fc0b1485590de21528c5c8c110d546260a3814b005545962ef858f22c9461e45b9185922624428c1c77f02aa0c341c2835ca3031ddc1f287b8a2ff046c0cc517d916e428a8bdc12f033145e621a8795085d45de0988198a2eb1ddc1fe87b8a2e7101c0aa90aaa2e315f42f5516f8f7204b6488891310ce1082092c12d024a00aa8b6c5df22d7176c2fa516988d212a28b3c3dd0302067a8b2c5db0f8a17d28b1c489113b22748b0c90f10fd227e481889ea2bf42fc851515da176067a8adc14902e545660a68172a2af230440a5155917e2304483515388424546406914f9226219a8a6c3e306d23c528a5c14921551b762ef86dc839b00e40e651498b0e177429b514786ea160c0b35145816243a28a1c079104b209448587ee8cd319ac334856ca2831af437b406d838219ac036513f8c3e184c03081f6a27b241c404c8c1101144ee31e869ea2231adc058829104d5079619e865903c902ee05d85ce903b444440e5139838a0d4c331823103e944de35782b9014e096a419c663046244222fdc057056206dc41981e70bf618040e5912d226920ce0db8825104e242c48688191066072c2fe913490c723944315135814e0ac412d51338e4e10ac17e51318efe44be2c9869b0f4507960db8201057a0792896d0f5103121de45a8876a25720a440c51298cae19fa893c28901620992892c28904d54476380911ca24711b40155121887a14b42294257853e029c12b50998d5e426288fc1b70c72072a88ec6ab0d95446e40e88fb10c20f3a12bc1b704e2095a863c5870ad901b603681f88f4f012c863479f8f3e155c3d348d391f6234a88cc6b10da920c60c9819100551f5e41887d710ba0f5288bc85d079d445630d86f68fab1f54006511380ce09a430981fa8fb31f64006511191f62182887c8f3121a234216ed10105b9210e48588429017059c3f6c7ed10151f963af81230fca23e222fc44108bd1f8647087e110c60f52886c65d0d3d442e43a88f791ca23da884c06703ed238e0f981f50032184c13647e78fce238a414c90b10491f763ee8828919b181c3f388cca20f1ab412c51058da6440e35986b50b9d4406412890b107943fe312802b03e21894015878102ae0d82879c227037e43fc0ed86090c1643ca87fc00f002207dc3098268a1fb1adc13450fb821a0c12424c7e1109143e60c483c6a1ef1104026864f08b52006220804d0c9e11723f2c7e5100143d64858830908b209c4868844895706f4107833b0956002418450f383ee006413450f18b0e43be2ee853890e723ec43950ed837e013432781da91bf237c875c8fb103943a635e82688dbb17642c285f28db31b6430586dca1cb06ec02b82b103cd03ce489880c81e303c400c80f295172a2c87284fb09da2a8a545d0e5152213c454550e786e60da41ba8ac295c30db41bb8ae0a1cb2a5c54d84f51511438e029865703cd43862a98551030e437e05e85cea1bb1d4431f876c920b199c35886fc91071dbc3c687eb884a240448188688fd3241448387e90fd6220c40484870a96059286dc90521b323bc44150d78bbe163428885f28d4f038485b46a58d4e182435250d58bbe148c2c2856ca1a7082c0ff8e30a1a3177c2c787c10be942de0c181aa9b1b178485b4d8b9b1a362c2b650cf8d7e09a2866c3cb21971ecc3d88624a193063401544ab8cae07a2252c4ab0aaa1292863c4410a6a192c22f50c58882193c09d845e8d731aec35c85cea18706140c3802aa18316540bb50bf91721a0e487889c8d031a0c2fd8680a17b12bc26048959236133c3f58894a17715343dc50b98bbe140c85bc46909cd1bee35e826c8df31bec30986f8a16b20344898802a1670e442cb8176a1631ee4857c8151182246a1e2c7810c4905e6132826903121afc36085ce82df05e42ac816e87870f142e683c2a15b18fc34e50ab831e06b2854c58306de1e2a853c3e3213d42961cc8174a14715c42e985eaa143060c0d6509f828a067a84ec57d0bcd426e05780b30b9d42660dd82b7075a096284bc1b70399) (q (ReplayFast.packedGroup 6 0xfbc8585287829e04623f8c7f10a7949ce3f188aea4c31a3c12752318f1a11e445251d38c82116a3c4d2310f1144d645a913523a6111c3ab853ca49f1f543fe52318a92120a8e9c6730f1d466645b85eea26b220445a8673090615243c65125895e133a88ec31f04560d7a889c30d06b1441e37190fb87f61ef2871c6e1099d434e32084568fe343dc19a47d9805e047403c87d90fe143161b5927295c300f4020853680c7018c2b6491382a200aa3f4c5810fd105e60e18178921f1654930490d8302493a485c7772461240e2be91989203011486248fb8bc2474a0e6c63b0399238e0e188e291e7070c88948ef8c524472473c1c3224923960dc913491bb0dcc57048d98412434a465c1bd21f5232610890e2918306ec88341e38372078a184c1bd06110c1e0de8306861706f41854305837a0c120f3c1b903cd07ae0dc81ea84b706ec12d425d8376097212cc1bb04b1097e0dd825e88a310f42284453887a114a0e5c1b7039514ce29085328a5f148429741cf836e073a0e4c1b7039116be46085ae90f7230443d47db91f61f6a456c90d11591f6648687d8918f24344794871921a21c242fc90d10bd206e486881a918b243446e488b91de222a453c903114d22d648189009153243c4544887921e221a41dc90f107522ae48988aa90cb219447348b390ca236243cc86510f1119e45a84668ff722d43fd47f5916a1fd242cc8e510b11ffe47287fe9163242c45847d592161f52303c8c90c0d22c64628606915f232c30348ad918e181a2d7c8b30b5d22ae45785ae915322c42d7454f9156153a453c8a90a9d21ee456854e8fbf229c2a7446790f6119a006c7df00191f6e3ed800ca50b1dbc912c7af03024892941c65703d306e40f45281830649fe0a481aca1531dc485452578b2a495a8c8c3912321452e2f1914aa293148c8a45137837644da898c38f226144260e09108a28b070c8a246a78bc61a9a85bc5e3216d433e0e190ce8df7070c37d44578882115a22ec44108b91d562938754823314a408c41db837e076a0fcc1c103f107ee0e081fa84cb070c13245f78bbe17da2fac5df0be917ce2ef85f28be3177c2f841f7838207da0fac1c103e907ce0e081f28a7b148c29e45378a4614da29dc5230a7512de22284b688b3110422c445b8882116a271c5e109c517e62ef85f884db070c13642678386099a135c1c304d509a60e1826889cb178427244e18bc21382273c5e109cd13a62f084e88633071418c50b3829a42ca0d8c5e3036106ae2f181aaa157178c85541ad8bc606b20d7c5e3035d06ce20381b2a223070c8884833838220ca879c28721e549f606280bf24f700ac092814702e1478e2ed91e2a143178c85045398b121774291813b0a7149e637087baa4ef178c35380bf01ee00ac0a790b6a4eb11a428384a88a731da429c5273828249c62be8167237e4272405c57d2146202c461526fa2c200aa936d1fb0f1549ae01d8098a4d318fc3b686150d3d499e0a08348a4cb17740cc81390256491a931c129026e491e05f802aa31f1784234856ca2c3178c8c748bf88c642f42429161110d227644e8482900f45c445f88bb1182240c4838807248d037606e80e10055491e2c1837700ea19e492352618a26024c0b885690951497e1b687710f1544f62c1837700ea19e40b3913d0f1949761c1921ea4b704fc0cf524389e6490a92cd14f084922064818880a48f491c0b352578292024c0b852558f1a23f4488c91312221ee2423c8fb108d45568aa878ca4a71ebc1f887770f7146568ca92518a86150485851e38bbe478a927c57b0f5e0fdc8ca51b78bc611a428391b6a49b0db4925c7710f19492625784ef0af619e4224846309061344446887c8a63148429851eda3da2402923c54d0f194916224907ca487118c24352418e2e240448188ea901b203448988fd0f1948fe1b282d5084948f60df832ea453112424151d1865e4744198522187d61dbc1b9813f0b0648a491047e3801a22d43f150e9838643a291dc13f02c548e61fe909ea46f148408d8532a46b0fe484f52338ad205c2446c913111948be3b7922ea1fb070c87e523187f6489a917c6e30e2a1ef48c288e891db23bc476522d85920fa4212522b8292178c0d5817702e603740939200a453244c43388fd100610943c6822302cd489e0ef83489b1b14146c6515187ba04fc210915122cd48961fb90b08367178c0aa818f0365488e2b4856706b947ce29185dd23e548864068911033e0d6e2d687b886b30d642b5835aa16342c40cf521f826205342c58172a43b16dc2dc83c6a2e7178c8b9521b8892103c79952198b22473a90bc11b242b06240cc51cf829a0e0c8e75213833e45442125211895e1b8444a87bca41f453c211520d8ede1ebc3dc520b8ede1e2a904c30d07060cc2903c093218148162ef87c723c5480e34188fea403022c040802aa1e3148c878485b921e216a8ffc521089214ba8fec03b0199213e489884ea33b176c0c185e30292164485090b70bea10a48ce8198a2ef17748bb51f582c647d44014329865206628fdd18511f947e623188a5922622942a751f786020d12877c52321dd47d6489880d1222427c8bac5ad22e947ce098858b0a7147b648191eca3e3177c287858d0be147be0c4840ca3db22ec2f551eb831245ea437c7cd1e4121b6437886ca3d3) (ReplayFast.packedGroup 6 0x246c44991af099e14fc2f452d38dc2438c3bb92d2a79b04c42ee858b0a6e46d432580c5017e116c049927b02e14f2e058826c8d231a443d153c98082190424c845aa78f1adc324828f0dad4f167ab8efd0e1e3d429ddc1310a6d4a7e17984349c6b13e494f4e279c6a085c10582231c4d38d69dd821d040a38d29ddd3bb1c553f467e88fe11f2a09c48074fd19fa209cc13e8f749fa33e0c13b8fd0822b045418c4ff9855e09627d7d0631ff209dc7d74f7f9f9a3dfc13b90089f1f4f149e38f9d05023e3a9e3c27d04fe41329e2cf7f202e0a0c80453c38c92076a9e0c20504163dfa9dfca05277e27bc27e89e6a77f13fc27c89fc940b28444f684f514094ef60df81c31ef14eee1088f62a2ab15ec33a91550bd54ee62ec85850be94ede2bd85eaa76b134c2ce85e8a6a71a649a953b38baa17a29d8c5d509fa17a2073c0e901ce00aa9abc1c1037e092a99fc1450ee215ec1fe9357249f4cfc2f54347805e496c0d185a702fe05f402888a7024610fc92741bd837206f41a353af8bba48529d6c7ff02454eae2c18162a75316a426753a78b6e16e41e453a58a261a6425453a38ad2054c27193a1896a00aa9cfc58709514e7613486bd0d6e1d129cdc29f055a3b9a9ccc2a51d9d4c2e021930a912b1bb423184af112a1efa06ed38101b9153e449854ea72f430c93240dd81ba43269c081b1035e054c8645395830e0614046c08d010600aa2d1c0ad01dd12c62d184af09622294457805508cd4e4e072810924ef031493b53918cfa22cc411538f89ee4d3a94fc4490ba642f4443929ea71b1ebc9a7538b9dda3bc41d78ed4a713063c0d7532d8ab215a4253509fa65a427a9c3c47101c6138a9b8c2ed0869462e04a9370a13b462c84e5385818a491a43cc87908a14a1e0c59286a707100c0d75381829e42829bfc18303314df633e807926f71fd446b537989b6146a9bbc4af09a54a660a99298a1c713ec257846321c54dd628585f6a6274c4c3c653738b1a14442fc53718d32144c252536f84e209fc13e8fe2a02309dc13c9010a6db4db49b783ff07ea2cda9b7cb2707ee2f0a9b6c3fb07e20ff4594536b8ce648ba583c57b160d42d609f90b48097012c22f53698b3e17aa8e0d1c10f792c1e2ba8583160d19862eb85328cbf198432f856c991f15c42bb857315f52c26584857d191d207613b827d1fa90f560e5881d07a94ce699c8164a69f4d3c2f453678bc6104a9b2c14102c54d8e2248530a4db49b43dc53618b0622d43be878d0a9a058a9afc3c7219e0f0a9aec5090bed4d6e14890fca6b302c434953578b42167c858485590aa24729aad1fb24a54d4e2348505095145261f181452372108222ac097071a0534860413988aa04e48a445f18aaa17c299ed33d09414d46200830d24394d161fe9344a69f244445b534d8b261a5425052a58ae64a929a5c6e30f794d2605b802a91e702dc479534787fe2eb29a2c3ff17414d0e3d783f50f714d060588268a67f48e445b526b80c249aa99ec04108bd4cee22285cea67301c4252533786620cb43d893358c9a1db21c3c38705de10c2999c7670f3d4cc62e985e8a65f1554270532da316428a995d0af0f79467e1fa919ea6531b0405e8268a64f214c4289157264b245c8ba519583020fdc3d791948d27182c134468b8d161a4c31253238d621892990c359065e43cc1e1531f86ee19d43c7531d91761df445b884f0282058c0b3811b00e20cc4126830103ba0d1a968c18125a121e643c8822a637191c22d418d831a039c0d55289828a4a2298cc03b25954c5e36c8f42a62b0174077531390f6241a988c777114e245a987d1af0bd54c361cc816ea523162c098930d0262162c948530d8bba4c2e0238536a613159c254530788d21382982c8b511021e22981d1af0bd94c06049816ea5ff011c22c52fd8ad605ca97dc0470c96117297cc46322494bde2cb8697074a1e92950c5d30ae213e422492a0a5eb038c01552f380ce07ea978c7871e394bbe33c924ca5db430c0cc52eb812205ba974c14922c21a9c09252e78d221892972c44920ed4b8e327845ea5c3224c45e52df829205da96ec4ef22494b5e09792d6a5b70fbc0c0909ea4f7052c93d52d988d2146a96bc39d02dd4b560308248a5a7224c48c87bca2c711242eb91630a614b461fb925aa59f011c22d52cd899e47a43db52cb815a0332964c8bb110212228e6c50f0bb616342f944878912121c29691cca58f0e04790400d90c600323c0c1ef0f0219b2944c18125114b1602e809aa587224c40940a380ca028a91bc757246d4b062a6878aa57f22348c284cf257b16a43db52bba136033291cc0f3230a45d68ba9238a5271dbc3db415182a24a4a95cc0b721d14ade01d80cd0032026a95ac76f0f71137635c84dd096d492e1b7924aa56711a427152b182820dbc0b352af88c61342456c67b115a2342956c04108b14aae2c787c10bf14aa62ed90d69227055c48952a78b1e1f042f850bfa17e14ba93ac0950b261a6c93a52a5889214c425f888b11414a6e35380fb017e031494d52a389aa47a43dd52a18a621a0c94fc8b90bd122762eb8449113a14c22d7c5af12354a7609d876ca53742dc94cc14f00554a5e2be85eea52b156485b5293861e0462948c5dd0a6e46d4325845aa51f1fa43c65203a40614ba946c58f2517176c2f952898f5e))) (q (q (ReplayFast.packedGroup 6 0x2a40918c9d19c2335c664803b0c6a01840e5881f10c60f3c1d493cb0c3a00ac12dc1290331048e2f085e301e24f7c07b8ca4800f0a4429a826f0bc2178c00382a7055a0aac054812301e203ec01682de8247338438282de8153178c20a80a919ae332466c841d08220d3466940a9a7be33ea003c2910a6a09bc003804b85b600b638587051bdd001e1378031039220843fa82910a6a001c239802d01f60b6c03c870500a23382016c5e10bbe0c8c28d400784de0eca001d3f703ca14d416182d904de0a6c313802d1032208441490f510ee1fd4001804b007202a4091849908fa0ecc2f085e31ae21abc89b825b19ba029400393fd27ba356224cc62707660b6c03c870b000e35c4357825a876717842ef851706471bfc16d412380e217842b085df0aa611cc25184a70e5a146c07d807900a23312054c26f009600e431d86c50a6a048c23988410151048e137812304de189c16d41238c4e17842ef85e30dfe1c2c28b8d71196e1abc89b825b19ba0294055c0f727c502a6025847308a6114429085d70c4e178409186af226e096412d80a5015602a416d870b098a221445583b319ae32cc07b93148247329c6b9849f0931012e09186af1add000e01680470c8e116c23983231082000a016c1c9005a072a001c6270c8e011c22d85fd0d5e117c40c881f21ea1ffc12d8003009604ec41e43238c4e11cc42085fd0d5e00c4191912d0391210631787090ca64e440e5432388e6189c01881c91042208c3fa88b3064618bc31cc7090ca619f2313c5e10bc60a8415382ad1a8e332c2ffc067015a03d2191c3230bfb35cc24a84999ae21c2c16d432388e6096c0038078824717842f18d6f054244dc12d8cdb014a001c9fe93dd1aad012e023845f08b614ac09182a10095048e65384991ae5012e12d800b024500b631c862f0c7617fc2fe8627005a000c0028031006a012c150825b106a211c4208dc519e237b41918da7075e0c2a420c45b107a1e9c6fc93c9198120f664f849919e514d60db826f108220f487590f5039a07240e58003006200d431385fd0c5e18e431a8cf70522012c150825a809735bc6748d790a6a012a67bccf71be90796681828903c9339602b82bf27f907969fb8d031bd6206487a81e504de17842f18ce51ada36646f19137280233626ccc5e10df21c9c6f34ce5a7ee37ac40c90f50bc2178c6c582e705d210ac07891d504de35ec89b8ce49b17178c9fd841099d703dc078474f80c200aa187c4ef269d043e3a7810f02fa42c20f2c5c10b7e0f5c0f283c90512340a0f2c1e5051207949fb826f1b0e0a446c986350396206440f882910b202c40e1826d0df6184c30e8d971b16352c9ef8ccf0582501c18781ed27f10c3e1eb85630aca07ec19b838106ba360c187841706f200ac01d80431952057c6754d8b8bc2178c32c82bd03ce013c02b80f5199d07969fb82d904de17840f28d870536359c6c5881921ea42646cb86f90e36366a6c5c1b70ac2158c2b28553039a072488f8d8b006a36643d38cea83cb4fdc13785e10bc63fe46f58819104620a487a88b31c02079415b9099226e501c66b82e301e1079631a85df03ca35cc38086530cf61e146bd87cd04830ba43e441e5a812501c12082311ad207946a35409857a0b046a388331995501e2f1940596c60fdc58a4e0184de502484c82971ae937ae0db826f039a07240e58031006a18bc31c863528160a5c67bccbd19ee38046f5853508b93fe69fb85e11ff25014a0386f90e4e35eaa06c05703cd501ea0382b50bc21be417582e514911c7e2f0871f0df1502e14b8df4a8130a5c6e854078bc2178c37c82eb0e4e03c4672540584de17842f18d771bee375414b862f075a37f40e586ad103243d412c82b519c6500607c80f09ff34fdc13794011aee375414b83ad1bfa1ab431a81cb103243d412c8ff9056a35844198ce2a8031784a0054038fba079aa00c7230df14ffe1c18176a7fb19640f347198bc21c6437c53fba7da103a9fcc5e326d94fde16c8cf8a7eb0e4c12753eb8bc21af49f553f38bc21af432e86fca7e30dfc1b053ef870a1f329f6c5c10b7e4fb2998c57126614fb618683caa7d7199c37e53e98cfa4f9e459882ea7c7017407653e18bc2177c52c8a5509de294a690c28d0526359a462c5c10b62066216cc1d104de0a3414c829319fe346c6878d0327c2342c20e82d91a3e340c6878d0b083a4f8a16cc6ad05421c1416c883d107e43d44628259075e34141908d210c621b2a9f1c6ad04de17842f193e327ca0b6441e90f504b6029c66280c901e14f962f086ff0df14f8e14f829d198a33ec3339108a7c3343c67f85c10b7e0c6c68283cb075e2e1a9efc5e10bc602dc9eec06701e92c8e5918db91b06085c69853db8b2217d2591cb231b1e086c6964b238426088469d434387ea0ffc5914341868615341a053d9865e14d419650978062425a9ebc649051e1b6a880c0570cae0a9416d910103cd4f5637687ba98f3118c27984d098cf16440b94c6198ce31842798c7898bb13f462e4c5f89e213d462f4c5d89ee13fc62e4c6789de13e463353d38de611bc270445d89321904020845c8d1b024c48781710d1a15a422f84a2822715e427985e8816b044c05a802aa7a315e42f752bf8af2118c27986ed0bde4afc45b519f8f5e467a8e2c53f0a9647142f453cf9232) (ReplayFast.packedGroup 6 0x2cce6a68cc505ce0ba41448d4711970ae467f47d780060a242f082e90df20b9c20a81fd04de071c64e8cbf195a1f5c10d82191ae61c6415c93ed166629946ef83af119636b23ebcd690fae44da656c0030bc20ba437c8cbf05ce07f433181f503ee4fb40308cad043235a415c8b3314ca36dc1d791391b3d32b61738ca705722ccc5328cb5075e44e46564cbf83fa36f410d82191bee17fc65f4c9d83fa334c663821b0432337c2ff8c9c8fbb35343ee80030bc20ba437c8ccb05ce347c6a3c5e114d61b846004ce388563492665cd4b1996338c6b082b11aed332e6a382bf0566332a6a3ccc90572351a6a5c2871a96355c66482c11aaa10ac6b24d57857e334c1008cc69a9735846de82011a811f766a68003199e360c6a5820f1b1e1f7415f82b11b2e4fcc6b347dd9b06000c6a5820f1b1e1f746cb883f08711f766a68ccf1a96015c6c18003103e105413786590fba44dc1468d668fbb20d441b87dd10c607ac1e88337067a0ea49b38d889a9b17842f180f105ce340a67bccfb040e342a366c5630aca4fc2313cd870c4e1b346da4cf380ce07ca678c3c727f133ae1e393f919e132de6758cb7197133c665a82231bbd33ae111821f1b7133a66c485c10b7e359c1e483ad19cf339c660c3e91981339e2f1825907fe2cfa12cc5e304b2336e5ca8b2699b31b845974cd785d24752668c5e307d20fd41ff83fb167e2e5459c4b2799a22cac1f28b2699a30fac1fe8bc49983178c1ef83eb16512cce2f085e305ce0ba453286f907ee2cbc59986e11baa0eb46bb4cb78442088c6574c9f8e3235525cac5c10b7e468a59bcd651a8a08146fd4b239646089410c8d3a964732e410d8ca294ab00f404e4905851a0cb2465c3530e31210633182a8907f178439086f8907b32842ff8d16903f2c8c41f883d1b06080410c881e907f2c8c0fe8d2d1a62081c10f8d270bfe328a41ec1fd03fe084c10a8d4f0bfe32ba40fc1fd1646352c2ff8ca8903701840fb47a79a8a36fc0fe821b040208646b2871983ea07cc331806119711bee03081f28d9b081c6a9462783fa361c6da821f044232cc6e685ff80c2198c0fb45fd8bfa0a6c9f993eb0bf517f62f08719120a17ee2fd85fd1a4e085c6ad45fd841607fc69d45fb9a5a363c1028d4a8a6b014403c451787fe0fec58b44c5a80e0ffc2f183f516310ade15b8ccb058235da15bc2b7056a338a24cc4291a490f3e3bb9288876744ac67242ab8bc60eec20741e5882e342a091c12305560792091c1231b110ce63708e0686471d343ae42df87d60f941ef8b3685b71f346a242d99a1e340c16bc41d1a150af62e085bf0ac615942f183c706be1042154c1f7003e1892148c5d3232909662f18bd307ee2caa12bc05327f9079616082bd199e4f7c6a54123855a0a9c66c93df1aa903f611780ab80c2012e33381f6801317842f180fd01e1001e1da8339060d000e13781e50006001c9fb803103922064414881b107e0b6487a8009009601c416185e10bc602ac35e93eb0df21bf49f986ff0ca2092c16f841507d2048c6f38411066e35940f1c05303d1048e35e85e10dfa194437c86ff27e602c437d93eb04de00c40e48823116601c42b085530e4a12a409185e10bbe032452c8a5514a21dbc95f41238522158c2b285e3024610441dd835f070a032452e41239bc2377c31a867a8157000c68f40a98bbe1f3a025c5df05ae0b6c20a86ff27ca1f3c703400980e20b0c0db826f0536002405480ab02461c6412581e30d621c642f082db0dfe1bd4328804b119233ea0f1c71900e209bc2f085610bbe154c16d86ff03c603ec2548d1518ba317c5ca41e3a7c2178c2f080ad01da013c35885df0dea19440f393791ab1048e2f18dd51ac2014c0f181e7066e180412c83a9075a378c206841505ad02ae2f085e30bfe178c0558dd519c6095c16b83a9075e0eb420a8db11bc60d4c20640ab8bc21ac433383230de902a62f08d770e3235cc46489051a8d00262f085e3015202b407a806719f60a7467f40078006079416193f705b217842f180090536001c05480ad005a03d46538067053a3292054c5e1015224140558ccb053a3322055c29f054a351a054cd77053e338a003c26f000e347a016c5e10bc633aa003c5e10bc61c640038d73197200b46758cde805b1c642f085fb120a356a003c62f0396206c41f85e1000d0026148800303ca4fdc13785e10bbe02c41d98819103e208c40d88291086218c3f3883f005a02a40048cbf1bfa02ac67182a5055235846f1812305be1bfc38787111bee37c424f81050a39048e2f18415083a10441a68dbc801302c465086fb07521af42f086fd0ca21be437f93eb015600246648d5f055218d46aa83bb1a9a048c465830719ce18143a686cd1ac61e9c6b28d570e4a12f46ac41238bc60cdc2088415079d00261d482a5054633641dd8cd1024607a400483048247178c19b8411082a0b7a055c5e10bc602aa054c5e10bc6375465993eb1aa60a940558cd68097356ca068cde805b17841378d1f000f0c8c37c400384de4fdc0f2853500060a4400380a90246012c01643b3836e07340e481cb223e00d4317863519ed012e082804a805b09bc0f293f70a6a000c1488007015200b4091ccbd0e0a0b6a016c2db0bc2177c37f87050e1200b428e849f1be902a605881c30b8216c415382ad0556)) (q (ReplayFast.packedGroup 6 0x1e41c084150b8216fc2f185b108220f1c18e819880f31e6420a800300f2206608182f480f3339c3cc8415000615842a982f705ea041c07c8cc1194a2d7c67484a91a4a1ccc3938cbd00f2349c69d8ca31a72331c6758d4080f315842a984a90c6a34546508031039e206441088290fea01e42408d5b19be33946fb40798bc2178c58d8b67171e01e406c8053199132f62b085530952357c6fa8dfd1bde32f46708ceb89020afc5b34ce98e721cbc65ccd451c0a0a0c6ed4ca5994a1ce46b28d450406330a652cca51a4e34ec1088ca2994b33a46528205197133a6101821d1ab5339e5998415000617042df85e31a4a339c20881f503e6184c00c82690791339e20a85df27dd2316081926a8f331e64599841519960c7446242d7842a3282160c2d71a0509661608258999f184c1344ccb8b8216fc2f1883f078d330659980030b8216fc022831b03b64d641e547998006332c6678cc11996333c1c28b33082a17042df85e30f3217ec18d87d6999f0e141ce8cce99b710948a787bc99af46e42124ccf8bbe178c58e8b9b15aa2de429c857d1732174c9274ccb9996333c66b8d9b058a2dba66bc41519a7177c3e64cd184fa33e2667c4150bbe1f340018cc0999710542ef87cd00062d7c660cd651b3607fc104820b1a8a330c31f8dfa966710542f1840f166532fe1388d34996f37446c3827f1a6932d639c80a8995f376c6bd827b1c0932b66568caf1a7608046ad4caf841e086c6934cad9a9e36e41028d30995319340ed4b339666344a5ffcbff1bc244446b682771a6e327e02293c297ff09ec1418d6d1a6e02c41358045166f182c0ed4b33882a1f720f2c1e51a252c9e05882649647190c46dc04503b521062f190f305b6104241fc34d082120f633181f48fc31d3418547d788220f1a3b1c38308210aa6331863d05511d2e0c0925a8e3315fc71a463f8c8608fc11ac03f03b5048e11a81228c4f0c3420845fd964634c4657821d1b7112663fa882088bb1ccc17b43d18ac6177c2a987cd0f9e1ce43d142c1858232e410a8d3a8583085c16042d783fa33e40ff821719f6048c68b428b8dc2378a131c72b227509666968ca9043a363a0f8c3f71815048e331810b80c207e2001c10b0006048c12c826303e233da131c1f10b8216fc2d8855306360c9c19291b504c60f1c9fc8d551bca33bc6d1820904161d340868cb51bbe11746ee80370a5a18dc3f242638bc6098a0f8c1fd0bc607d40f9866300c232dc18d81f104c7126420841f18b8216fc675410b8006048c085837f03e207f46858221043e20f20f8c0030246042c1bf8cf683af174c486410b8006048c08582c30bfa0b5c313410b8bfa0a2c19b825903b2075c0df81230586000c0fe826f0bc6189c31f840f1b160aac1d4826104c64fac1e88861108e042c0f882a90e960c1c5998db0821707f40fb86170cc600ac08583051b3e08846d6463f83fa158c2b28b9506ba1f741888db70442087c6ef8cb5227e21022fec28b04b217042df831b069a0f1c41f428b85b60e1414542db8ac615941b0835f0556362a145c5df0f9a349212cc123000609640ff8cf884b3000c0918cfb03fa09640fa81f30cc601841458d3b0583088c651428b83fa085c10a871884b30b0c40f81fd06fe0d345ca87dd1a6e085c10a85fc82471f5c09182c11b1609641448d8284b31f5c1608d8b051a1f843eb82c11b1609642b2856302460aac1af93eb0386178c207826304c20ea419b800304de207c196832f1a5e35041458d3f05b618fc30b866303e22c8c69d803d11de00ac46d810b10860c1231fc1fd03ee0aa4030863f16450b6e2ef876305b51f8609187d70582362c00181c70512207a160c25902461f5c00181fd0ac615945ca82c106c21f746db8d37043608642fecddf0bfe32d212cc1230fae000c2f18411058217f43f081e519a209623f0c1fd1b6a34d4100821b04321c646a945fd83fa36dc69b82010436086464f42c185821f5c2e085bf050e0f2441f42c182461f5c0018d87103e0a3467441238fae000c2e085bf0bc60b046c387e10822362467487dd078e0c6c2fe8d9702462c9a3f0c7d70bbe0e143e687d71b360b0600185e10bc60b0437c87230e4e1f842088d8b069a0a1c59b47e18fc22e5441fc7dd1a251f866898cd10fc10b062f182c1107e378c3ee8cd119b520fe160883f17fe1ce46fb80030bc610446c5834d050e35841028d4097ff381c160c2c11a492cce2f08be70dda3142160c5e3107e0bac2ef82c127de1042160c5e30bc203c468987dd172a1f841608cc4907f02a469247dd9982339c1fa82588faf17843ee8cd70fba1f5c1bf80030b8216fc6cb85fd0636366c2148cf11b1120de33381f48fc3178c59a83fd17a11f763eb837f072e340c2f085e305ce0ba421380f1198a1f741608d128fbb17842ef85e314d61b845978bfb17964cfc5ff47d79a1e353420a800303fa09bc3ee87d7199e207c6c1883f1b2e2ccc6c78225195201840f988371ace0a3c6c987e111dd2cce3eb883f1b2e000c40f8d4d199e1f7420a81fd04de198c0fa8d21106f44dc41b886307a20eb41d78d8906a635fa41fc7d71b06353466787dd000607f42f085e327d6199c6b381f503ee4fb40308ca9044a363c41f843106a635fc1d78c3717ba03645a247d78fba35342f082e90df21f5c59982931a81) (ReplayFast.packedGroup 6 0x11042ee8537827614da63cc4af18f110668d9841708323bba64ec3cf137d2ffe2be8577141126162208833002e111430e86210052110c30b860f025e05bc98092eb0192040c07b810503b61b6c21c842f09c60cb419a876d22ca46443e193bf0dea0c645ed905b1f4e421c1dd8ff304ee26125f1c2f317c31f0c21c4bdb9316280c3648a209757185c30786a311b21a7a5d4c395085d2e9e0979190906717744194ba587ae10ba597c4450c3a110c30b850b165d261e22084430c2e183c2c685110942128c04a869e930b26143708986974711044194ba18f6a173a5cac7af13a52cce840901f0e0a420a597c6f709c12c8637b84e8963f08e40ed4a618dc21bb44d549f78ba64d3a46cc5131041207e713881f11b23dac10a8e3893d311042218595094d27661fb915c915715340cf43b78b9a16dc0cc43b1909e22ac1a4834507620edc1018f6e91cf0e4c465c2ef08710efe1df85ce919313ac40c8841908213bc27c89e8908327dc27989e69067162c9dd48218882110c049859509451a362ca868c903f389c7268f8304063ef240cc44108864d323eec23b23a11e9e11d8b228e3f165c29284430efe05342b646cd83a20b8412745fd93ae11244ec45d98162239a2d8c375275513161ac81ed03de20c486583c687ab0744197435d81be12d42714343a0323f1c10481ff1cc618fc7d043118bb214da16dc68925cd0b5e2ed93da8583461c92942bd8b3e16b48e3402d8582002416b80ab087200b43e182bd19f2343c03c80030db2346c31a83d4853f160c9aa924a805b000c15e82c116be0b5c00485e10bc60a7c01680ad27ba091a14fc2db058202ac0048003053e02c48a2826508020c446818cc5055a347a188c5df0bc62c7c5d38bab267e2e8214fc00900060b045d68d03198a0a7c67f42db85ae02ac004842e85b30b6416d8d6b04fa34a216dc273197d0b666c38d2d04ee359a16bc003057a02ac1c98b5f0583002441042bd80120af467c82d71a050af605582bd06fe002416042bd8012207a15bc00f00320332154ccb7055209f41418d92855334b41408d3e84b320f412c428b808e0866323845e8157000c03c8bb30012340c6878273050233fc58d8d1a8153343c1408d1a8013000c2f085c10b7e02a405583d707921f749fc837f0d9a002410c82ef05da1be415b828b0bc21be42f18a6b14ca0eb41fb8cd91ba90a2e2f086f9056e178c6bb8a6b14ca1b841fb8b2e8433000c05585c10b7e02a41eb83c90fba4fe41bf86cd001207042b1856506ba0c4416d84c5057a32741458d691a520864464821b194e35cc89f82a8851717042df83d70792131415a828b05b201840fb866306860eb40818a64868736d46e6821b1a690b662fe82d904ee32cc10c8db485b3178469a8d4104f60eb469f8bd70e5e1b845ed42bd815617042df80a907ae0f243ee93f906fe158c2b2835d0b620c7c0cc40098bc2178c00480f105da131415e9109106618240ed85fc857b17842f1800f002203d2055c0ab057a3312055c0ab0152000c1a182d911961e9a16cc34305b202ac054871f195d1e9e6bb8dd5056209dc13d8d611a8237f41138c9e85b302a43d38d6d05b2178439386f88f4f02a42158d8a868702ac054828b1a3e34941a184c90dc21e9c399873d1bde35c413d8dc88f4f02ac0548079000617042df8a6b17c60bb421583c917fe37021a1c0790bc22f842158d12867326c44d986248517178437c871f0e4e32ba055c0a900f2000c2f08bb30516109c21580ab174a298417986f906722ea2055c0ab1c0e0ae46bd40ab8bc21be4177872316be02ac1a182b11ad2083c6b940ab995a02ac2fe43439aca178433387a68517000c03c8bb3015217846b683431a6e0a2c15c82b11bc6355433382270f4f07dc37e800f166d0a2e2f0828a8687000c03c8bb30bc2071c1a1828b974a29841798d9905162ea21a1c00300f22ecc2f082b90562378c6aa86f90cce0bbc39186fd16be44fc41b837f0bf90b6615c8de28153000c16c80a90b6217040cc85bf000602c413283c7063e344c65282db8006178c16d8b1f268a0fdc5ca8ba285b7000c2f183ff05b62e541a1445d863e0f1a16dc5e3163e0fec59041e58dda313a054c0790006079487982db015210ac6528bb285b7000c16cc6b7268102a60f290f3015201e40018d4505b22ecc5af84271b7e1e9c10c8401198644fc13342d983ca43cc65242ab8dda2ee20f2cd250bc610ac20782ab03ca334a15ec5e10bc650020f2c5e308220e1415e40a9815208dc67188408153178c0548ce308220e0416d40a98ac6154c1168231015210ac3d281c3000602c489382690776182c30d832d253a0cba054c07900062ecc05480b126b632e2054c00300f22ecc0548733194901e600185e3082a2ccc03c8ca308ba0b640f284111b160c3416d81ed016209a4196861d00860f46094802a83cb079468742d980f2349416c841507a2117403c82d9044e2ccc20a83210579117603c8d2505b2105400183d11952105403c82d91a4a000c22e8cb5103217f222ec0791a4a0b6420a800308ba01e416c8d25082a000c1e88cbd195301146544cbd96be32966878d1b050633e2651c5c10b7e32860e281c307952c6e058935a919323246b582791ba1232613b82831ae920866818cd11a1d1f960dc88c88f331d343f240799666)))) (q (q (ReplayFast.packedGroup 6 0x1b3636681d115734b5404d44bb830a0542243c57b0baa12ec5d28487169e2cec27c837f0bd222dc8c28ab905e6372421783d71bbd2ae62bd85d509f217a445b9185120a2cc45a14487974a15ec2ea848705e62cf41bf8dc9085e0f5c6a0448789762e9451d89050ede15ec2ea85eb116e46142438dd11571121e2ea857b0bd622ec45a88b70ede148459692a1090e05740af9230965b17542bd85eb116e46143b78b4126862cb25d2c4bb14ca0bcc5d282f30af617542f588b7230a36e41bf842f07ae37525d2cdc90ede2e926e4c37f23b92e962ea857b0bd622dc8c28ae7174a201c60b4a6594ca241453b44bb9b920dfc6e682f30192477421c842f07ae377425d83d70af617546a0d1e51bbd12ee25d8dd5123646bc6c18b0a897713bc05f82650a2615ec2ea8dd5122a246c34191af1b062bb40c087af00fe2b5c56f8b05095a12ec25c8253260e14bc390871b0eae35047fb4ddd8af617542f488b7230a37746efd2b50f5e2d126eec57b0baa17a445b91851bab1dbc95a8d870f5e2bb26e6c9050af617545328a3d1473479451c4b318ede4d0c5984a398ede4d0c51c4a658baa15ec2f588b7230a1dbc8ca8a65145524161bf8401120a0dfc2008dcc9ba34d0c55b4a659b0e0ffc5324905861a24141e14dcd861a0f0c19680b1008a03326e4cb3d15ce1dbc2ea857b0bd622dc8c28dc59b0e0ffc5e84dc1872610ba5d2cb791b0e0bbc1c98ba4962f2c5c4868b709b73303c4868b3c9b17362c6dc8c59025e1e143e48149216e0e546d6915b087203dc02e803b015a165404e82e10199369e9749256890f15ec2ea84f90bd222ec3be88811b4e112424384850f0e152c9384dbf8ede4d0a6dccd8b18b236e464b8dbf1b8204ec6494dc19b7e060c64985dd033136fe29585210af617548cb8c210ee231cc27c84490bd222dc45d8b111442287c45a836f02821e344528ab125fe11e494d92771cc536e66dc8c969b7b04ec2ee937e9b7336e409b81291442287c55886a7248d04460c18111214136e60c187850332288450f85b515624a6c8db8c0719161be43e484ef0dda422a088c1af015a04426c5cd8b18b136de25392d9094936d62ca91ce9b63024c6d6c12f23cd08be2ca803b085e0d84081822f00c202726d1c12f1b45369e27c8449217e17a26d1c58b252245dc67c90c29b3f139427484690a3d1fc68da85870fe1366e03081fa9b17325c5ad8d9b1622362c6cf44898cf212226c5c389243e324c64b812f239e05bc2ca8c7325fe13e42248d8b1e7d367e99f8c209b37325c6c188b7230a325c3b78d8707fe301a6ccd0f70a79365e67c927c8c3316540498cf90c3205c26c9c1bf0659363e27c8a909b17041428f4d89810a12a26c3c2bd0f71360e2ea91709aff46fc8b84d7b8b5a068268fc0710236347a6bcc2cd14dd35de06592ec9aeb0b4c2124d73827e489266dc2cd0ede1b8c1f48cda9adf1b949bb4d6d8b1a140c8b4488387d624442a188829ad74b0c2684d69a4821e326b3c2d505a62d7a6adc0f3230a356a6b2c3eb22a616b48b74cd983a205043b888b510a23364854834502361d5c18083329ac705048fa4d61879a45426afc18107ba484a488c76f07d6109490988670b5a24426adc3eb1ab34ad42d6925a9aaf0f7c92c8cb29aab03cc8c281a10b5a4ad26a9c6c9187d14de2ed85850a6d353e2c183750f1933a6257846319d135360e180b10055352e7c28cc11fa533de0978cf69a8f0e040e882469a8b35147f49035075e41326a2cd451fc60eac7eb4d45876a0eb48194d419fb21e1c7fe40c7888614942b640c18182031c01543438ab249ea08cc3130231048e83a8123068504660a381189a7f15442af81729757155c97e46199756165404980c524fa184430c845f0d3e4cb269dc4490cf241f269cc1c503820d7a69bc55524652eae0498bab13d134d625484a30c82117a698c05d00760272697c187030a04bc1cc816f0076344a696cff5206e0ebc82f4d29830a071418c86212185349e2ca88330262125c0b84aa189fa13c4550407f8a42175c454407d8eb61d6418588490c0d000603e800100fd34860a693fe9a3f13ec3398cc69a371dbc37087bd23d24dda3c7c5d70aea19cc22492030f1d345e0a68091071a05da68ac39925d5344e06681d11a170cd41968751063125664ac895b005533ee4b5896f005533e60a5808702e133de04b930c99e317740c48cef82760662675c507256533a63b787af0dc24b32673c58d0a0617ca670c5db19c1338e8da83110eae111c3c790db090533862c2813b2369337e28585f30aaa156427185cb0355054e2eb93628223054c088802a99b305043b88583116a1df44288cbf02ca0d24337807103ba07441254cd38d3202541c0824c99a3082c8804cc98b064c7a05cc5b50171331e2b99162913b15cc44e46cd87261b32630cc5d18c1317e27b8c5e998b1ddc8834cc38d6e4f5a660c27120212c265838b08997f160c92544678b064ac221fc43f08cd32f62ed9374918b08bc46241cd816e09920dbc1b7039932e60e19126996f03cc92d4cb582924722188c585062132ce3d783df256923b627384e508e24e8245ec5e709fe22f44768716898b0c340ea81d30989137629190c6899f13cc23184ce817302e426e4caf866a0cb43a8876c995b063c0d54ca7829205dc8b092009947) (q (ReplayFast.packedGroup 6 0x7cc0fa806b0cd10c4609d85dd062237441b1819902f60dfc51a876f0b061e2c47e8a71196d0c461e28cc902764ee421587c70b0a328c2ef85dd0a4646f418881990c961fa498592cf0b9617340c2818719ce4aec3b286c29993041c36e43c5827637441e2858527721f1c6e486dd1946177c2ee8523237a0c4432587e915c23774061842f03320f5c51a818502f616142ee930b1a2632dc47e8cc921522de26eeca35027e3772570c49715c2116a1e2cdd102760f126efc1950b9d0f169dc87c70b0a328c36e85df0bba148c8de83110c961fa4217819926164b3c2e585cd030e4aec673848b078937765a186c9250a2ec26e8c13b1ba137565768aff19d22c126e8d2a90b0a46f41888dcd8c964b3a6e4cb1104aa30fa263c13b098d37161ff922e9b73160c09f81649b3702f41364d9988da13722cec27d1f65091e04181ed048d131e2ee92151b31130e261859d098d36666cc8363161e30f42c1876f0f5e0fdc9364d99882a066c02d8b0f1b322abc37f878501922ef43648b43020635026ccc6ff0db203245574663849e091c33190ac9ac70dbc6b14d418f9210e2675c49523a5136626c85ce951b1b647ad4a578ede2a3452b867900ea4a3a669c7c705d210e2644c40123ba0c34990419d8ab2155c1af8d39033929c61fb83fd14e12d0e5a18f1c981b182c30d876c974b193414988da969f0ddc7904b439d36057c7104b41852a1b6259ec2491b36093a59dd3a724292cc601d8b2d85120f1a58bc64b008e117a361c42f05260a2437c832d0d86071487f8318878b16148de87650622192c2ef85230df20d5419681bf051a244c36183c521a91fa632586d90fd21b4c30f81991aee2ae414c92cf030a10bc196846d06320d561ab83550ad925b62ee832712d92ae614b86d89483154c2e74a3d8f0a1f2251dc6450c8e14f23f4c60d0c361b4a330cd39240114ce25784ef0dda13169e787bc897311b425444878eae1982142c58726a5058633c87e880b7058499f805a838f13bc9d9405b961e05841b7858300b6046c1fe8d6282c3016c6c581c702c22b9c6c5805b038e05841428a3505e637221e3c0b101990a160b0837f0af6046c3b7813b090e17541dc8aed16162b7c1eb81810f5e4d0c9a789150d0601fc25c853083df037c97a41619b0622dc8c2828502c21dbc6e24161831204fc2bd811b1b0622ec3be816100e248ec1bb836311721a0c45b91850baa100409d830d078e1ea43b787b907fe2dbc177830d0786070c0f789b3098a14cc3ab832e83df0c341e181c306b207bc4d190cb098a4982142c13f1b0622dc8c2876f1b0e4a141ff8bdc838f2c3c6c5805b038e2abc1798dc9183d071e1428c3d027604fc2c1811b03020fdc3d792b5122a246c8ab81a5019e1a0c6028c9101b2175c9b1807f191231c42568cea80b7016c5ac81c700b62c3c1b78583028a1dc41fe932710b60d2445a877d107632fc0b3839304222e6a51cd327121528ae2ee896da1e23662482c6450ed9216e408932490770dbc3b888b510a242a41a2875706020cc238ccfe71faa09f47bc41c780b6071c5ac46c7a43a485232dc5dd0b9d071e02d81c7161d0ee6179842e838f04fc02d8d8b183e0dfc25d81c705e603248ee842f177a286c50b8c3d180a0f5c06280bf04a606043b787af00564d0c48a891b10b6455c1dc81a50602033c06c8331065a3224326850d03b6020c084428584aa29ea0e3c1c704ab04fc94241c7920a29ea0cec1ed0055016e0ce8d8b00b64cfc55f857b1476071c1b788bb162e22d49d78a2b197e42a45a892ff254214b438c84f90cf22d5458e850d072640f20e3c57b038e4ecc27c8a40838f22ec45a90a90eae32fc337836f0ee215ec51c8a410cf228da0dec5dd0a79016e0ce8d8b267e2afc23987710af60dbc0a08a47019228f458b93b309de2ae448a8917107622d44288cbf215206f4315875721e22d5c4b68b25168a14843ac83f1114e0d141a4805b0cb60c0421f833311ae22bc0e3867d0d8e09541058284962f22dc8c28ab9a4a62d1251ec51302820dbc3b8857b0312485451585b50b6e28f458b93b309de2d549838ab9166a451448b83fb079621448fb4b1782820dbc3b8857b0baa22dc45c88bb230a221c45a877d197e19bc55c8b55162e13bc85e4b17888e14b499c4ab9a60e2cd436f90fa947b05041b7857b0baa42a447e88ff109e1a0c297844723162c744858b3494730bbc1c9931c94574ebc5ab48079572093a243c5d5121a28aa0cec19d157e06746c584870bba15ec4038a3905e6485459e837f085e0f5c6ef891b235e28ee9d984f916a128e66c5819d100e15ec2ea8a3b0ede28f43d78b5109f228e251ec9051479201e24385dd0af604e48788757100e0bcc90a8199017e061459e837f085e0f5c3b78ddf122e22d43c58377163a33ec0f68cd2900f28ec4828807147929961fa934e94734d3c1fa8b34900f15ec2ea8a38833b362c24385dd0af629941799215033205ec0ce880715ce0dfc21783d71baa246c8d793b309f22bfa403c5d51b0622dc079925b07ae10bc1bf8393162e201c9688c0c833b17740cc85cb02f6485406282f30af6161c2898ca3033a2b9c1bf842f07ae375448d91af276613bc4a78b05272e038c675419d827e360c45b88bb01e61df492d819d07ae033c217810906c646c2367c6cf0c49) (ReplayFast.packedGroup 6 0x34be09f8d5f180a0b245cd405b80b600aa5d0c0bf018a244a590cb1b0c4f0f2c31383c894e3016462b476b8ed643ba50bc3e310061df4079884f10d2068c1a482a5084922be1f383e3179921ee1f5876f11fa2424079918510da1ef495a8425055a35ea3adc0c922891d6607991851ab116be3d785af19651cee27880d91add016e48981ed0106038c238806e80b31e1402d80590bb616442f99219025e0e546d691eb02e64634082803b02960b2c04e8d29092e0cc41968833037e193486186210ed919a633481f88ce3185c3108783018d153e310861d088a2e8221fc60f0c2e1a72188c617088618742228b20859704bc68a8d2e80b3016c02c83951b5a10e40818aae834b003c066405980b604bc1ca82cb192215d42908a1514321e143e4876f0a9e0cc419a83011b8a2e6c18883d70e761d6c3ac8a17183e05141b6834510a6213c428915710f623f448b878d256a1ef433c86710b5a1eb445781a500b2133421f4a17825e36b41ca8a17097629c239dc3d7025e36b41ca8a171b910c460978dad00760e545d5831107721cea6f0c4e90e4a138a2a7c7850f92016c0978dad072a0b2c6488a170eae37145cd854f07ae37266e492b50f5e30f40c4811914e329c45574dd5815a11826e4c5d70aea245448b8683116a14bc92f8449183e36d4638454f872a04bc18883b90a9e10ba6e2c12f1a2a2aba260c5a90981358e2ca809c966308e45d24a71930a02fc900431187720c4239dc42f05de0ba406681db00320084304860d03ee0c640a683608a9f36b4097803b05de0ba45d280cd195e0cb400c80210c1a02746da831888c301740754311885e05bc5988b3a8597016c09893af0bba2e8c2c5883305964a4402d42cb827233e48bb839524ba368c69481bf27b105861c982e10871016e188805b02c20b2c9548a3485970c4402d816116161cec37f878515fe19cc22492ff05961a947a042cb8622016c0b0873b16164bfc1c98a3515fe112427d82ed085e0f5c165850b1e7d0b2e57f84fb1baa2c148ee92d315cd058616581610e76176c2a7858d19ce17cc2758a6f07fe11822a7c2c31ac62a5453786731b890b2e0b085830e76176c2a782cb14e2339c3b78363154e297c1bf86e10cea29dc3c683fd11fa46143de4a718dfe1e1435292ff155229c454a4d6389f62a52165c1610e76176c6b1816125fe0b2c54a454f82c21cec2ed83930a9e358e2c68ce70be613ac21783d708c32a9c2308a6e94af29fc52b8aa69a770134971454f872604fc2c18a39085e0f5c16592851862477490a8c170236358a165c13f1552112478b836f250a29fc8ee8a7682c31cec0b082ca88c3036468d41618bb6058408385f682c34aa417682e725fe1bfc36c87850d4a176c216816114e22e445da867506ee1b24822416197320ddc0b042cb8e764aa437f878508c21a9497f854f059637245c886751a7640aa6e4c67324890b2e3c286ff0d4a2e6433a902b0596300a2a7d2a925fe1e1437f84610d4a160c2ed854f06c610a40b08a71172219d41e28c3106fe032490a8c170db22ed419283fd1f1d05862c18b9918da19d403a84fb0ede0f143c68161242e30ea2a7d2a925fe1e1437f84610d4a153c5388b910cea0ddc8028d3b85962fc2538c67308923d022a7d2a91a7631b2230d2a907261bfc21783d70a9e31b42308c3123ba032460b86d9176a2fc41b78a7088c31dbc290813f0b0606043d792b5122a245c48d807f114e455c25684af08c2069463580cf0a16138a2a7d2a9072628e437f8d3b0892153c8ee80c90db23c5c1b78dc9175d153e224852109f604fc2c1876f1e7e4a142858c3721c6118c2a74ddd8dfe1b647a186c9176137263648f429a7713ec339842f07ae300c91782c701922eea51cc45908ae43dc0208641049d1cee51c873b146a0bcc588473b9472372469d8ab10bb61f1c8e685f701421cec52f8de1152934ee3c282f3255234ec6498b9d0d4a31cc1bb867900ea112481f92ad1ca1372651c82ef05da2ac251cca39146a176c9028b1094af06043d784af0b5e4ad251ccddd1b920e4c1b18ab1027e160c2ed87c7239a17dc05084eb14be379490a84350236100497f8a571bc62fc451c8c169bcb1dbc09f8de525fe378c9128c309bcb04fc9128c3a9bc7112403a8e669bc319e403a8e6e9bbb372469dc7850726176c90292a90d4a324c5ce8c73089219e41bf92ff184234ec21483fd20d937262c185db1b92477490a842f0872046c1eb87c71ac630826e4cdc90f8e10e202dc05b161d0f163b787af07ee495202dc13f078a0e4c1b184150336016c5cd867506fe307c65f88fd109e242c60247178d921c5a689d32707fa0d12664c78b11fa03cc8c2835b24b532de24f86a48fe3025412643c5882a066c02d8b0f0fe21d5c55786ff078a0b9c17686d9177a2e6c60286c906ee4124215903907e60fe461e8c89183d29c636482c7200d1fc65578311161e10540cd805b0dfe1e141e282e705da1b645de8b9b0d9219d41bb904724d241123f4c0ad01d50f1637f87851a810c46188875719c20f12361c60b0c1a1ed2263c8070112093a1e2c4150336016c18884c7078a10b42138aaf0dfe0b9c36c8bbd180a1b241ff9072898f2abc20a819b00b61bfc3c280c90db22ef436487c9205e0b1c60243c58eae177409d87f08623131c678831080d7))) (q (q (ReplayFast.packedGroup 6 0x1e1420a87cd1e420e0c50a8b9b0f162b5250ad2211429043e182810f060d2dd61b9836916f12cde2ba878c95c3285456a4a8585920b3c5d6408f811e04ce099816e94f30f8c0a292129213242416682d516dd242660382c91739125e24b85e50bb621f4006811b1606062409f8583247645fc3be87ed01e6213c4348909084a2fe46f182cd05c63062538c41515da067461a4a5788223cf251cc04501620a3459b8268945f1d7c887867c942b0b2456f49db882a270e0cd840e908b0c2c42281e6929f104490e48ff8bba33ba475c11b26c122be1c1915891430034517488b823621f62ed9214902b019c07547eb902a067a3c7c4ed25f11e2e2bd83eb0ede04fc6ad82bd0ed722dc8cd90b08c970b5c50a85f28a6f1dc40a2834510a646bc8ab853688f311e447e890701e646bc29bd19b214d125e1f383e317a10ca62a192c085c71dc41b483e3028a0d243c6842519a2068a03fc36906ea2b9a02cc57b06d24522006c00d0a6e01fc0f880592522164409888330bb617cc8de864b15c205c40a5816f088204e419489e3218501fe02c807f18a607c600685370b22176c2f9812f243207c441991bd25222e8c09c8d270ed6125c86b91cd19f204f40a3816f1a9a0d8c4b6832902f6061c86180cd0c3e1b4c14d82c313860f8c90941f1801a14dc2ed9219025e01fc2c885f309d60b8c2888515019234543c58c931ace2eec36481f08f170dcc1b48b7485c701fc55441f198da30743b8857f05c501fe00685370b22176c2f982d700b21e143c5921923d61f2c3b785150a1207c453c81810f5e1ee448a807f095e31420f8c3fd03e11e2e00685370b22176c2f982d700b21e1450a8537001a01642ed91eb0b2217cc16b87850f9614241f585d70a42295a3b1c3eb0ec51e262ed91ea8983226c4509185111613043dc47638ede24442a1878a8e7704bc9044717851a0f1a346c26f2575115e32384568cc720cc22093cc8c3311a42838d348a6f2abc00685370cc631c4097868d0f0a33dc30c468d801a14dc3318c71155e04bc2ca80930a2634dc34680470945198e02c800d0f0a1f3429b86630336497467888af081a3cf2331c9db13ba2a1462180930b2a16be0978d968a6f1e1402c87cd001a066c2398c57252204bc5578c911a2a0fac22492ff173641bc1b98763208114c63b791851aaa357c3de44ad89f648a2006c059001a107e0ce8a35033a4aa457f841f162214dc3ab8ce11616112427d86730afe12b45828463090621f456f888d0e7512b69548aff1616112458884fb0a16356220fc537033a4aa457f8de70bb6066c3c291e30a2a285c2f983eb1616155429085d7089214c45768181083e16bc1b183730f0e12b42578ad5160a0bc42708a39081e1c848364531a5522bfc3c28a17161611242eb85db0a2a17cc2a8857f031203240cc811b0a62226c8c292b50f52372220fc5d70a420fac9548aff0afe253c4a985db030232cc2d78915123a12b4257868310da2c149b18a7b02362b7c6bb8ad7079a0b1420f4537833a4aa457f857f1bce1fac588867309f61e3c1b98ad50a6e2c2c2eb84490a5e228434190d911fe1e2229bcb110f1e0d8c9548aff09f619cc2bf85db0f0a161436e8ce10a6e04ec3b5844721ee2b8406493050cc62b5c47582c30e2d1e3e9548aff09f619cc2bf85db0f1e2c2c2c28a710276338c58247eb833a4aa457f857f1bce176c0cd87850a2a285c2f983eb161615442eb84490a5e226c8c28cb3256a2bb43d480c91b911e2e3f5878a9bdb1b0425b4deba30a32ca6f3c19d15ed37963398cbe9bbb16342348503094535862219122900b0c346ee419d9ac206741ba8189027e160c2ed88049bc70f9c1628424900b356c8bf419d900a06726eec381066120169548a86833b2a1c0ce86ff0f0a03245d986c90f962a320cecd61150e06242ed8199017e0314094880506c60ddc1b789e518b22e346098515061a06742f948058312176c0cc811b19e204fc2c18c4527562014341815318a537260c485db0bbe1f643134dc591fa47826bdc50308d2163499e8d6c9af3112461d4d6f9af22ac26b0cd6106ea04fc2c182550ede0fac3ac8cc911fa200c3ab878d228e4eac6708c3b0a5a29fc95480c918624bfc6ee84811e7e145461f4d6990d21092664c3750b061dbc1f58cc899c7118c6714d61827e4a146154d5f819e1b7c85c4d599e7e434c7a34d2f9152203a66cc381208129ee285938694e3142c36e4a1984e23e6a50bd3b90dba285628a87ca801b003458747d9a1be05e223cc77106d21e2a171c6731ad101561ba88b50efa214465f90a90b62451c1a283490e9a043418588450fc900365578a711ab229ec1d48a711ac222bc1ba813f00aa09bc67882e31432285460f8c0519221dc466c8a17102221a42d892350346108408e811f02fe035400683d2868f0cd43228cae80ab07f45388d61115e0dd409f85831432285460f8c05177a1dc41628a17242610942d891470b4e05fc433886901e6229445a834700aa32fc23c87d894f729c46b088af06ea01640cd87850812357c6978f151e7a0e9c3e982e51ade29ea697c19b081222bc1ba87851af60e9c6978b8120762f6416487d305d640026bdc8af05c630f46b7c375027e459c60f8cd910213586538837500b21e143e68f21070235626afcc3d1ac22ef26acd2211735) (ReplayFast.packedGroup 6 0x1d643b5471781a61ba493945e7808a1c5a1f9c3f318150dce1b985e6901b0dd4441459b879a166a32ac525267511e623c8aa68b370b142114537a66a0cb223cc0d914dd0b8e1c1832c85ab07146c9405985c60da42bd814507c646e421280590ee2107c16a82d308f217ac2f785a10e26203485344798ee2051445b88bb01e6213c45a92db03460d243c683d300ae195ca01886085c715ec23c836907c614dc3a68145237210943b882e30bd6428c2f785a10b36429c40888b510a2229c3c6834908ee18ac32a820b145d0b8e1b483e3084a1dc40a288b7117603cc42788b525b6429c0d182e306921e340be8057054a0b3c32b88448b6304fc2d8452f8ba614ba475c6990941220e2bd8673110613fc45d88eb226925f643888d090bf217c413495186ee455225dc1290975240e2ea8902929f17849e986252196476a4a6c5a10bd1243e40980f3112622dc9da48fb88de23ea342c5a9099d0e6634284a486030e244c2812f017e0c02047c399011d24362af814b23ad14ce2ea853292130e0c097816e91fb19d49264487838a06fc196832f0236121a470c1891941227608d8db8911709e476d486590ca3c82441c4ff0bdd21ee2aa84e290cb2e74780414391fa050c4834863a16a48ec2d08d7e909b0f4c43188e08f572194417476388c64f4445b888d25b91cee987886a8dd71dbc330878d0b3e47b2330c76f24a9034609380d08c9705141f181a2828746148d781428bcf0b2421245af801a2be2298c6990fa1106e1048256882f105c20d8ef0891310647914455838a070c1e1441f87ce469203fc07d083e27944f18af70a62314c03f8c590b5e311433984550b22312c27d864b171a02441cc8d15011e05dc08d81270ad2052c44e802b08c63144285835c88ab01f403f8c590b5e3114339845518261dc42988c530aea107c57b8c570ba6179c45d88b511021e341b184891895192e03f807d18b2115460987710a62314c2ba836d0cea192a2d7c07d083e2bdc2ca809313c627942d7407f80fa1154609841f15ee1984622807f171a181e0978d1480ff1dc403f836d0c0d198620f807d15ee115460987710a62314c2ba812f19ee4c044878b8d06c619bc325d24d0c0f23f4427844f17cd115603e853118a6107c57b819b0c961644625845518b2181c6228d211a3e22ba22ac5911a2e2e346298c4b029a278c4f285150be616d43308c450cf20e0c69088af00e2022c040811b024e00ac663845509da3142330c0931a41192e20f807d15ee14c432544898aea4a8427c8449023634540b78b8d00e21222325cc5318ae181c62285d30aea04bc1c18d1502de2e3462580710cf213e422492c90bd1181e04985951a4114c620f807d15ee278c33144978b221454945445586ba4f4c2b381f706be0d84186840e889f05141fc9226883f01f420f8c5702b6379c625441f80fa312c6c188b7230a2f9c194c76f07fe361a180c4bb070605340b78bab0cc109561dc87c9086507c66b08d88821f0e4c1768d4081ab0174015407f8afe4bba03ec0d500fa1e24087807f00fa125c06a407d81aa1794087807d082a066c2068255073245340f84255821e035453883cf04aa2b9a06ac0d5021f0c0490c807d0602043c1c084150f0a1f341948b9d1e020c34097873b065a2cc40b7432987d61e1420a87cd13863cf2180c301021e0dd420a841f16050c06087837500fa0fac3b784150f0a1f345878f3d06023c044ed8adf065222dc8c287bd0dc628d41788b108653428c6788b0a8603043c3c284150f9a2e72087c07d070210543c28f210f960c0408789111dde04fc1788a3486031e1420a807d07023c843e6925d0b22023c22a8d1708b2046478b41919af230d208ccaa9152a112454f410f80fa0e0408c830d021e04fc56f887b058a0ca456b875707a9043e03e83810f0a105479087cd0ede0fac19b811907520c34781810f108621740c882c5083e2fe20c8c76f07a6359208cc41500fa0e041f589c31e2901f603e8b75023201f40c88b79079e2e1c3c4807d16f210543c2819b074e10448a64191823201f41f5876f03221094488888310ce051433c9185182e1ef42988c1b0dda2f420c8c2c914de046420a83eb00fa48840c8844f0b221e1432582c917a21dbc20a819b028a344c180894e889f046420a83eb00fa179422783cf03e307c460c444f8ede1e146078a7f028a216c9938349142e22d41058b37187506463b7878515ce28d40a2885b264e0d2450b88b504162cdc5854143a6d24ad208cc07d01ab10540cd83eb0f0a1f3452b40d18322046203ec60706e60dd456a92190c0e0dcc1ba8ad524ba2e642ba898112fa0cdc1f5876f082a1e143e68b9b2146174c45b88b9121a03cc8c28d550d062e1c95a87bd061a16b43d687ab1e222dbc0cf810f01a203543758143109621343f1807d119a113c297460791160fac3b784150f0a10946ab89110ec6220c433886b0a8604fc0a1862b230a35548d792b50f7a167c3d687ab0bd6181c1c18f2124321f32303c6530dbe033c19b8b0f15aa2bb44a689510cea19e4186860716222bfc424850f21720c1478484c91609222e50a888b06e60dd490c8ad49117285490c8a1511164a142a1813f12120f1456a91cd0cf22bfa445ca1515c2160c9108d5b170e200c445923a942b10543c287cd142a2e7620e8f30942b)) (q (ReplayFast.packedGroup 6 0x33436d86b114564b8c84590959dea09cc792508b815a422c73a8e931dfa3bfc15c852d1805411e31b9046a11709cc74a90831e5d41d682490751dca09cc79550838a5a2aa283ac28104ea3b6a839ce9114563ba482392e31dbd412676a8efb04f63bc2823c52d006e1e660868798a08b1a9c65050418d4e4e122a3c3eb115515162a385452161203e48a880f0f5e42ec8b3503b86ea355a81cd2990ad940de37692a29c0f381c99850358eee4e32819c5dd02624dfa808d0b7003e009407750079b0235f419d8d489a4f1dbc6935001810a4e12267c1130dda22dc4469185257a133a7fec13f114d3fe62cb839d02e932b60a48cac99f3165c67c4fed87fe06827f1c3e90a65244609f837512213c2609d90ee90fb163c3e546bba4c621f225bc6bb096d35a63be8d689e071f2c16b4b198b26463a472c5d509de3c0a1a1c18308063c220bbc597017e03140bb8081240204940a391a082ef0d0c0bb47bf87ea1bb43d787be8cbf136c37c460187ea0ffc58c40b5829202d2249c82921ea439430088e4848715842aa85690ab6197c12184930d413e867d084fb09da2ff27d0cbef09e22faa738c76f0f7939067f6847f1c81389e23f8fa08b373b5477882771d51107e3718e71083d049e0a381271c4d0df6110837c80470f6c2cd401d803a008c0774fd9829242da52ac14d06c205dc0b9806114a93f5e07d85a29f974bcc1254f97825e4c325e2c14b00c50fbe5e98b2b07de2f121dac3b5055e0cfc5e1490d828e243226cc73d05f5069e0d384d8880f101c8c14f7d8bb643427b7c7c105ad33067b7936f19823f2a7b7cf7d1f2e09d47b7422f829a0e548e78dad0aae08ba6b2c5651ac93f4e0978dad16620cb24bec58b02624ebc41991770bba05bc0b99367008235921bec709083a19ec1be885911a9114e017862b08fe14b4229897d0cfd3f1e15386ee9f1b22348c291250a921eda784c5db1e113dee1ff876a9e7f100c2194f098332044609b81109b7336e40d84f038dda12bc9e793d488471cec2114e719156219a05ac591016a345a737c7c122d902d605a81ac85830b042f54e639c6a032c06191889ca316449454e39829238d60978e27873a4682703c4b5116d38162bd91e5196538064338b75235246141adc54106b537f620392809bf7102c9404a3b82aa4282043c14b010e43020b1c14106de058a096c367025927663b7837522dd25368338f9b04f23f9a244c94d13b222da20cc55f0aa2429220bc4890832105c789453d947614f48da8587259d37d631b8df49bf312f423e8450918343d44604df78b2217e236bc26f0dad37d6296912122161d82280c703099214026f7c3b31e460eac1da8eda87670eac1d78edc839f0ecc0e7483990723bf49cc8e80907320e415682bf1d7920e673a82a71ce1004600c801101391e7600c80110131126e3ce849b0d490c263a683088ff7036c3fd883883c70cec0f14de786ce4d926dbc5951ac200ac04384a28317062c0d54cdf8a16337a6b5c0d907ce06848e28d6a824304340904d419a8236dc28f4de39cba11fc82b4dc9804a005c0664d418b26163c28f4d378e121c3c84a4d1b89e2484212cc4f11a3501ae12c806a8c0734dc6a041e39052210c0f18603061136e62cb83a3016b05dc0b9805d007a02d2438c14922c206ac084818b240119f6314865709021c3433e48278c5a1f942288871104d366e75682711db5364e0a48dad216e03dc98c4d898bb64dfa35fc6bf04d535fe2f181830ca9134e2698d79a30e32ca269c57b0bdd12d6446918509a50e1e95c86bd0cce43a437e9141003212d40fb8de1070d359e1c4921e9acb17340c2890c9abf060c96581aa9ab71384272847101d53566874801903ed355602b82a503cd35367bd8f8d04163d926a0cea91d56088475a41af830606ba69bcd37042e084c78d4d379df2086c7774d318eee0d22694c6bf04cd349e1f4934a9a43105403f44d587c24692227c77106da113a269c4d509a6152495e4cdf81ca337c2da85b909c615a40d54055916e461465988c310da213c45d83750ede05041f283490f7a109415380549a3f068c0d0854b0a9a16ac2d684d723d21efa68bc1490361260613d88c09197260466243a18742232a68ac5db2409344e28a92aa99f30e74653d22b0316329a29bc537066133de1f5890e973b05343bf83911a7125360c087af24a217ba487d18501e62e722a1c1a30342150c4a6453f9026243c449853f09a933be0c48d288173172c05c452f8ae214ba0a9c57302a5338e07b8d3099c3165467c4cc78d82366a44ac4ed1129328606293969923053c9d14c53847a447245fc4ed117d27660c0918501e61ebc4ec4c4387fe1b8c5bc4c23816e205260ec0d914d9306e91c8b3698170fac8c94b9d8342068c2d690ba97331a5c3d24b79916e22ae07991850f761ef42d688aa96eb0fac433886b237246148d79369217522f633b88bc966f22dc2f64b058f42308a3cfc3850f3d276e401877d01e622ec4ed4ae1a5c21342538c36b1215295e2e98c94945f0ffc50bc6e3057a1eec48d8a15a35e455c4edd1710b42496a3d0c57d027e0ff43bb924f057a1684858479f8efe0cbc3cf87a10c8615642c9835f223a47624e1c69509492606981891a90c301d4862484587fe4f52408c13f0345050e2bd81428ed70af409f857b0ede) (ReplayFast.packedGroup 6 0x1eec85182ad121e22da155c15507d2067c5de8539080e2eec5d890a30f5e0aaa3afc367175e1d7c592840717621ebc1ef8bad02aa067c5de85391776428c155c8b7230a1eec1558a630f8b039485b475f9312262c1b38baf033e2ef41f582bd142a246c29c84bb0f762eec36f90a3116e243c0678bad0556298c28680c511d915362c787c11731067e531867f0b1e344c5df8bb72516142c5dc875f0dc2438c23192d31a36225c4498baf0a9a205c48c87bb0b5a1ebc5d89173033e2c923afd16b0f8a2ecc1f48bac8cff19fc5da475da33a003459246c5a39a3c0a340d20f0f7519fe9548a628cfb0dfc64446699d96086c7524653828229c2255c7dd065d10de179843688a70bb43f84159803e00a40ac80c688a33efc10b8fb886a304bc16a4323889222fa184cea5042e3b2a17fc34d106d097e0fa8cf303e6185c00790c8846f185435141e38306357c0218198800b222c00286c51b35029e32092ce800f029c15c84c90ff6097a002c1e3000e001413a827b04de3c947788f130c9e43b451581fd0476089c70b8f291d86195c02982371e4e120433e88cf11ae20a43fa81e906763c1418f8e9502be00bc03d4237808a041c97180cd12021774057819883c7001c002827504f6222c362826f1b363c94778823721d906ee2b683510cd100de10681e2802308440084007800a09d413d888b0d8a09bc6cd8ef1008a001c0fe82390476089c70b8f291d8600441588e77015a03e406640118cae11fc0198633104e1f9436493e8800f1b144458d9b008a001413d82751de209bc5918ba51e523cbc0038e9500223c4c18d8f05021a3c4c01b852d0c6609bc798842d03761d849d68874837711fc23d8e171e4e040c39e82fe80233cbc2968787037611cc23f8e17020600420ddc0371be900467978787013a028402f80611c6a47cc761820f172d001e13d82751de22e94797826f008a076c3048b231e520c9418f8f131e0a001c239847f1c2e040c09780a0800f1d343c3827b04ea3bc4319826f0022385c08181bb06121bfc17f875d1e6210ac4788f231086001a184c681041e206c76141bb8e9a18cc21e86ad0376233c42188b1000e194c7918f2d22663cc2008c7870c6600cc112801108a21b243ae910f0d01004643a88f70eb90016445826f1d4e004423984531dbe001476c8edb05023b5411b875f064a3a42002c88b1d4e004423984531dbe18cc191867f1dd209bc76d804516460a040ed8ee31daa18243c3875f1d220c7c76b874d0eba23c447c8829108621dc2558ebb0fde114400280330612383c19b810a8fdf222c753801108e6114c76f8633064619fc774826f16463b8c3c38edb008a0a0476a875f1d220c7c76b874d0eba23dc46a84bd0d923b843408107044a0334707812f0f391d7e5918ee3006e1d7a33fc26f19510c8e2298edf002211cc4458ea703fa3b6c1408ed50472089c7078ebb0066014c33f888b1d4e3b6c1408ed504763b8c1138ebb0cae114c76f82391c1e07f41918ee88ec300dc890445391163a9c137864f08a6383c5158e7488a71fbc76c888b1d4e09bc87681fd002211cc3b08ee906560c847488edb1dae00bc0af8281021a3b541138ebb00a6114a3f7c88b1d4e09bc87682371ce91d864458ea704de43b43b08ebb044e39d23b0c63111163a9c13790ed03fa004423980530ec23a44017815f00f61fdc4598edb05023b5411d8ee30f0e44a23b0c63111163a9c13790ed03fa0044239831f1db63b5c140833b1daa08ec77187870cae234c941401191163a9c00890f71dbd004673a888b1d4e1d8411d8ee3044e3aec32b80111c1e014c11b8ed903fa00cc23f83231dd219fe19583211d223b5c0af810d08a701ec0f187ee864711fc314878708a619fc74888d1063e231c1918ed68ec3222c753826f0ec22c8c77147618022383c4458ea704de43b476f847f0ec20c9476c822517211d860088e0f11163a9c13790ed1dbe11fc0198e751d221d7e8768edf0c662e94774852d224221d447b87610ebe1e1c3a68ed906363b5a008c0111ceb3b541408eda8023222c753826f007e08e40818011019905ae02f816b013139ce08382fa8fc304343f04d9b9d4e3adc13d8eac99ff14b47a24b1f963e222e141888a963f3b9413b8f2a945700fc58f48d3a7ce19fa3eac13b145519ee7a7847f1e85166e7ac92f11e9d0df67af8f550f0e3c82059c61b0db5029605280b30b3609cc6cd40b3814a3b54753827d1db502961379075008a19240668187014a02cc76f88ff08bd02ce052826f20ea011432480cd1db61b6437f80ad1ce63b540c38c9f03fa02cc19583271d22066476c86db0bba1ac46068ee70f0a1a5c771862d0ca619ec1be88cf02be20a47078ce504523aea059c0a51dd209bc02280cd20ea02cc76b831f1d2228ac84140b39dd218dc67e8cff0166061c324826f008a1b6c35985cf032e41ca052c26f008a033483a8649014a065c46982731a0634043ea48d38c9209bc6868d0f0fab426c35986da814b06ec1378045019a02b40c380a520ea327c0fe86490db21b6c37f86a90d62422c19081990bba2c5c60687850d2e425421e88d31d2a39dc7968f051e5200dc086862d0ca619ec46788290faa33940288ec30452385a469c2731cea3bf47768ef905720ebc316865304be19ec4698834a11741d41378649008a))))) (q (q (q (ReplayFast.packedGroup 6 0x17142df856c890f15e492144538d5618d436588df212d113636886ce876318ac23f8760860715648b641b98bb617da0dace0f1c260ebc70b41a5815a06942d141658f5e4ad48c393b6802b005453740e189da118c29085d708921f7c44390bc802b100c00a8bdc804f1b847ae4015802a009c8b28c04804f00546028d1519be1ebc01384050df2302460383d70ede160c95a8917123222d4428889301c210a45e8814106de23f465f8d3123c22dbc33781dd08a62fc2070d37302ca03845e48de517d105965e58de517d503862c186e121c62f1c1b788fd20960e4c5b3402781c22b7a00ac1b502ca1dc4070840307ae26cc4d8801517f2009c27784eb272630020dac1b502ca038420183d715be2f74604857d0eee494c48d91af002a2fe401384390f8606e200ac2ed05ce00520dcc4eb276213bc4d489ab27262ff20dac393036a05962028bd081c3100c20283d703720e540708e3903c205945e18bcf131a1ebc3b78575194e16444fb8bcc82cb0e5407081b908060f5c0b285d30ae240d45ee4165872a05920f0c39506a106e68198c0282cb052485b898502ca269497492eb036b032400a41658b22470c72841258372196446640e18292481c0f081b501c22fb45fd84ed17e503860f08149240e0384179812517d613dc5f7412589fe13cc5fe40e18292458490381e102ca0c0c275887101c2481c0b2830301ee04940b74303932a13cc4ce41e182921f120dac4eb0292481c6fb87c71f422fe20b2c99709e6267a013cbf917ba2b7c2ea87af0cfd005620183d713661d643088015124625c44c787770f5e26646c98dbd1282268422f814106d615dc0138429072e26b4929866102ca245c10288511a6105960df81c51f1206fc7cd83af2779009e2eb85770a420dac0a081c3037e06d40138337090e342c44d88a30236213c3f683450692059418181e100ea0ec410184b1089a3e2a3accd93018a100c5ee86a707ae36f456f8c030aee2fe42eb926303062fe43d787770332176c05f8c0525321f141878c008d773c4c74a815f1c2d1a061768dc08cff15f49a746638dc23e322d8c2cd0d01153648c88930f1d14ee6b481668717118c27a86e127524a4a1c3c20120090c063bf838f0a990aae0aa90b6833f0dd466d408b81162b5c1558bbd033e2f043b78301176235cc1c58b2486030c045d7853b17660aac5de9173164a10041bf830d14c64d448899223078648145d68387177e0ffc3718f3a8a770aac5de819f17821dbc1808baf01162b5c1c58b25027e488491283eb19922d7c5d887590eae200c402811b0b610e2e1808baf02aa0aac5de898b131212ec2ed8183216e066409b80ad0056038453142ab81162b5c1c58bb30a762d7c1b882ab1782198c5d88a851aad198e1808baf22e60aac3318bc085570e2c5d9808b15ae14ec5af8371055514ee1808baf0cfe1aec592853b080e2ec229dc08b15ae15f41c58bb30cfe1d7c5df853b0bde22dc8c2919f17591aee0458ad707162ecc33f875f177e2eb41f38a168cc7198c592467f87162ecc0458ad717820dd42f28301175e1f349634663871601fc531438b94c6198c5d8808b0bca0c045d791970fde2f041c58401164a2b5c1dc8bb7175a2efc6218d828cc70c045d79197164a022c56b813f232a4a142e987dd17810c061808b2501162b5c33187a11779198e1808b2501162b5c0a0819f14c619fc5e0807f0ee20dbc89e8b5f07263c843e38bbf2472371229dc4fd176d0c0629d8bb106020d8c53186a70306022c56b814113162624929891b230a46bc9328bbb0aee428c8bf85db177914ee180836314c61a9c0458ad70282262c4c48cf10d762eb45dd8bbd018a428c06e88b711860f5c201884f230a21b45d98d31084a1ddc15387bc8603022c56b853b17821dc41b78f2106021f3429d8bc10ee2298c0458ad706de341c2c181830282337c2ed867f1772118c452917e8603298c4c58989018a2eb406e8bb707ae100c1808bb1177a1ebc66f867f112a2ee229dca63033e14e45de8bbb2146230c436830101162b5c5d983670ebe2efc26a8bac86032eb40458ad70282262c4c4877707f60c045d89253122e246c42891af14e22d7c1768dbd17762edc998853309d64e4c5dc4301975a100c9c48bb701ca14cc5dc408b8116298a091c1350a75022e3318bb301160c045d7408b8cc62ecc0458bc1074626244c5817681170cdc3fb8bb50cc62ecc3ae8bbd131626246d686070102022c082810316be32845db84590cf22eec27c844902451fde3318db11765198e3ae8bbd0cc61fdc59281491bfa1f145d68bb7175e2ee43fdc7771fc51fde3ae8bbd131626249e68bbb0ba615c420a807f249e2f045d7814d07224644903811b176a4a845db47f18a8e45f23aeca63176e067c5e085e5131626243ae87f08feb16443e3916c8fdf2c945de8ad7268e1daa331c415131626243318bbb0fe22ef43f78b250292369c7ec87c50c0e33e45da80cf17722edc5af924917811fc60cf8e510a2a3c0a3f7c7f1175e04bc3f747f1976206041ee8989213e198c5dd47ef882a01fc8c88bc08fcb05149938d308fbb14e45dd475f8ebe0aae1558baf02820f943bb819f177a14e45dd8bad214622dc461884f230a21b41a487bd054e1092155cbad033e2ef42be83e905562c945ba82bd142a109429c891b1776) (q (ReplayFast.packedGroup 6 0x43c08941618ba62aa2089c0270726465c016861d075200a431083190882188c22180250c1e1f243b6843902c20bb4255826b0a3612845458d2c821f009c01683a9004a007c2ac90b701de043c6de86210c1e1db40148621232e0c6408981830bc614940cb854e8227183c00b80c903b60cca04bc027012e03861ca8984804f094c21b8113090e03840168a070c3a185c28785450ad61bd43e880268ad7261c3f689248a8b00344fd898712650f6e1e7892c84a710dc08980e1005a094c4df89871259094e21b8113090e0384129802d0a1e0f6c6f588668a1f24dc4c38a1087b70da41ed892b130e286a269d3b3266227e221bca0704a610dc24343db87b64692089ca0704a6121c089843789a613bc5014113890e038412984370226252c2878441231625e41ba8d570592269a287c43701c2044c49a443781c2473446c893482274aa422080170886007c2c681130a1e10da243c02d04a615145098a0701c2121c50690a3116e46143d783df27aa26ba2a2c02d01c24aa449c451d92ca134600689fa81c300b451184d11436188430784d1140e00b412980e10fa61474510876d087e110427b89f5141e19cc998907d212622ec2968ea3025e254c1ba93608a3b28840168a230bba14745d189528a3b17741ba8a1b110627d227ac84910e913462ef83a90a4a176c40285e501c200b42688967143a00344fe44d184a600b450384d113e2200c48c889321c627fa268ca0709a2257c27a8ce912c1134630e80e10c2e1bd4016843f09a2281c33986e11ea113462f2800d13cd06f630e860f0da50386129802d140e03840de802d1272176c31083a90c3a1ed46bf85e5002e00a4012801f1406003467d41bd8a2a177c1d48525037a12bc2ed854f0dba1ebc0bd818309a228342a2896889a301fc4b741bd8752177c29285db0a9e27fc03f818312c10386129802d140e03844f889ed0af632cc48d91af038e279a070c0e1037a281c2bc81c7116e223463c80cf230a175425784f304a600b4268851d24a6270228ec51d055625a228ec1811ad626ba268c5791af2071a0deca0701c2094c01681bc89133f9c80a827520cd06f6279857913fe37ac8cc413d827606f2070c9fb005a281c1298a1301c2224c48c8cb281c3284c27684af08c61344067800d12ca42dc509857f0ab204f40aa89bf0ee203846518a08886f02642514253925e00b44f0825313ba10dc1d4880e84a700b4503851d0912094a28ec4ef13ad12262ea89d684a727843b787af0af6094a243c587194510de03f895c876716146514253a69e0fd44c941138882110c2c6850f11d503b679183b31e0d00b601684870226281c3d780ed13ba2514497857d04a6257421b89b70eee0fc44ee8a0713ae17549c789df0ec221043f7443793ba1ebc0aa867f0b26275423184f3214242dc1eb80cf206e264a129c02d022603b44a284870a3a2772076c0ed0ad6094c4ab91971319094e076856b04a61984495857d140e10dc2448015035e26ac06784f70dc2381c29c89a2886f0fc43bb87af086e258427787ef8baa4d3a21bc7c3002a0e5c21b466181da121c4d3456b84a603b424389a70a3b0fdc0c0857d24b603cc40b88b7123a281c3ee87f70bdd094e076802d128503b607686170c3a1bf40128a07090e007c28e80f504a50ac630e802504da185c00f81fb08263a347e282b11fd5094e376851d0c3a0ea4012826d1dce3a0412980d9273625541738efc8a3b1bb41fa851d080a3cea28ec6ed075218840148617003e0c640fd83970a3a3c7c787833b1d9d14764df83f50f5e23944de40ed890e24d450383f50f5e2394499409782924042016c097005a03b409783a3075200a43108337063205bc196833116621e4c21c40ed812e0e8c1d480290c4200b419b83190b2e38d42b581490f463f4c2099178812f1984089892e805b1984089892f0cc2165c24383a9140e18740128617003e00b4496871f0efe19fc3f780ed04da1bf404b851d1032281427984f71521025e04b869b13d120666f88cdd1ae21b8415c8a6a8fdf1f0c97b402d8cc224b41d18617003e053438f877f232207dc1af831f00591986089866113c9122600b8029004a007c67d4487822645944f24113890e254c24481130bbe1c7c4e244898fde0f3c24445458bae1512089c113090e252c3f7848900f232723f7c113090e0ea43f7894b101f178c29285db100b060c2a74489940e044c4b28487127e3dbc4b3801f004a005c01485df0e3e25641ec84150752187430b86f5081a1b8479d4113822612244b7480387be1f72244c3dd140e122427b87f791922882089c5e3090e0ea430e862112a61ed438f89c524a6246c8d781130ba235fa089ca07022627d42f684eb09ee23244108ab08fdf178c20a83a90e3e37ea3f6c155202115161ef880f0a8a22a23b0c5131031121e50383a90c3a18843b087af07be25bc3da8d7f0bb6286c50188e51365121623184f3090e059c242862d06e222b23efc1412622494a3b0ca0707ba46b440b891d0ec21f763d792788ec346b407988b70a721d845ff8a1b214617bc4648a0a8ec3281c8d68817123a0f743d787bb0dc21d7e2c78e6f144119562ef85db031219523aec4491ccd01e603c871e82471da409147599fae42da091c58b02451b3e58f8d9a8cff1dfc2f18155018d19861d189848963) (ReplayFast.packedGroup 6 0xa9c14e8ee681ff3b0c77882a71e59035e79c8f0d1dca0ed476640c79eba3d343818f5a812f3ce479d87031e6901f620180e5271101ce06c83e70341009e03e81b319e201cc0138097036618843c2860f0eda19f499f89c4812f025c01384d100e5025e0d987890c4201cc3c2860f07661db40d985df004e066c30b867d0f0605642c680c71a2a03240de843f17b63d3c04b859a818f009c03985e5001a24ca03ec0c7004e01f403940c780e6009c03f892e80f316348b6402792de009c03c80c7101e272a063c079143625bc8b9896f031e01cc3c28a07018e156406b85db22da19542f987a909d61f2c9c180cf138a288437082b11232224c9bb8a0281af035c063855922da1f1c4f240d7818e156430e86210c2e183c00f80d722da176c2f9873d0e4a06a40fd88390671035e0398415140e1e1430e86170dea1f2c5308f5c818f01cc3c2896f0bc619c42c2858d0ade031c50390ab07ae254c50789c513661dbc4fa852102821bb423188a7122e39c2063c96f0bc601cc3c28149018e035c2c8810e81af25bc0638cb5029201e42f180730f0a281c4ee876f22e619c44d3859501ae1bb44f6891911261e3c4fd40c792de01e401389cb0bb6185c03987850292178c2c880c70c421e0c2f981830292178c2c880c7004a007c0d681ab069e03bc07f92de82fb224448b838a80f325bc0be8073004e281c0e38079138e465c4da8771257e264203cc403004a007c9c480ef038e100c9c480cf04d61a0403c826d086501e60e384030d024e24067826b0bca01e4179842f04db0d8c039857b140e2104269876f116e22ec25a88b50dda1e344b98679132d09ae8e485591945071e0398a07036624f4201938923921564135866f0af61e1430b860f0d021a7c179842f06c61dbc3c68907235e071c501426b8882110c25080ff094d06ce01389d282fb01cc503876f140627947f189b281af1bb41f487bc80f328f4039ca2300e61d7c49e861d0c2e1bfc37a8a070dc206f40648bdb1ead01ce50d8a23127a01cc03c80d7140e009c277817d172a10d20bec6ed1321035e511893d00e601e450384ef0baa12bc0d9826b0eee13143bb81b301ae13bc2ea86e104da15f40a085e9269e22dc2d288a508c605f2136c0d704da15e427785d50bd222dc4468c79019e32b44a1426d928626ac46c899684d7035c8b9898c83670f5c06b84ef0baa4e248a58943019e15f42f488b7111a12d463c86e102fb09b44cb40d789de175437680d30a660f5c9c480cf096a2cda069c4ef0baa15042a485e925c2449203cc079140e13dc420876113f901e601389c9140e187430b80d313fa1d844f380d713ae1bf44cd86ed00f1035e9e888b7111a46144cd86ed07d21a149ea40d3804e2724503861d0c2e1bfc37086f500f2275c4cd86e107d2034c46585ed137a22dc0d980cf0969034e2f2859f04d501e620191731e76266c1fd89bc80e701cc4b780791336281c4fe84f7061d01e64b786210c1e187430b8a0709de12aa039c93d1446281c3b088410a1e10dc5038027144624f43b088410a1e121c0398a23127a1d84420807913ce26e42ea8c1a80f3281c3b08841061e4f4445b9239131901ce3b086ff087601e42be813f0a8a034c0fe830f0dd21b9c1f582bd0bde28544ed88b7117222ec48d8cf71816221c4408d8701ae133426585a102fa1dcc4cb8921133612141f080730906112c38b40d3827e15f421d830f0dd21b9c1f582bd0bde28544ed88b7117222ec48d8cf71816221c4408d8701ae034c26684cb0b4205f43b9854f12ee25d448f83e1090a01cc939844b0905153e1b8816700ea265a03cc0790a8b0c3c4c9407980f20c3c4a144878ec21514243830f1321121e2bc87c305e6121c2ea81c7116e223463c80d90a9e10e41d189428a9f1f0c94f83a1080225cc430898c8a1f143c2a78763090d153e3b08545861e265a287c76112c21d8c4af44bfa7a2151c45b44ab861e0ce2243c30f133510de3768956886b175425793cf1f1a1edc45b85410bd10f86456862d0c5212fa1edc3e123550c3e06c86ed07fe14fc68f42b18dc21ddc3db426d8ec226aa0ebc0d91fd9044e3998f4c821f45cc338402d8dda0fec7464027805a009c51140e18ede15ec3d78a64812f0e4c04b86730cf225ea04bc9ef0cea25d2013c097004e1dbc6b98952804f009c07084411066025c1ed9219126a075c5544097804e281c087809702261fd44b2826d09de2582136c4411066258c3fa89650ba615d43d7876f269e0fd44ab4113821e025c089893f12ae025c3b78583021e009c1d48a070c3a009430b801f0f7e1bb41fa80f50dfa246c15891af06fe258421c81c70f8e2592089c02705e6249204bc10f004e281c04b8113232e060c2f183a90a4a153c3d785d10bba2c1c3b789c51436280c1f8830e84d7286c4728a0284a73f7c7e7827d1ee506a6012801f01f603ba089c027003e176c3e3811322d9043e1d48525021e177c2ed880512dd044e2fb85590eb1043e503810f12ca259c2bd87af0dc24a4c48d91af038e2582087c027005a009400f87c9021e06bc21a80ef0c1e187436983a9005218848cb8319004a0b9c1368bdb1a89043e30e85e3004e465c089802d04a6185c00f81f9021e19c437a80150352109c41c42538c2e044c016860f0d3e043c31087c919461db41be41139b7a))) (q (q (ReplayFast.packedGroup 6 0xefe05e83be89870fdc3ee44b58de623ea249c4f927a10a860b082f1011a042214bc5b90795094e12982a104ee0a5a150c2a11f2508de3068236873f0e7c975445387260e2a1e4c20b054a0b742a2438780a6195c9be43799c8e09dc71d433f8aaa155c3364161888a0582150c25304e63e0214bcfdf04e24032121c243052e09dc13e8ed4852f3aa41398ea684873ab476d82711de108f638c823d1432405211ec81d04e63e1a0f4c443088a138401341cf9982073c0f4827305023dda0f4cf8504f63db20e7ccc126de0a0c6a541cb847a2c8a0e4c4e125724ca427141b18bae12d20b6cf611ec609cc7b3416982d23edc1388fba82d309f413b8fb4800f1abc00341618886045c01341438286482a0a3cb6916da2b043b58b14822f14342714115800a3c7207ec4fb0892130a05ac0051dc9025e25782a080f73d3c7a1847b1e91015e0c483c8806b00d43348ec0806b00d478d82011d6900d6102820f1d5500860b981471a1500760e4801d08660b9c17080210802293417082e7039200742198021080a00d451b862314b249740b091948043008401ac01d05ae188a010c0210392007421983d705ce0ba417089271252296c3118a4b14b21ddc9a5891b235e428c4be8aa880430b9c1708a48803b0e1c14b82e1003a0cfc0108ac107ea0ffc562917315690086215822e803b007421582e705d20b845258021045e2b42010c2e105d20b9c215801d082a072478a837910ae292c79c8d11004213ac38680971e6e1be4266865d221a1a842c98791231e053456a402184de292c1618f35006a3cec32f8e79144e00840a68ec501fa42cc86086d314b900d60d887011e6e00d465b849f0b2e1e4452a4035829a42cc86086a4804320a4249805703d23b743289140803b10ac1708337067e3ce400e80b500422ad41e78ac4804302d40e4842b05c20cdc19f8f1505ce0ba40108f3b106e1984762833b1e0e0c6408a801b0026045c32a402183923c5419b800305ce0ba4170826f0a2e1884762807b02d23a5c1498d0b1d5e008431a8035039e39e20b4cd11063e04540b4816d1d5e18343a9856d0c6a072c12188231e6e1f9c477407b82de386418f811500a63abc306861500f611cc22986a10e023cda310c6fb03ea05bc30a81148a2f0cdc783833b1d8a20f44718f3701da1c045c141b195821b8c56840b58856188c8f58289274d00760e482e1066e0cfc17382e90c4610ac9c08f15066e32d493f81490b7206c400e8cf31d8a0cec78381c50632188405a433f867e097c65a85168c470b9c1708a27070f0b84173838714b229241748a5b1252249c0e48623146e45948cb834314ba292c28b8cc502c6245a311c2e105ce0e1c52c916514ba0034529438785ce0b8452482e914b615f41c38a370c462aa42e983ff0dc62de42f5462399e22934529862312050e1e17382e114920ba452d919714a6188c52585d5119502d621583870f9100762c892df0292319c9ed85f30856345c05a8691003902d605a8591003e005c01392df0d0a17ca369ca4926d62942366c32d1a16066400d8cee8d2300f402e86858a060272330c6152229188e52d84fd14a503b60768def0cc20eb476b46018c02501228bc51716c20fc45b1451787ea0fec5b841c9884e10b4170837f03923cf412fc5170c462d820e4c37f084e10b4170826f082a3cc479e868512e22d8412f83f103911a16216842705c20b9c1bf8a4b07f63cf219fcac107f62b0a0e4ced3067e3c4418e831b1d3a3ae401a911b03910fce565844915990fbe18a875487db17cc43e85f6870f05246dc927e82c71df41c3811b02c5064e134932904ce064c2e742df85be0fbc1f983ed07f22cfa1f9c3f316711a0633e90e706e20d94572467f816e03ba33ec67d158e439c569467d8cfa2dcc1b78b8a8cfb0d9c8738b7689b7136c28c45898b1215b2338c5c90b6e4cbc2f9457796122c1c2b88577161919866f78f048cb701d4405465582e6358c0b7463b8af615c464a463380260272314c39b0d21188e1fe8b148bdb37cc6ff87871b7515fe42c882a8aeb1ac432286d48ad720d442387e08a9f081c19d8b728a8b195c6aa45418b8e16cc0cc441b854e106a292c65d0a4914ce1a686fa8a4b149c292863d2645035601d85250a5202b406a450f99da057c65845018aa2290221dc4bd0875134e32c8ce509a31eac3774077904a01da266c6090c161bda265c0ad1029131e291865a898b007c01280ea896b15cc8ff44ab99ee22da24cc0b701d5121e212914f0f75008600d802101d501ee01881c9093201ea242c77f08210efe1e083be887710ec23e88731132140220fca4707d6107a241c5092555114623f8e6888971cbc55c443f87d638021f7c2df07dd06de2bd86ea807300e40db41638b06058a21dc6331bf10e863e183a0886f175450d443581ee3752188c311004d0f8659780268173170c05c43b585261e9a1c5c299193d02f605e8dec870f050441d433985c21b32187c00f098d0ac62be88628543175c952426d812a4e92135c13b12d9084e2ee845e836f18ec43c81b6838f011c145939f263506ce0e381b31a9a081c1078f82838f071c228821304363ef20e3cf651ec608847b541b383fe08141c341a989de2a8a0d0d3c503421c143848f4e83433bec3808ef882b31dfc3e4410f821e3b3c1508eba821f) (ReplayFast.packedGroup 6 0x2a7a03ec58d1a6901ae03581df0e32009c03e893480d70e5c0ef88d880c701ac40f85fb02d6018c04c48d996b232040068c9891af2a7c27c8a9483bf077c38c8823862224f238cc0cb239215a42af85592396100c22a80c31045077e1bf81de87473dec53741df83be032453b41df83be1e840648a4683bf077c1ca8ae683bf1c641c9836311ae0e8c56f81df15a9235e1ca88d5a67e2c4a38cc395157d077e0ef871880d71bec0354215843a085c10a8e1e91a72c145894633803618ca468c62114dd22fe0e281bf0d21004e009816e915f071491e401382e6165404e8013007e342a42bc701204520ee5378ab31b7e29fa412ca6f14be194c53b468583a21a14657466394fa494c53a45538aa622fa278c4f10cc506ee11981ba8fef011441244ad8ae612b2373c6e7192106ae1b781aa86d70dc41b546cd8fee215a248c0fb10750b9e17682e687df088c2484387820a03dc37380c5017e2082108d2150d990086457802082db08441c3416982d205b216dc3ef05b61e8a124c3fb0491233e0028f38887f0fac21f43f587be0fd221fc867087e03cc8c285a10b3e4572466c5391551232e2968ef4919300147ad48c7889231ca45fc55102f234a487048b3801a291a22bd0d308ae1d2238ec02f0e390c8e2b9832291633a7467f8f5e915b1dfc0a6839106bd22a616989109147142c83b474f9a721d3c40e488b91162c4a450c0cd257602b42af90b6871b05341c681728da70fac369436b82b623741b58c109133057c708421d9c223be410e8ea887eb0fdc1fa44c389864b420d5c77124cd06360aa8d39031a06aa33dc67b1c411ed630986150f69225e3c9824c912b0b145fa489196b60034641488b9606003455f4157827e055a191c5d706450fd61fa8b2a9107384477a847f1df1220646e867c8fcb1f9455d487d8bb642842ac85f290f3176c94a85f290eb21d42734877800a388243ac4e50aaa21ce2da85f283cb07945f24871968e1bb45954849952601d451947dd8fba2892414c82910912186304886090c7192414c86da835306a455548618c261b6a42cc0c90db1215e6308c6f18fe13b46434849a0b2395423f90508fef31743fb42a3853a0a8c7ed418b9ca6414c2409050829f053c0c54847830647ba373c443088a1b9a420c0b123f920ee14c92ca82eb157c0ba4839851a2c9a41ac6671ab120be13782688a1f0a9c35584f309a10b7615382dd0835017e02f806285cf190c17380c503b50bf62878db285ef0bdc06482fc90573e6413c8fe48fdb1fb451448299052414c2408e52905311ec23e8e568b13162483048279c5a396413c8e3c83e7209c82d400f83ea07cc304800f03b519fe0f981f50032333a2d1c60b042516267ca82791fc1028e05185a281e3148c2c440eba652073405b80eb00ca01a427091c901e103ae33f80eb09c215a48e448279fbe09e47c948259646076c1cb93329047178c81c4821a53242da306c60d049d2076489835e84d709ac69d481b8d56132240ccdd71b8614b467647ab84fe41820ddc061007604140dd465984fe3caa01cc47b0071116e239845a892311fc24844d18cb2134412b46bf8386432c35f471d82be048231cc6bd0c5b0a249a04535851a451224ac49521ed127638e9118892300cc316853526f618e20ddc16b013a124424e81ba807312f401c41a983522a6a38bc41b0f561c5a40ac649052a28aa407c80f09fa363a407ca9b09fe2a22403c647259d16be2d78abc900b09bc06648039bc6418a1e8c0c507a11fde62f8c6509f631da3f7c4fb153116be2d78afc8fdb29a403a8a488fd728fc53380d915051f9e0068a9882af06040ab47e595de003457a47dd914228ca3dfcadb001a2b723dbcb5108922d5a3aac75514591ec654e844915251e9e0c08d2e8cbb325c32e8c808f2330d41fb8b5281af001406b4773800a3d5a3b6c0051e550bee13782fa8c1b00ec40340b38c1a02ca3b1c3ff03ae1bb4995475f96221b24581475998b21b2462543fd87fa46ea3aaca4f00ea2a02218c2e90f8610c23a9c2e917c107b60f6824a87ab0c341ea473b8a1a1bd2124c76f269647ec47e41dd83ba0922188c02701ca05841884125824a20ba38cc3fd0fc91c5e32c8fc68deb07a447646298ece18a2340c4150d0110ee019843a87df1ec41f745758e3615d22dec04719d502e62de80b886730e4c19c45658aca24320d3c5e1034d0b2e0c482ca89a7358425444c989920afc26946ef86264a1a261d0af0985151625786f487bb110c222854482af0f743f5413582ae07b41af4123873a165c3b48135024605bc5d586ee8dfb009c28681e8855b0ab467b46f589da4aba377d3c90f451536376854d27a91bae37680d31fc51ba63bf83850f451b9e27180268d231a4419746d387d20f7c59446af858a41222a3c37124590ab61568546825b0d9c09643d583a20f54348d237065919ae85188b7096346146628a6e84c320c40a6830d01a20d7c015881b04c219ac25883ca8b631b8c1f485b08d0b18243478b3c8cdb29b41648a5c8cd33a54792852d1e5d198619d8eec831b0634074802a8c33165404986188cbb1b2404546559b3e146a328c39717c518d6321864d0f45188e58d823c8a8b13a4013442187462f8a096c3e50afa10842a2812c8c430ffc37188aa8a8b167c39d43f387e62b2228bc6c91725)) (q (ReplayFast.packedGroup 6 0xa4012801f01ca01fc67d43dd8202288a1a0c5d3141d0c461a083dd062206f21eec34112690d2627c92e48683040401380170052009400f8a23141e18ec2e9876f068224f437e8a030dbe26cc1888cfb07fe1dac8e0895309f218644fa4341941e040400187c9127a288430e860f0daa009c2208bdb140641fc27e84492112141c4fa430b86fe0c62134c0c9011506f6080851d14250406080830b0c3a185c37b4101837a24f40f4810107b906f6134830b037909a649e80c904d104e630e86170dee04e2134c61d004a09a483a808a8617009c241834906820c2c49e89b302c2033c18883f113ba25744eb83ff086e13e484e881087e3194449e4349861624f41a4894b084227721a4c3410616009c49e89b3062214342f0844112a61c7c4198421082226dc4eb85fd09f241ac1fc895c868324f43b089f4861724f437e86df06221d84220834113da257c18587f1128e20cc4f54341868224f450d83f10dfa1b7c188834887e30d04013893d13660fa450d85790dfa1b7c18885e1086e13e425f91c1127e1ddc38f895a869311044a4896110661fc463e4341943624f418880170052009400f8cfb061715f41f58a15057a246c3dd86df03d20f7427580cf095617ba12cc47b1cc108261418f8683cf09642448fd504f640ba08ec40d05be3bca06dc0db16520fac5e940db87fe0fa459f40878b2a024c6cb40518ece18d419a402f80a20474017884f0a42050404387e30ff2212c06d82a507e20d2206dc82d00a2213c06d8209114a0d2423281e68413212c41687750ef20c2c1a081e78412079a1f8c3410eea0c2a1d1cd3b162e0cd21c4c13b0bba162c419839503c24c2c22081731aca23fa1b6c7cf1e6104b62b885d30bd6230c43688bb0efa22dc8c2884f07ca1ddc09687bc86c30dc42b885d30bd6230c43688b7109e0f940a08d31084a0824405434586e2196a1a1c2f323161a6404a8d3b27e90ce631385c914f50b6e27284e70966159c23791a705b50ba606286a702aa12ec9374159829a0e240ac836085b70e6c16d412d8afa05041b3812d1a62494c212816707a6217c20d42e1908a42bc68f41df8586077c10e4259891209cc1408ffe849325341248fb304f63de2124c27705063ffa120c241203e409c38190288483090438687072059090642b9020843b2ccc38587112119077e3848713210d07760ee827d05063bea0eecea905023ada0d5ceef044638520b5c0b72652433c2e7416388021f249b84139804e141c0f440038192000a070c8c71905018e4078a8f0fde2aaa00ec59f07f9004e33b8c748007000c8cb8a47002645940b540138026000c8cb8a4680272abc0098ab3003a29fc8ca85d311990076001801d00c610042188a9f1562360c46888b68027000c8cb8063082a004c2fd869f05d247740b18d6702720e5c5378a9f152a29fc27c80e082c7291c1d18a3480271e14001919700c61bfc2fd87c90872004c1708675169e28d409c851f101e1a9484241399b6a000e53b800322ca2acc031800319a604e42ed80cb02c6056c0619165127624f4558824914de2a7c410834314be0fec0678a7f04b20a7c553866f19ce0ce20b1ca35127624f48ce413983be000e0018a76826302843ae4087823e04743ed4003955e000c03180870afa1d4c3bb8a6f15622a7c1fd86e30baa13f48e04087803a000a010c13122ed007651a893b127a398a009c063003a10e2001c0871b7a00845568003002600860438dbd155e29dc043852b0042291c0a0836f0ee2018c79087c905d210bc1eb89db142a0ac4233890710a600bc65f90a9068a18ac3cc4087810e2ab404380030272307c0b18063161e0dbc0a083f1180a30f4906829f122e19bc428890b03562e6c00e81d103b9058e0318403043a3cfa09cc139010f000c2bb808714ae058c2f588b7230a24e438c866282c7021c0018012810f29dc1208397000615dc03185eb010e22ec1eb81628483000c51a402180060082043c063010e0876120842e810f018c21c8f2106da0072010c8d5157d004e4698b5c8007032c0f080030bba2e8c6d14003818636b40f0812f0196018c00182e905c2007414980210f921bec1088335195e32d406885b5162e183c26684351b3e19546db8a8b1f52410c1008fc8800704bc03184390f921a140318ba91b5a000c209812f1fb2052402e80128007018c21c87c91b5a04bc5d58d3f0186078400180cb196a03448f583f7005617440438bc50ade236446b85e9116e213c52f821d148d008603182e10526008468585950c65113e3d3874a8113022425c43f78886111401384c51bc109265598a6f0b0609221f8c3fb07e22f621cbc5d50ba631f209cc7e71485018e0648393072e04e40319197072a28d441d8855104904e60648397156604e452341818f8e4ee209cc76f00c629fc1fb87af03021ee448d9157079e29dc1c4925b146904c60988139089d1a7e6c58c828bf72d640068c8088ab0264523444f99c2430a10eca6f14ee113c5594215843a085470582231d69063e27184e508de4502035ce8f04163a62031c06b072617ec8b98cb5031e100c22a91cb239215642af9165068603242ed88dd033245b43078617002e0c943e3869f00c6260a124cab1049229da46ec5db031206642138289063a0f0a2fdc06b0192077e8b28a4702d72acc2f28099801a) (ReplayFast.packedGroup 6 0x32c045428f851e022a143c28701150a26144808a8187030c04541d183a2022a0edc26f03b50bd613782f485f309bc17c426584de0992175c2eb01150b96172808a889f09bc36c432384de1b6a0ecc6d1011505e60ec808a819309bc0bc4097895a325c259832318b22c442c78ab12516025c50f817d16b5025e2c7928b0a164aa42ed83eb018a14e422c8c8318e6322c64984af0a42175c04b8189187e1ebc227409788923c94275819902360324083809701160a0477a4323992e12b419184ab838a06fc097839d06590c8e25582d682bb13b422485d70a420c8c85e8885111247e444f815d02a512ce2568c970f962ac464d8891071345b40dc8559071112b664b8395872a2ac20bbc39d02ed00868f9883300423732255c12f0f9e3c0c2ed918d1c6a4b5c2e6803b07f510de21b87a284e333f4255827304e234ca255cd8504ee34aa244cd8905bd11d60438ef11d52444423a447780061b62185c189030a0c2a23ac2771da908be4248a5c822b000c0458267022a02d43b68005119e3d3c2cd83ad170a089410788771d9a042c11788c488cf09ec7e640cd820a1e74066417f800605fa232c1971bbd077682d8f9304fe4032043c1dd1e563ab413f8ef0802f005c04342db802e0b6a174c01705d1113600b90408043005c01040e7802e039a222c0170e9d063600b818c87a3005c1e84443802e1afa220c0171039098600b8260886f005c3bd4431802e1132046c017011907be00b81ee8807005c8004177802e05da1fdc0170ac90f1600b9384873f005c4a74377802e4e521b7c0171741044600b81108183005c060435d802e35da1a1c01712250a7e00b88308537005c65041bd802e1a2a0bec0172535058e00b91a681fb005c86140dd802e433202dc0170c4900ae00b802a805f004c640805b005e2d4c3b583ff17f100be0098c81005e320c02d8017232e30645fc83fb1402160c3b780c51b7a037463e83970806148461a87df271a494c14f8477122e318c42883430ca62e4a02dc1e1160500be0f08b030dfe1e1400987c9002e1bfc001808b005e1974500805b01fa41140de40fd945e2fe202dc0030dfe19743b78785072e016c5a987a10ed6254460c879102c62e4a02dc0170ede03141cb8a010b06465c06e8c1917f20f5c20186e3186a4704386829e805f000c37f8a8c80270e7c6e880fd18fa15cc2908395005e45940f0801318f6118c5a98c8516061dbc7fe817c8027142c945855506ba0e7c6e880fd18fa15cc2908395005e176c8b285e503c22d4c4458c85027e19cc3b7805b078a1e3498989071012004c61a8475113a4852009c0fd0a164a2c2aa835d22ca32f401785e503c2222c642805b072a0e7c3398dd118fa4aa497f85db1a2a000c0458431053648541b7811b072610b40098b9286df40f481f87110d4a0bb4801405b802e28041bb836f1726306406284bb00b510c6001931681fb0e7c1ca802f1ba24aa497f8d150bca000c04586c909f610c422480fd10fe10dc33984ad08c6003436c88a316a910de1ca839f0862000c04586c901fa223c871844909f6000c04586c91ba24aa497f91651a2a1b644518c8c81fb221c07e4431a2ca374464a802f1ba217940068b56873f4aa4631802f25522d442f2800d2552459463a4395a2ca345464d85e51a2a00bc448438981f642da017c017017e04e46c486a7005e0f42070c4fb0d924202009c0030db2022c352801307f20e24876832505a2038475040138026326c33c8c72802719d400943898006022c74f832507f10d1e18f83c283c30e54097816f0206005c1cf800301160e240f08177068e10c41f8c38b20e90d1e001808b066a0d1c60683f1039d10c600180b10d26181c46d442188423eac13b8ff688430a0c13d8f7487f30fe47ca87ab201d0fe61fc827d0506409a1fccfab05023e0a1fbc2731c510fc60019340805b2f94608802d189d0f8600186cf01150f7600b929921410ece149822711b50d6e001808b06833cc4194ceb904ee3baa188cc210d92306214dcd53186907a60018b26837b2d6c3648b52835306a455081bd09ee2a620decaa1152d05fe464808a82c300147a4413981f2041c43c4101820e4a2a031c29b039e022a017c0030116187c0e181bf0c221b6c0e7402990d21df4433918501e6496c1ad923a804f427c45b817f01e600bc3254025802e070c9a4401f8afa04fc1f1836713b6059a00bc93d002e00940b083dc802f00944f28017027200941ee81e9004e11044198ca30bba0ecc2ac87c5037a01fc49f895f101a259a00bc1e9088220cc0f483b3004a07a408087d3194607a40808441002e185c307801f0b0e026c031869d0a3e421483c8e6b08fe24c2012c02503d20ecc41181bc804b07a4651858713ea00942498a02804b07a4220883312a6005c0148025003e22dc18889c5232e33ec8c283dd065226ca188c1e91946110441989530ab2009c00b8029004a007c49e87c50f4233ea0f4c027062207a465e893c83d307a4064893c83d30d04188860f004e111430e844301161b6c1f08509039207a439386af13650f861a0841502021f2a1a0c31113ca0d043e383e112790d061888027197a27940018dc886230c444f289b306220f741a0893d02c30fc40b043418c3a185c37b8a1b07ba15ec1a081e909d617a445b91851a4e28821f8c027002e)))) (q (q (q (ReplayFast.packedGroup 6 0x478c18185e5052e2a7c5238a95001a04fc2c08ab309060c045538a7708c60ce42d385a507f90d3e0c4862686731ddc453885a852f478c16b8a348317001c8f182d7146a001c16b85db23e2478c0508a5f000e478c2ed91f1152a01d47124007800e062c14b838c82f32a9460e8a44809f05e41cf400784d2001c014c611037e070c30f83230d9d001e2ed80bf0a2a4a2c2a882690bbe03240c58189082a0a5c31385db031606243e08297017e06641e88029009e145413483a906f20ce4399872701f200143b980b502c2001c73f43398f52176c0c4819906720c741de84168673176c0c481990252031405f928b0ab2155c13492a9082a17941e183d708220ce41928253069e32342768c74869f00345aa8b510a9a2cd219cc35f088a019c0844029882a00a419c42978312176c2ef84611b11062e2ed84150316039c134851502724a2c43e85530816073c174418b8da60e3414b8379092e0d3c3b785e506f2003428a86dd25524bfc2ed87c11966245448b8683116a222c4b58b5116ae1edc6a781530cde19e408d8b1d033209a41bb83cd0315125e1c685150dba4aa497f83790f82125c63a8c9508923c941e68268892f105461c921b185d0e361bc838d0f822aca1c6c5e511650d3e2f2800d16890a5e8e6849701ce4a4497f841524320b7c20681191e65047620a840d025e46342e682df0b22176c08e8f231e723cdc14080cb06ba0fec0b8805d00c239e46688ec482e716dc14b409d8b8e211c0a6838d02e205cc01d809d069e2f121bcc5db0bbe0de46c4818308c3039c05f851502721a9c134928b10f215440458137039f18440df861f0646073a1bccb53082a0de403f8a9e86f31f04642436b8eca016a073c0e7239a2a52073cdbd1b12010c08d85db21a24734554893b02322a7c55981110bae054c3b783d7098213ac276812901ce21e2181d3b91552473454a8a9f0bb617d42ac90b7019e36249ae811b02a6226c4468545154d078e2ed80030f8e0c0c0f140e781ce2a9a18ac3791c550a964408681054a19f2183ccfd060e09cc13d8d90860f361413a8dce854b0dac57a425d80de00aa11bca87079a29fa101c2031a5634f41408d328407080c13e82831b21080e6e7827f1b0903a62da887a816f159c2668d5a805300a405b80e9082a14242ef81c30bb6120c0e482a50b92172c36080b9198e09a42308c230b0a2c6c2f387430b5e080c11b83150a3e1f5a101c74304061a1c18342039ca2297c12e87ed05923af41018ea88b5f176c67345858052177c28480b70bb6072414442a58bbe142401480b70bb6072414482a488af026427042a58bbe142401480b70bb60724074843504d2179c6118d5b26ba1c84125881f04d2297a0e4c5670192156c0e440298a1200a42b384b309c900a6014821b8a1202662aa928a8053142427180290a1221ca014c50909c616d495380e90bca1644014826908ad00a628484e701321c8438d87270b2216142c684e30b6a4a9c66380e904d2485408d85e7005100e677b8efb097a3bd2014c3e925fe10543028411007200a477b8f271cfa10741528f19107e3b2201cc4151dea3c9473d841d054a3c5c41f8ec680530fa42f2860d1d523bec77c8039097a11ec10d80290b5d18361648a5f07021832302cef31e723cdc7578f351e660b2401c40998b2216142c6850909c616d495380e9082a179465e86050132192c3ee8a47033a2a7a325c3e915522a74549844920de032c22c46058bca164422bc45714da105459a819d17f1115e3df8ab68133142427180e90b6a4a9c2c88cbd0bca1f7428480e909c616d49538cbd05120262014c42500522d4a04cc415082216142c685e508ae181452380991552192c54e8a930cda112466c460586ea192c20e860520ad192e80e86058f622aa2074c50910f2362407486048c7f18fc8104137826e04a4015463b8c96194431d8e2a8ca309fc1408e2c8c97393c719827d1cb118fe1418f808c770a0c7234605825204dc012430588de0c12183c43100b61a3c3a143058d0e1e0212ece0d1c2207fc705400ba1ea210c18283070016181412e4635815a019c015463380a6450c20d4625897607ea0bac55102e90b8e18682e2813f11cc04f4467a206191c19142418482119c80b82731fd1119e1408466848341347ed827520110876324857882a31bbc0a8840a83bf09040ef870f043914be8af852e8c3b179404b426f80aa428a133c26f04cd033613780cc8c3309bc739416b84de2282059c26f0165022e137816a8007000c045461784de2182307c26f2595154e13785528bfb09bc41a42b784de0ada2fdc26f108108d613782348bdf09bc46d400f84de003a2f4c26f0cfd03ae13780ea8ba309bc32e459f84de1fda24ec26f0939110e137844287ab0f54045426184c2022a2c5c26f21f9072e13781ca839309bc0e4419384de064a2bdc26f164d15d61378574886310c404541a584de06922bcc26f223115de1378a2a83c709bc0f144d984de13622b9c26f1a51159e13793288acb09bc9af452b84de1f621e3c26f078d147e6a3808a81830304045435d86ba022a28ec26f0c7d13f61378b22899b09bc87444c584de4e720e6c26f039912fe13792b6897309bc47944b384de4512257c26f21d912b613790ce85330a640454295852a022a146c28d01150a4e149808a8197) (ReplayFast.packedGroup 6 0x71c236829a802702340098069085a3cc40218b2d08a60ca4001408d802601a42138b1b1676004c0348003089e2c6c1618453068100be18a827d005d01a658d801300060e4c1c58242805f0fdc71540138006004c227401b885e00d421940139636000c01786170f8e1cc43e1872b006a006c457808d0772004c2f18405089a0e1c35381fb0a5209341c580688027023406283b9017e000c01780b30c2e1cc43e1872b006a006c45780130faa0e2c05780f7049a019c3128304815f0a8425d8129015e14da046c003005e00d4052402f9636038200dc645000602cc22783230d6e1ad4359801b008606540cb929d17c614043e1802f0d1a10e42b1844b0f49006e322800306461acc35b861f089e02d460685231b7a1774075803500361cac3988045071606642e08187030a1a3404682a1060a0932075c64500060c8c35b844f01c30d6c473838a816b1adc001844f0f860e841c5835a805f15442ae8dd919fa1e9413982770e5e1a5c1c58d2a8037000c05a802f0c2e006a057c313082500be05a810f0f86004c1328002803700d405a800305b2004c00d864506461ad435984c6803700d400d85cb0b7200d400180b5021e1cc4129872b0f861f1c16c81cf016602bc017811109f213bc0ca818905364e1c070837f06de091c1dc832d01d60d4c6cc81b3171d038601a80c503c2000c05a810f0e563f443e187c7002615d41088429072607d40704111821e1f0c3e388d8815f321464c84f909de02bc2e580c5030a0a6c9c38c690b0e100c269410f8006113c05a4013802600d400dc0a50005004e01a800304e20b6405a81e1002602fc08a871b0e621f0c39586170166073c034842900360e4c1bf831d027604dc3c183c301da044423a81f5042a043c5b14069800602cc30b80bf03c210bc19a8197032a119c034411590b202d2034c8af11fe04dc19780eb02220424252859900d10446042859900bd03ae1ab878280d30194034856d06aa1e0a00dc035016a004c001842908ee1c6c395861701660ccc1858199274e1f0c0018fd1072607841bf8319003607e4070c16901c24db49e040e184be051c7bf82a304fa0aca05ac063006b000c05a8035022a1b3a01ac03505e6000c22780e1006a004c17682f3016a10ac0018103020e03e4316860b0c2603ac3508797016215ec06281890aca06242568567038632942638d3506263582075c003016212b42b3818f0af603140c480eb194a131a075c45f094a1b3422240e1806a10ac2168254806b00d405a800301d60bbc07040eb806a02d4001815905f1038655c86ce816f138c272846f0e4e1bda01ac0350bc2038405a842b085a000c0e18567016218e42bd862d095a062430584c7016e06bc08880eb0bf60e8c19a8caf0e7a1e4c6a040b7800602c401a85670c72038405b873d1b3e0adc3f441598e661b3a01ac0b5085610b408a81590e721f0c1778003034a06bc1f0862d0c1615ec0c480b10aca12b42b38ca5098e0c3465785e9032e00d4064825f1a21056608a80e1016a000c28d81a9088904563998ab881c31f1c05a85db00062ae41c683e081af11e452340b5885610b405a82ef0e661ce43e180d7000617bc5d282b50c12182c08a40d785de28e205acb4101c2089c11c823b03fa1184215842d0006035c0ac832b000610540028f1d119e21dc76680b51e9e166c19e80530cae0abc1bd857f03d505660028b4281af03840e98239085a035c0b7815905da06fc00182b701fa06642ed8a3081af0384113842b085a0834230842b068e10ac230800301c2089c18f80d682b311842158159056b4e9c241415981c20bb400180450c1e17941138461085610b40028f1d0eda233c73f8ecd016a0eb419e82bb15b205645e140e188c210ac216800305f212bc0f0801305ce125c2f7864d027a12bc17c82c30206041c25283f301c20ff415a851716860c7c1e18d4516f62df41a48b7e856b0be45b5800505690ff61fe8c7300ea21da1fec4c107fa2d0c18f83c31a8a0ad45ea44c189fe01d470e40e1895e12942e88c9716860c7c1e18d45170230b40708c3287e72c443af83f316022bec56780e18cee03821f9c39715fe13fc45e83f320ed0ad646780b5056a03e473f44618bce0bb451c420d863e0d62100cf1d1d9a118410682010a3a3ada24bc6490bdd12467708f2704ee3aca241c347242911862308f1c841b3c74766820d1c411186766820f1e9d11567d28283210111167598f4905063c9a12ec55f0ab614a412e41f383e6111413d82831ee511167f982771f4d10de714827b1c651086324804903b5102e7fd906504ee3ec21c6c57b03120e321fec6c918c50f56210858883c734540f185e508a9099605989048177159c2b980bb04c90ae635b81c485673dc47cf82b905663a0c6798f6887a30f4413d82771f390f467b882831fd104ce01d813286831b3c23a873306810ef61f2842510ce21ac8c291af26d246021cfcf311eb60a0c75c438d8332010c1e343798d6e1b5a0aec58102b90dde45784368673167c0014305838218d2181c04509210716417800280b707143a8805a860306fc0228299100e201414585870716113c136846d0ac2177432483230d6a148c35980fd0b9d09861c1826081d703ac00142e187020f5212ac01304a90a5e06c86ed05c1062e3798304800f062c00385db23e2)) (q (ReplayFast.packedGroup 6 0x5e62ab930882eb389c70e417182e23874835847f20e105c60b88e5f090241b20b8c47d04b105ae0e181ce82d32bdc5a68c130f42315a07fcecd05023af2054c7c70729014e30585ee802b00d402980151a02340c0b480b1000601a60cb80c880a705a401a8053015201a421740a982d202c40018429038a186c05487c30af60eec9d785368153000c02981690162071430585ef006a00542148eef16363bec05482291d7a15ec1dd84010cc20c42054c169006a00542148eef16363bec7498003113236b43af4053806a05a40ac8002802b00540b480b1006a000c0548013010e179c034842f038a182c30d85ef00a604240e683bb08024ebc19884b9112e14da029c00302d215ec01a8169002a02a40098003010e01a402985e701f60114058842f038a182c35e861b03c248541dd93af04260cc429b87c30f262c4408e8281168501a6001842900d2182c133921506364872029c00305a20b1c04380b1038a182c35e85ef0342125411580ff1eae3d0c7108b431d9a095c019805281ff0a043828f2c8153065c0b480b100060ae402e80a90191017668c82811a1900560b48035000605640b4803500060054214806906360c9430586c704cd005658d80030a3a02c420a842f038a182c35e85ef034208a407f82811e9e3d5c76682a7002a01741e48e7e81ff000c058842f038a182c2f782290a3a2c6c35e81a1082a3ca476180ff002a01741e48e7680bb03dc02e849882d300d4001801320e9056658d80868147164c58c80a2829f1a9c0a783c4803b306c2d0801c80ef1a6c298405380a601da099c1331ade301c1698268826735bc1628268823b3c947968e171e523bc41f78e76821f0fd406d402d82660b5c7288f03021e1cc4016809d837e070c031402d805a39440998f030a2a1b142c885db0bbe04bc04e917a805b00b4097878924321222016c1331e061b14728850905ae1c9428a80e70b2217940978789243205640b4817119c6047462587eb169a0034016411d85ae39443988737021e145407386ff023905a62ed917b0b9a04bc16b8e510e62043c0a583fb06ba01147c741338bb60e74097917b1c6a0b542e6813307f505662ed917b24320b2a085c229021505360ee863f050209f47d34147831a1462094c3ff052d04960038754822b01143074111904e10dc14182771c89043e728873d05ad03ae6ec8d430506380a008d06720c6415c7e180111cb903861e689ce81ab20ac20540cd806a1362034c04500d1030644984d681670e0c056813302de029602e802a80a3165c1c8877f00a205347fc8b9d061a0b8c4568229007e08d4030826080df0a4c052854106560c7c03780b3019a0012052cb41014a148c1c582f1155102962a080c1052a171c2e28421063e03541e586b70149035614a8013089e1ccc17882371bb10306060831f0a810306060806f852601140df85c70b8a14a42ad855f0796029487980b10c1600ac2bb806f01f2183a060c293019a33f4060832b016609ec68640b38aba154405983b50f46033467e8daf0bda373c1d78c408183033467e83b50166148c005880101aa05d40708de91b7633d46d78df3197611fc0af80c1075e2ba2070c29304f6030206acb31066103361498045037e43cc05885d9039a182c2bb825c81830ed40598523001620042ae855f1b6620646e18da11b9619345d28b310766106465882fd06be354423f833b15c502ce2d985c7064a0662052c5c70b8a18b41e540498a4634ea005c5231a76171c2e28541064a0c7c024800303a2029405980d5018236146be828d19fa0f2c1d78c2b170e0f4c1b2800b10b903062a08325063e01240e880a501660354001828d19fa03040708b8c8183000c110821f01c2312c06680c11b4a36ac65584bd093e36a2066cdc3019a32c425e849f1b8d038620e8d0c81ab36cc6c08d9d01820a3467e40c18006171c2e28251075e0f2c6158b8707a60b24460885c8167029402481d10006150418f83250aba157c059835f018233f41478dcf1b2236ec20e8b8d0442087c6f985ff197503062a08325014a012406a80c11a11035614c8d908183150418f80b30092030468640cd819a372a060c33701820a646d740cd84422e32060c41d075e002c88b40b3814a01240018541063e0c942e385c5016633f41e582991b9e36446dd8daf083a0ebc61540b3814a01240e880030a820c7c192828f1b9e36446dd8daf083a02cc2a78d5c8167156c2a8883d0df6129a052c2930093150402481bf0ab6154405280c1060e179c05880b301f6041412e84a7045613f2060c5410092156c2a883b5094e128411c812f019902962a0855b0aa21084052823b102a129a052c54108420c7c19581bf0a4e02946e18dd71b0a368421e86370e9a030428e8525037a08ac6588dd30d523544092841a8183150419280a51b660cac6eb855d084244bc3248049037e17142e185bb0ab616cc2a884a70942372c06a8105093a1e1c0b58cd509d205e2052c55b0aa2030425384a1020a179c05240c18a82108418f8325037e171c2e2855b0aba157c2a8851d18a6149434c822b09464f1c1818cfd079609cc6be8d951a92401c66683af057e2f0a059c1bf0a52156c2a884a30942147405940b5818600aa059c085018102be30f832280d3000c1c981da8027000c034801305e6113a046c4a50516) (ReplayFast.packedGroup 6 0x1c842fb40df8152142407180df0be6155427085cb037e04a20abc23f048a0cd434b8245047e4374196409b81361cac0a7d1e301510406001862681d3000c207810f02e1026e28481b90e361ccc04d8d6d0a12201c0748b1b005e218c35a845681d3000c04d8d6d100e1c6c39980150a120a6407480ad029e086c27085b50b92172c13480e70332040409b81ed00ce207c5908601081e05c2080c177013609a43e080e70e361ccc14c814f01d20404218816319e60cfa080c003005a35b40ab824f054a040470a41578006055c1d341778a121c6c10d887309c1058e265824a82af093c30a838100063f2c1d3414f83824d5c40f897e81d3142438d88748137000c284803b01d21c6c0ab814f005a026a0a7c0e90e36053c0ec8d8d1af636f421a414f8a12055c01d814f0c1e36320abc0f710e9026e04d92c508e2139a074c509015203dc2fc80e90bed053e72884be81c3000c07089e282931cac3114139822207cc24083d4825b000c17885bf0b8a04e409687cd0e9104b63438443025904e6178809d0d2e0e6c3a186b906ee1da40b192fb0cca09b2096c0030f9a079a094c1370331049689880148203000c092409381260052017c02f01cb129400a401780a60e2c83a8003025e13f425781bf05ea061c08380f9002e24240a7801505be10240b8407387ce036427b86e50a7e068c03985430a9616ac57040c1825216b406c812903ae1d8c2d488130a92030203fc8030e6220a200dc7a11841005600d814900fe001c072801518e901fe4f98149003631cc03f8c7101ca31d46788c6d0ae22a540bb8aff0202305c0f182d3025904064f9814900fe039463a801b152a05dc57f8c7118e6101c5a88a2f17e101fe00185db07da040463a8a95000627cc03f817d16a104060a48c730b1e2a54134810110b20b4c63186c91df5006e001814903ea06342ef85db005a0fb400d87cb0bea15442ac813903060e2485b81ad0a32136c0d386c30f6a1a748828157058631d4618903b15fd055e00187cb030a31ca09cc01b031a179463a8b51001a318a00dcc31031a07d400d8139182d006e4f983cf16a2006c54a4139800600b457f8c730292074c16983cd02ae3bc45a8813903d5074e0018385097605240168aff13e631cc2ed83ed0196051c5a891ad102e24748cf8bf0828f1dfc0c1801b028d06360fa814918e203940fc8c75186231cc3d783cd0a72032c63681d30ba615c45a8818321460b0463188b7182e13c43bf84bb070a063463541f980060db40fac1f90a7230c40a4800718e207e40fa82c307be31b40e98b5117e2174c2b8842321460f344618e3905ca21b457f8547172107e60a4800701ca31d20fac003029207d471c8ba7073a103420b41f58a7231b46188149000e31c42e98c8f05222d444f982c1182e0ba454a41f1998a453c1ed41d398620a4463641498006311208bd387053d039663880e5152a34845a881490f8a07c2072caff03a60dd461880e5022d074e6388e050baa2be43d783df13b20f341348c711c0a17545444117822e31ca072ccdb17e10056638853901ca12ec0288aff070a0c34203857d16a227cc636843f07d61fc42e990a3057a1b7c45b88b919ee1a0c067869103ea00545c881d317e204a4635873b152900561b882cf002907d61708b910a8e2fc2028c12f00a1039663881f501ca305c5a887a115fd03966388a9501ca31ac0fc8c150dd62f1a0fccc630ff62fc20fac18f1c7214e455490a3116e03cc8c28a7322ea2d4208bc785152a000c63a81f501ca01fc5a840e581ca14343e28569018a045c37385c911c107d663881f198d6318c3758bf0816712ec7ec812f016502d606580b483d7000c17d41e9800601fa0f1c367077905160a2857d06ce335a0f0ceff11963a4a0eec72b0e5a00d20bfd00d1c8e11f480540eb86661e5419640af8e62113a017c2531fa212040178828806b415c72e847d20bd006e0be928c8033000c2ed83ec802b0fac21f8424802702fc97f85dd0191003e2c380188013184405740058812000e004800502fe0bb400a801300060ce41cf400980260054001843903ba079c1c98a38800b05fc01a8005084e00540098189000602fc2b2831b073d0016004803500260054001801b000a0924075856707820eec232832c800b05fc01a801b08020bb4009800305ce003c5d28a390009069631181dc82ff0054001817f034907760f081dd0cb23e6a0eec1dd0b39078680a81dd205d001600a8003000a0df45cf41c5a66e0f2a0bfc0150006011400983c7119100d60098034800b00141004035838a07a401a817e838b071400a800303ce0e4c00a800300a60e7a05dc5c10175014e029826683bb0a0410441cf87ae0f0c16f41af8c8a0cca0c0d02504e63fd2098c58b0c4606bc3978faf090211ec73340a98dfe073c054916503c601e43fa818111ce4bfc54e8a93155208bc09841cf800e2a1a0e6c0150f95071600a843882f312cc031410ba1ee34ec0bc84dc807f00fc08582290c12076a0dec1e7047a1ac443141b39d26226477741af9f52417c13b8ff4835312cc12441a580260e7a095cf2f1eb20a0477f4019853604ac00c81f0831f12ac0bb40bb8b72171c0c480ba804b070c27086f508e20092052c03b015a02920c3c10305e906160c29091211e1c1481541859a6e40bc380870f2061))) (q (q (ReplayFast.packedGroup 6 0x4dc0a840798526094425781070206129400a8079011e11f47a0408f852609440838f4680f30a4c12881031c3d015671a8127029600aa028c1d71e61008e23e8f26803301e45548019155e02a430e805514ee008c11f8a6f026607c200cc02300aa29dc11f8051156600641b0839b14bd01e602880b880ab014455983850031014600c8363047e014455780a91562336c53740518046160c3c2801906c608fc2f281d900a229dc1f281e3036e050c161826f00aa19bc3ab8aa9252e177409d84eb0e2614f43a48ab080a308fc01180190702297c0288aa92146230c43680b480a300641c08a5f0046160c1b1813b00a206dc0a186790eae43c400a4051814208fa011c019047e28d401680511566008c04d838314ed014651a802d155e00641c883a514ee03a452f4023847e00641b1928107ae00b455790331552428c461886d084a0b0c45b91850ae21e140db81431ce2076433787570dbe1c2409788b11562011c10c874080330064559823f14de014455880a900460dd4133402380460064559823f146a40cc133807906d229da028c02300322acc49d823f19b6067c1b48a35016629da011c019156608fc53780230bca02a40168097033e28d2011ca6f047e291c1f5801915662abc0ec809b087e1e2c53b8373146a219479e921f14be06e40c4830d025e023c59681c4803329bc0288a7f0f5e08fc1ef8023156224ec8cf86e3059a16c448d8487079a46bc8ab80ab0a722aa48518aaf005a28d41b392d114ee291c3bf84bb02aa0aac00c80cb0cbe3474051814680a3008c558823f00a2297c06b8a7714de1b8c0618371080e107a06bcab1047e0f9491f84b110cd01460288a7700462ac429c8aa901ae19ac55740d7805a28d4258823f06ce219c26a8a6e80a306240118ab1127608fc3bf8051061a101c51a8135148e29bc0998a2f0c421b8c557889b11d203042c78aa70c52035c33786890e2a03748a084eb09320b6a06bca6f080e291c0608aa70b1e14e4374875715522a7c6bd81b10029030e11f8a3501be00b46fe8aa9155e1fc4523402381522abc0618a77004628d406f8aa901ae291c148805114fd035e0118e391469008e0548aaf047e14e455490a3118621b40118a5f016b151c5374023818629dc29c8aa901522abc11f80d714fe12ec85188c310da056c49d869714de008c17281d1061e02d206bc0d70186101c53b40d781522abc29c8aa92146230c43688b90d0622dc2e9857d018629dc49d823f148e1fc41488cf70dbe29fc06784bb061a1a4453780d7008a151c1568d8d0dea297c22c811905c23d140668ef4818702a4557823f0186297c074857d01ce078a074c23f06ca037c5548571077a039e1648a6e818707f406140df824628d2061c777047e0f940548aaf0dfe14e455485210ba615c4851924f116e22ec523884f230a1df471c91810f7a28d43d683670282078c6f381671a62229c08f863308c61c5a05cc539156502de234801481430fa4537407994760f5c8b980791552174c0b28a7e80f32abc0168a3506ea176c0548785039a095c04b80790bea3c8400a83810ce6126c7aa409b948e0164557407d8b1a0052032c631109a1b2a027c5090136013c03280a900fa0266945875b04d215542b384e080fb040c031406f86260cca032c06500de1d6c054406f80ca14242ef85db015209a494581c90ce24382032c5090dba142403292ff008e11a403e4065809e026c03185091bba00540a787390e4e04e46ee8015009e026c031850905d6030c0738d5b01d217242e58100809f176c0df809b0a12177c06f806f01320284149874301ce1bc405c84df0fd210d40328d6d021600540748189009d0286134809980de06fc04c80e3008a07bc07e825a81330454037c0a90132037c04d850900de1d0c0508045037e14d40848cdf01060a7c2f9855509c617240804099816e037c04d850900de1d0c05085df0152337c0228535060e043c2e4809909c5000e0018186839f000c0e74077800601da0b4c00302d100b6001802c82a3000c0a8427180061862136c00307e9036e00180da84cf000c4374265800621c20f2c00303c9098600187e484bf000c17b425980061d6212bc00307d909560018484833b000c0ce40ab800602aa129c0031995094600182f4848f000c62442458006311a11fc003150d08f60018c4e8477000c578423980062e2211bc003184d08d60018b46845f000c626422980062bca10dc00318a108460018c58841b000c62b42098006316a100c003189507e60018aee83eb000c57b41f3800630a20f6c0031849076600187cc83af000c3e741d380061f420dcc003081d06b60018be6834f000c5ef41a380062d920c9c003169506360018b48830b000c59f417d80062d320bbc003074d058e00184108253000c62a4117800630aa05bc269015101be0508509016e01bc143800310f20d3a037c0030a12028405b806f0bbe21e40c4852b0c4d043e00181bf03b6182c0c986270b96045a05bc5c90f66138c05b85f081430284284810f0e4e17da087c50910e9028604d8509107202840018879021e103c12040a181be026c28487430de61bc40e8812921ee000c00a8509005a09a443c80a101d104a60df84690b1a128469d864f06d63c2206fc0a901be339c3218509254e12d435182f1047e042206fc50901be) (ReplayFast.packedGroup 6 0x467788e1704463ca2005c013001600441da809b020e07ac005801100260ed404d810700660942008c00b002218e401a87230eda18f42bc403580160044009809b020e1ca40f540118022002c00980510136041c1288047045a18b42bd8613078e0adc02181fb061a0cb2008c00b0026014404d810701de07ac009803501be0042028c00b00a2032c0f54051801603e4083804700ae07f41188b1b1e56014406b8e5b0e063952028c0470016041c02b862d0d522c6c795823103fa03e40098f2d00a241447448fc10e06132202bc0a31e61014679580f9020e3c9c21d8e76808f011c01a800b03d600d442c40479d5a002c79580d504f23f9c02381070199011e79582790016004c0888fe701363f7c39c80b301f207aa01ac01300161cd4397809a8067089c07340138032004c005803305e212bc0238107014637646ed81a904921cfc058864104260322019c0470066116495480508067002c08386dd01ea3cc2018d36d1e45004e0058013089e1cd439781c68027201c005846d08d61234245844f0e6600c40fb82f10031002e00580130516148c4038047089e05ac0198035038e1cac34c84fd034900d60058013015e201a019c6470426158423680fd08cd008e25380148027002c00c88590032002c01980150a260e644e180672316026c13181a480170064005801300ae43dc04d80231e61002e0058f3101464aa401a927503a500d6009810f010d002e009803500161d143a186990145002e0bc803500260274022800b00ce34ec257864f050a161c34c80ab0e86022495480bf042603f425b812d0b9d019e04d918b09f900d6009801500ae43dc085803480af005431d814d00ae120405383f88027019c289806904060aa403181a50026042a034c0670a2643dc0858f3080cf01440338511002a03a404340679e6216f405180670046021a033c51100ed015e31d8f2b00fe05fa011c0a30216008c70b80fb013a072c022822b00ae02fc303825d16223c4c7958ef104ea02ac0af80b500d23b6a02bcef1058e3cac16986c9034d008e08580151e5605fc0118e531caa12f43888895048d008e795801502fe09fc01180670299008e00a8f2b02fe09d404c8023096602a2011c0151e5605fc13a80990966028c085822b002a3cac0bf827503fa015c64b802320a241542878fc081333f7423e8fde80af042402b80991db5042e00a80a31e561bfc0858515009e026c0bf872104fe04340118f91021f015c084410d83fa3cac716822b00ae035a085c6ff002a028c0fe8f2b02161cdc390817f04fe385c011905120aa3e44355822b1f820a9c26884ed09e62fca085c09b01f61c9408e40f58a72074a077c0cd04e20adc39a872910063f0c8348249002a0afc058850501de3a2a06fc0df00321cf428980a3049643dc07a40e9a1ee03a207ac01501d3385c794847f1e49037e06f801901460934125826b0135037e06f8018806300c400a90631cba120482f403188e6026c37f801905d60bc425790631f3639740188fc281cf006408382f105d6032c37f809b095e037c8318e5d1f86417c7cd8481006318bc018816c81bf0bc405140d79c6e396c72a881b1c11032e39c8f308187385c70781b51c3e388c71086ad0e1e019205cc1a30dda08e2057c5130031028e0518269015e02f405c81c302b204147938269017e03141c581db095e3cac3268f25006e04f425e801518fa021409b8668817b0fc412140af814609a4057824307161db2057c0a3017202bc51c80bc815f070c13480af0136023440340bd810e09a205cc26909fa090c043872b0c7a0de2054c0a90e221c0c80940a981524032059cfdd08763a1a054c70520b9028e0838103018a02fc134825f1a1e343439987390eda032404d85a30c59023e097816f002e28e418d817323d501fe0a6827f00cf11f47c840379e4e3c9423d8f288067077403f4001808a02c405d8199100a177469d857b0752028c05a80371e860004095852d00660eec18d841702de023c1144033816a34ec19881cb016500067108d3b1e8600cc79580b5064e0c840b7808f1e3a3c34090841d043e1ffc11481f90fe611240004037814602d469d82811e4a385c0198067064e0c84326816f011e3c4c78285ef0ebe0484086918b0ffa005401b847f1d8608ac7944067850202d469d812b01520c6c0b78066816b3a6c1408e94816702a47a18e211e9e3c341d884f50fc102a61408f25208e3c12051cd3b1dea3a4c051831b064e3bb4823812a81473bec7088e931de234ec0b781b31dde1d7c58581e10642193477685ef0e3a04348c587fd002a00dc441822b01fd0286140867a811f2d0c14086ba80cf3c4c74a8e170cd2057c585405781ee00a405f826901ea019c0478057032a028c22e857b0141028e25680a184820c7c1928359039d015e1db80a121f2015c18d84cd147205bc20b81fd03ea2d0c0d9825905021bfc7968ec305ba385a050c57b20e9026e25288290029023e05f802901ea019c06282690372062404781990b6e17740b181b9037e0c34080882f1472186c1c0844104aa14da047c029037206240b18269017e03d40cb808f013606e41e090748137026c05e8100813702ac2e7408f8aba0c1c51c83bb070204d202ec05d1a0100a605f80c50d4e00a41ee808f089900a60148268812f144c00a408f8306)) (q (ReplayFast.packedGroup 6 0x24013401180e201d4007803500220a3419380c304463d3c7a98f0b00ca3b8a038c06b006a07f419280bd0bfa00c4073800080d7003c03880b300d60a0407f820b1e9d01ae01a800f00ea02cc193807300e20c9403580dd04163afc766870f00ca0a3475d4065875e1ab403240dd9e9e3b2c785828d1dc60a741d7856b130102ce0fe838a80eb0c6c01a40739da2082c7a940719d86082c794400f806a3be40078ebd040a3aa40fe838b03fa08147548a391daa02f41938eff0c563bc477d86ad06363bb49c5874d00ca0f4c33a88f4801f3404681803503fa008c007834d004e28e410a806100962c6c036c1bb006100fe07c801a801f008c778803503fa1bec41b82151dfa003c1c58a39064e3bec0d0938b1dfe1aac0324023806a07f41a5831b0df60852007c06d007e12bc44180230146003c0bb403583fa180c1c580711df23bbc1128e1103fa083c01a8ebc80e307f40388221041606ac01a8ec080e33c6c10f82071c3e3b2c01ac06103ee199c073803183be1d0c00d402781da0f0c002401f9e6e3abc10b8ef2800f094c6878d0507560016013800700620014051807500e2045c71283710f363852002c0c5017e00d40138029000a001c0188117015603741b88c0f139e2d1461d8c3d0efe12ec1a18385027e00ac6848345003d01c604e802703fa03a405e911100a6021a013cb87018a02fc003839b000a01c408d82d500e6009c041802b0976303a013c0070a72009c06280db0322386a039c0070a72009c06280db073600c40af81911e2d01c60388c3d0062009c2c080070a720e5c2f588b90d0630ec0a98c34804f009c07e8c3c804f179400380b3012a00a429c8117004e04945a28c3b0eae14bc22380e5012e033400d8c3700e62f72057c0b5003501c606e8006806b14e40034005805200140c28031015e00d47be8006800b00d40038f7d000900d607d8035006201c4057c7a1187901c60cd801b066e001c01885db26da029c0578071046e4b4c0f640fb80e200c201ac0290309001e07d8c3d000e07cc0188029030a00d43b540fb800e07cc2f280290205001e07d8c3d000e006c018802918822d14454809c81f700c4620878b01f50416003801a8207061400681ec81fb176c05740418082036a057c07d015d00c60188aec81c30e0c1a840dd80523df4053801b006a06e437c8f3b0dc21b8c5eb40a78bb6163c07b85f2812f025c0724059812e006a02acf7d003500c6016809d017e031402a808101d205ac01584bb0061015601689090063045c013c005181d007e053856c800b30f4002801f013a02fc06280e101f6016402a8c40803f30f407d83e3006214e457689d1139a30ec1b3857d003e03741588027214500c661e80590f422baa002c029066e001401840d781aa02dc06b407186ce006c07d83e300e2176c07e811b033202740bd82d314f103f62ed80fd24761df44348d75013903f62b78581015f02bc2f94071987a006c04e857d06ce050416980dd01f60f641e6853b00e2002a07dc0291689005605180b70029006e014801a8033042400c40cd819a006204bc0970031025604a8018810b021400c40938126006207cc50d003103de285801881eb041c00c40ef8a2a0062074c1030031039e08280188107020c00c40e381ee006206fc0e3003103160628018817f02fc00c408181020062014c0290031000e001801880ff01fc794407780ee3c9a06ec3e30289014e029828c81b711cc22c40158952005206bc4a1002903562828014819b141c00a40cb891e0052060c699002902d634a8014812b025400a4085810a0052053c46d0029028e2c980148037187400d8c9b014e2d6a00dcb5b192e028c588801b0a72324c64b80a3162202d410890a3116e03cc8d68c3e816b12ec1c2877f192e028c588857d003214e40eb830d072e45c445c8683016a1a4445f80c106621d9c0628269078a04d40ed40c186561e7a05ac539192502ce34d8014815f005428880188123024400c40a98dda0302053c1e90031028e0c78018813b09a400c409b806a06e4120402f963600ba04cce4108f6120471f408d9fe23fbc23e8e428027129400a808d0132004c725409988f61204724408d894a005480f8e4d08fa406a044c27d1d6101fe75a827d1df101e623d8ef480ef3acc13e8ef680d31ad42724067879a002a02bc18120bd01462818014808f1794003826080872c6c05e400f8b2a0052004c2330a65000e004873d0e721c9c39982eb05e203e405180030086070c65c862d0c16003a021c0090e660bac17887270e721cf407c80a3000612bc36740038006129400a8051008e28e4021807880a3000c252801500ae28e403c8e4104f6014202bc4a5002a1154028828302e901462289076808f011c240847b1c5e0a0c7324047808e0a0c7d18fad1c6210ec74240479cda11f483d4043890211ec732827b1c7d003e0628189259e117c109800f0331002601482eb05e200240dc8035209e000c083857b008e0f4425784fd0085011e17882eb001200a40dc8035020e000c82780e10e5e023400a880702e10026004804711920baa023c00905d60bc451c839e80132c6c178838b00521cd4397818905d60bc405581010b6e171405f80030012119c04681310029010e0b880e4806b09b406d40338c2e002419186b701b9004e80c847f203d) (ReplayFast.packedGroup 6 0x9d000a001c004800300023d2407a8efa800b027407e8001001200147ad40038016000a004c0090019001e003800c800700a4001817d043602a40d640038022003c00280cd00050046009800d000e001400a80108027176c07b8012801f0144007400d840200a45a98017001a32040168b02801b04fc00b801b235a4a143d78019102e24740068bf317ee029c63d401b87d6005c64085df0bb60274000800b002603dc07a805d20ea02347794017802e2d4c00d8bf8802f007400b8c7d1606008407089ba802f2d4c85188b7002e2fe200ec5e516a6001400e84eb0005005604e80f5002900060498000803728bc00040198986000200bc6210001004e0458000801b477c000400b85a60002004c6c90001001e27d8000800b01ac000c009020a005c006809d018a02fc01180370012000c0088001004e0f3403788ff000e0a2c03880051dea3be4009847b0109001e0048023004e0f3403788ff0002004400380871a7600e45c980730032002c04b400d8012008c02c809d018a039c033806f11fe036c006807900ee002a00bc09d03b20036011800d0349002e00580a111050036011800c801300cc00b8029001205a200cc023006e025402f804100c10016037802b026e01940cc8045000a330c0d74017804600dc04e80bf018a005c00c8091010200ac01d807e8033008c01b8021051600640d280ad00ee00ba00ccf97092d005e04e80c5017e008c01b8019012202040158087002e01fa00cc09d00463e5c0478086802b0694006cf311e0209cc1408eeb19863d6a004c1ad040200a401180330012027405f8015001a076424984f9116e223400c803f008d006603e8056802b002400c809d017e008c3c28055006a00540398031004a006c0de804c803702ac1c78073018a02fc04e8023006e007c00d4025804641d200fc075060212ec02180a50de9006e039802301d60cd412780630aea191402d80e300d1005604e83b70052008c00d80150349006e24b8a39013601bc0444015818a027407580150132159c259806d0049005604e8023017900260198023006e016404e80bf018a0d0c00f81d900921e145d380af014600d400a80310166178400d80b7001203c4025401f8046016404e80bf034a01f40f381bd092e007c02640198066008c01b803d003100360068192807b1e14011809d017e065c0ec8f011e62348c692827301923baa01bc16b01390066011803500aa00dc00c80bf00a500de0118037174e00d402a803d010602fc09b403d807a027c027809d0ace02f201ac055006e00cc014802300f608bc11a83ff006a13e40084035806a08ec6c188b7000e22ac07980b910220254067801880f70154019820d09de004202ac033041a016401f8029092622dc4468047843615143c780d904c900de01981290baa00dc01f8059047a079406984ce806f00cc0ec8002806700a40238055006e00b436e800f00660804104819d0ede08d40ae818c80bf017c058405381be04da00dc09500350036122800d025100ee05e807b00a6021a00dc03b0035026e1d4809a8167035c00d4097812e006a023c0ef003500ce023801a800b00cc00240178752005a058c157003502b60a4801a80a70ea402940ab8316006a04cc3a90af5024e37f844e811b0efc002408b8dfe095a044c101000901fe068800480fb131400d407b8752444203cc737003501de398801a80eb1c6c00d40738d2e006a038c72b003501be0c4800480db0c5c002406b8dfe075a032c313000900c658d84cd0061010e005801304e6010a030c0791df1017e0418136809f11c406f84e2809b1d1c00d404b8516018a024c77f03b101160b9800480130134024856d0012032a021c0e50132023201dc0b501aa005201bc04f0035009e0008ef08007000c013809c800700dc0018ab8806f000c00d809d018e18e44644035812642ca013c0011e010046008802709220272008c027002200d40b08113168100d614980119dee004400081d0804f009c77b80010139009e31c8f4b05122c6c7a48445076a3d1c38080238006006a00fc0c1003500060118011004e007c83a805d0156025400c80bb0002065c045401f8022008c0138037003e030404a8019012e02b418040278486021c35b844f064603043238095005d008e0088037004e090c04386b7089e0c8c3478022804f00dc0088035004e01140ea845a806b00dc6618649008a116c01d8273006900ee76f847b08fa3b8c28e8e0e806f3c9c03b828104e63d246618ee0804f009c1408035806e1474005402780f63d0c28e847d1c41007e324801b06f208743858f2d04e63b9a008c011013a090c04386b70646004404e8077010e007c31e80238c8e01fc01b847b0111007e008809d017e03140b58243010e113c88886b702920c8c322864701ca0214015813700dd004604e8a390179003e2ed807d0be5002602f809e800f001c00481fd0c8617bc04e400983fa02740218086800f07f401a800f002208540328309004e002400f8023007601840e08063016200ac2948007009601b2013cb1b002208540078065061200d40048011001e01941848023004d019610581ff1d6900460fe838b00d601d401a81fd00e200440d082ff051a009a008c07100d601d401a8011051a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28332 : (runProg 6 (evenMask 217) (s28332,get4 s28332 0) p28332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1751 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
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
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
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
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h62 h63 h64 h70 h78 h80 h87 h90 h94 h102 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28332 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3418,Z7644,(R u1 Z3 1)⟩,⟨Z991,(R (R (R Z4642 u62 62) u102 102) u126 126),Z991,Z991⟩,⟨Z1599,(R (R (R Z5570 u62 62) u87 87) u126 126),Z1599,Z1599⟩,⟨(R u49 Z2495 49),Z6696,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z172,Z3654,Z7833,Z172⟩,⟨Z1110,(R Z4859 u8 8),Z1110,Z1110⟩,⟨Z1856,(R (R (R Z5830 u62 62) u102 102) u126 126),Z1856,Z1856⟩,⟨Z2653,(R (R Z7065 u16 16) u80 80),Z2653,Z2653⟩⟩,⟨⟨Z389,Z3860,Z389,Z389⟩,⟨Z1254,(R Z5031 u102 102),Z1254,Z1254⟩,⟨(R Z2072 u8 8),(R (R Z6246 u16 16) u80 80),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2841,(R (R (R Z7342 u16 16) u64 64) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4307 u62 62) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u90 Z1441 90),Z5368,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u43 Z2251 43),Z6454,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3045 107),Z7428,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3495,Z7674,(R u65 Z28 65)⟩,⟨Z1007,(R (R Z4716 u62 62) u126 126),Z1007,Z1007⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5703 u62 62) u126 126),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z6775 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z192,Z3712,Z192,Z192⟩,⟨Z1152,(R Z4884 u8 8),Z1152,Z1152⟩,⟨Z1884,(R (R Z5968 u16 16) u80 80),Z1884,Z1884⟩,⟨Z2677,Z7273,Z2677,Z2677⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z3918 u87 87),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1342 90),Z5210,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6288 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2871,(R (R (R Z7361 u16 16) u64 64) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z4398 u87 87),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1457,(R Z5419 u87 87),Z1457,Z1457⟩,⟨(R u45 Z2301 45),(R Z6498 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3101,Z7468,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3547,(R Z7753 u64 64),(R u65 Z65 65)⟩,⟨Z1033,(R Z4775 u8 8),Z1033,Z1033⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5750 u62 62) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2551 113),Z6812,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u70 Z276 70),Z3763,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1168,(R Z4938 u87 87),Z1168,Z1168⟩,⟨(R Z1965 u6 6),Z6024,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2726 113),(R (R Z7310 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4066 u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1381,Z5259,Z1381,Z1381⟩,⟨(R u43 Z2213 43),Z6340,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2888,(R (R Z7378 u16 16) u80 80),Z2888,Z2888⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4504,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1507,(R (R Z5506 u62 62) u126 126),Z1507,Z1507⟩,⟨(R u109 Z2321 109),(R Z6572 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3307,(R Z7532 u94 94),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3601,(R Z7787 u94 94),(R u65 Z117 65)⟩,⟨Z1076,(R (R Z4799 u8 8) u87 87),Z1076,Z1076⟩,⟨Z1784,(R Z5792 u102 102),Z1784,Z1784⟩,⟨(R u113 Z2604 113),Z6858,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z331,Z3814,Z331,Z331⟩,⟨Z1238,Z4992,Z1238,Z1238⟩,⟨Z2043,Z6156,Z2043,Z2043⟩,⟨(R u63 Z2795 63),(R (R Z7326 u16 16) u80 80),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4224 u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1411,(R Z5328 u87 87),Z1411,Z1411⟩,⟨(R u107 Z2235 107),Z6392,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z2972 u26 26) u62 62),Z7398,(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z945,Z4580,Z945,Z945⟩,⟨Z1577,(R Z5544 u87 87),Z1577,Z1577⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6616,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3324,(R Z7600 u94 94),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3437,(R Z7652 u94 94),(R u1 Z9 1)⟩,⟨Z995,Z4676,Z995,Z995⟩,⟨(R Z1619 u87 87),(R (R (R Z5584 u62 62) u87 87) u126 126),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2506 113),(R Z6739 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z177,Z3674,(R Z7839 u64 64),Z177⟩,⟨(R u70 Z1124 70),(R (R Z4868 u8 8) u102 102),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1863,(R (R Z5845 u62 62) u126 126),Z1863,Z1863⟩,⟨Z2663,(R Z7138 u94 94),Z2663,Z2663⟩⟩,⟨⟨(R Z404 u80 80),Z3864,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1278 u26 26),Z5044,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2083,(R (R Z6254 u16 16) u80 80),Z2083,Z2083⟩,⟨Z2847,(R (R Z7347 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4362 u62 62) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1445,Z5375,Z1445,Z1445⟩,⟨(R u107 Z2271 107),Z6464,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3073 u64 64),(R Z7443 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,Z7679,(R u65 Z32 65)⟩,⟨Z1018,(R (R Z4737 u8 8) u87 87),Z1018,Z1018⟩,⟨Z1658,Z5714,Z1658,Z1658⟩,⟨(R u49 Z2523 49),Z6780,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3719,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1156,(R (R (R Z4892 u8 8) u62 62) u126 126),Z1156,Z1156⟩,⟨Z1888,Z5984,Z1888,Z1888⟩,⟨Z2681,(R (R Z7295 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z3988 u8 8),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1349 90),(R Z5224 u87 87),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6300,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2876,(R (R (R Z7365 u16 16) u80 80) u94 94),Z2876,Z2876⟩⟩,⟨⟨Z767,(R Z4406 u87 87),Z767,Z767⟩,⟨Z1466,(R Z5427 u87 87),Z1466,Z1466⟩,⟨(R u45 Z2309 45),Z6510,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3105,(R Z7478 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3559,(R Z7765 u64 64),(R u65 Z69 65)⟩,⟨Z1037,(R (R Z4785 u8 8) u87 87),Z1037,Z1037⟩,⟨Z1742,(R Z5764 u102 102),Z1742,Z1742⟩,⟨(R u113 Z2555 113),Z6822,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3771,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1206,Z4943,Z1206,Z1206⟩,⟨Z2006,Z6116,Z2006,Z2006⟩,⟨Z2750,(R (R Z7314 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R u107 Z545 107),(R Z4092 u102 102),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1385,Z5271,Z1385,Z1385⟩,⟨(R u43 Z2222 43),Z6354,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2892,(R (R Z7384 u16 16) u80 80),Z2892,Z2892⟩⟩,⟨⟨(R Z904 u26 26),(R Z4524 u102 102),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R Z1516 u94 94),(R (R Z5524 u87 87) u102 102),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2325 109),(R Z6580 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3311 u126 126) u127 127),(R Z7556 u64 64),(R (R Z3311 u126 126) u127 127),(R (R Z3311 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,(R (R Z7795 u64 64) u94 94),(R u65 Z127 65)⟩,⟨(R Z1091 u87 87),(R (R Z4817 u8 8) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z1815 107),Z5799,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2616 113),Z6870,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z344,Z3826,Z344,Z344⟩,⟨Z1242,Z5003,Z1242,Z1242⟩,⟨Z2048,Z6184,Z2048,Z2048⟩,⟨(R u63 Z2804 63),(R (R Z7330 u16 16) u80 80),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z593,Z4244,Z593,Z593⟩,⟨Z1420,(R Z5335 u87 87),Z1420,Z1420⟩,⟨(R u107 Z2239 107),Z6412,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u90 Z2988 90),Z7403,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z960,Z4596,Z960,Z960⟩,⟨(R u63 Z1581 63),(R (R Z5551 u87 87) u102 102),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R (R Z2457 u16 16) u47 47),Z6638,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3335,Z7608,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,(R Z7656 u94 94),(R u65 Z20 65)⟩,⟨Z999,Z4696,Z999,Z999⟩,⟨(R (R Z1623 u87 87) u127 127),Z5669,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2510 113),(R (R Z6767 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z184,Z3683,(R Z7847 u64 64),Z184⟩,⟨(R u70 Z1131 70),(R Z4872 u8 8),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1870,(R (R Z5855 u62 62) u126 126),Z1870,Z1870⟩,⟨Z2669,(R (R Z7175 u16 16) u80 80),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z434 65),Z3880,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1284 90),(R (R Z5052 u62 62) u126 126),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2093,(R (R Z6262 u16 16) u80 80),Z2093,Z2093⟩,⟨Z2856,(R (R (R Z7352 u16 16) u64 64) u80 80),Z2856,Z2856⟩⟩,⟨⟨(R u109 Z663 109),(R Z4380 u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1449,(R (R Z5388 u62 62) u126 126),Z1449,Z1449⟩,⟨(R u107 Z2275 107),Z6478,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3083,(R Z7454 u94 94),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3517,(R Z7686 u64 64),(R u1 Z38 1)⟩,⟨Z1022,(R Z4746 u8 8),Z1022,Z1022⟩,⟨(R Z1673 u94 94),(R (R Z5723 u62 62) u126 126),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2527 49),Z6788,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3735,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1160,(R (R (R Z4899 u8 8) u62 62) u126 126),Z1160,Z1160⟩,⟨(R u45 Z1898 45),(R Z5994 u94 94),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2708 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4016 u8 8),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5229 u87 87),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2177,Z6312,Z2177,Z2177⟩,⟨Z2880,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),Z2880,Z2880⟩⟩,⟨⟨(R Z775 u80 80),(R (R (R Z4414 u62 62) u87 87) u126 126),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1472,(R (R Z5462 u62 62) u126 126),Z1472,Z1472⟩,⟨(R u109 Z2313 109),Z6524,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3150 109),Z7483,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,(R Z7776 u94 94),(R u1 Z89 1)⟩,⟨Z1042,(R Z4790 u8 8),Z1042,Z1042⟩,⟨Z1754,(R (R Z5772 u62 62) u126 126),Z1754,Z1754⟩,⟨Z2575,Z6843,Z2575,Z2575⟩⟩,⟨⟨Z314,Z3794,Z314,Z314⟩,⟨Z1214,Z4948,Z1214,Z1214⟩,⟨(R Z2018 u47 47),Z6128,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2773,(R (R Z7318 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4115 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1395,(R (R Z5283 u62 62) u126 126),Z1395,Z1395⟩,⟨(R u107 Z2226 107),(R Z6366 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2928 113),(R (R Z7389 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u90 Z920 90),(R (R Z4547 u62 62) u126 126),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R (R Z1541 u26 26) u62 62),(R (R (R Z5530 u62 62) u87 87) u126 126),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨Z2329,(R Z6588 u94 94),Z2329,Z2329⟩,⟨(R Z3315 u127 127),Z7573,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨Z141,Z3633,Z7803,Z141⟩,⟨Z1096,(R Z4838 u8 8),Z1096,Z1096⟩,⟨(R u107 Z1828 107),(R (R Z5809 u62 62) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2637,(R (R Z7054 u16 16) u80 80),Z2637,Z2637⟩⟩,⟨⟨(R Z350 u87 87),Z3842,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1246,Z5014,Z1246,Z1246⟩,⟨Z2052,Z6208,Z2052,Z2052⟩,⟨Z2816,(R (R (R Z7334 u16 16) u80 80) u94 94),Z2816,Z2816⟩⟩,⟨⟨(R Z613 u80 80),(R Z4258 u87 87),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1430,Z5352,Z1430,Z1430⟩,⟨(R u43 Z2243 43),Z6428,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3009 43),Z7415,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z982,Z4612,Z982,Z982⟩,⟨(R u63 Z1585 63),(R (R (R Z5557 u62 62) u87 87) u126 126),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨Z2482,Z6664,Z2482,Z2482⟩,⟨Z3352,Z7618,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,Z7667,(R u65 Z24 65)⟩,⟨Z1003,(R (R Z4703 u62 62) u126 126),Z1003,Z1003⟩,⟨Z1627,(R (R (R Z5685 u62 62) u102 102) u126 126),Z1627,Z1627⟩,⟨(R u113 Z2514 113),(R (R Z6771 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z188,Z3691,Z188,Z188⟩,⟨(R u70 Z1140 70),(R (R Z4878 u8 8) u102 102),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1879,(R (R Z5866 u62 62) u126 126),Z1879,Z1879⟩,⟨Z2673,(R (R Z7183 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨Z455,Z3884,Z455,Z455⟩,⟨Z1306,Z5197,Z1306,Z1306⟩,⟨(R Z2098 u102 102),(R (R Z6278 u16 16) u80 80),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2867,(R (R Z7356 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R Z4390 u87 87) u102 102),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R u90 Z1453 90),(R (R Z5406 u62 62) u126 126),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨Z2294,Z6488,Z2294,Z2294⟩,⟨Z3096,(R Z7458 u94 94),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3524,Z7744,(R u1 Z45 1)⟩,⟨Z1027,(R (R Z4770 u8 8) u87 87),Z1027,Z1027⟩,⟨(R (R Z1677 u80 80) u94 94),Z5740,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u49 Z2531 49),Z6801,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3759,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1164,Z4926,Z1164,Z1164⟩,⟨Z1944,Z6012,Z1944,Z1944⟩,⟨(R u113 Z2718 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4040 u8 8),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1361,Z5248,Z1361,Z1361⟩,⟨Z2204,Z6328,Z2204,Z2204⟩,⟨Z2884,(R (R Z7373 u16 16) u80 80),Z2884,Z2884⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4480,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1492,(R (R Z5492 u62 62) u126 126),Z1492,Z1492⟩,⟨(R u109 Z2317 109),Z6552,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),Z7502,(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3585,(R Z7782 u94 94),(R u1 Z101 1)⟩,⟨Z1064,(R Z4794 u8 8),Z1064,Z1064⟩,⟨(R Z1779 u102 102),(R (R Z5784 u62 62) u126 126),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2588 49),(R Z6852 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z320,Z3800,Z320,Z320⟩,⟨Z1223,(R Z4968 u87 87),Z1223,Z1223⟩,⟨Z2026,Z6140,Z2026,Z2026⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R Z7322 u16 16) u80 80),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z559,Z4206,Z559,Z559⟩,⟨Z1407,(R (R Z5305 u62 62) u126 126),Z1407,Z1407⟩,⟨(R u107 Z2230 107),Z6380,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2949,(R (R Z7393 u16 16) u80 80),Z2949,Z2949⟩⟩,⟨⟨(R u90 Z927 90),Z4568,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1573,(R Z5537 u87 87),Z1573,Z1573⟩,⟨(R u109 Z2356 109),(R (R Z6598 u64 64) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3319,Z7593,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3641,(R Z7822 u64 64),(R Z164 u8 8)⟩,⟨Z1102,(R Z4849 u8 8),Z1102,Z1102⟩,⟨Z1847,(R Z5819 u102 102),Z1847,Z1847⟩,⟨Z2648,(R (R Z7060 u16 16) u80 80),Z2648,Z2648⟩⟩,⟨⟨(R u70 Z382 70),Z3848,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R Z1250 u87 87),(R Z5021 u102 102),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2060,(R (R Z6236 u16 16) u80 80),Z2060,Z2060⟩,⟨(R (R Z2837 u87 87) u127 127),(R (R Z7338 u16 16) u80 80),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R Z617 u80 80),Z4296,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1434 u26 26),(R (R Z5361 u62 62) u126 126),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2247 43),Z6444,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3019 43),(R Z7422 u64 64),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z986,(R Z4628 u102 102),Z986,Z986⟩,⟨Z1589,(R (R (R (R Z5564 u62 62) u87 87) u102 102) u126 126),Z1589,Z1589⟩,⟨(R Z2486 u80 80),Z6684,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3385,(R Z7626 u64 64),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3432,Z7645,(R u1 Z4 1)⟩,⟨Z992,(R (R (R Z4644 u62 62) u102 102) u126 126),Z992,Z992⟩,⟨Z1601,(R (R (R Z5575 u62 62) u87 87) u126 126),Z1601,Z1601⟩,⟨(R u49 Z2496 49),(R Z6698 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z173,Z3656,Z7834,Z173⟩,⟨Z1113,(R Z4861 u8 8),Z1113,Z1113⟩,⟨Z1858,(R (R (R Z5833 u62 62) u102 102) u126 126),Z1858,Z1858⟩,⟨Z2654,Z7074,Z2654,Z2654⟩⟩,⟨⟨(R u70 Z391 70),Z3861,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1267,(R (R (R Z5034 u62 62) u102 102) u126 126),Z1267,Z1267⟩,⟨Z2080,(R (R Z6248 u16 16) u80 80),Z2080,Z2080⟩,⟨Z2843,(R (R Z7343 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4308 u62 62) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u90 Z1442 90),Z5369,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2252 43),Z6456,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3047 u127 127),Z7429,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3496,Z7675,(R u65 Z29 65)⟩,⟨Z1008,(R (R Z4724 u62 62) u126 126),Z1008,Z1008⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5705 u62 62) u126 126),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2520 113),(R (R Z6777 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z193,Z3715,Z193,Z193⟩,⟨Z1153,(R Z4885 u8 8),Z1153,Z1153⟩,⟨Z1885,Z5972,Z1885,Z1885⟩,⟨Z2678,(R Z7286 u64 64),Z2678,Z2678⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z3919 u87 87),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1343 90),Z5211,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2873,(R (R (R Z7362 u16 16) u80 80) u94 94),Z2873,Z2873⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z4400 u87 87),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1458,(R Z5420 u87 87),Z1458,Z1458⟩,⟨(R u45 Z2306 45),Z6504,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3102,Z7469,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3553,(R Z7758 u64 64),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1034,(R Z4779 u8 8),Z1034,Z1034⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5756,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2552 113),Z6813,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3764,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1201,Z4940,Z1201,Z1201⟩,⟨(R Z1966 u6 6),(R Z6028 u64 64),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2731,(R (R (R Z7311 u16 16) u80 80) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u43 Z525 43),(R Z4068 u87 87),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1382,Z5262,Z1382,Z1382⟩,⟨(R u43 Z2214 43),(R Z6346 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2889,(R (R Z7379 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4506 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1513 u94 94),(R Z5521 u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2322 109),(R Z6574 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3308,(R (R Z7538 u64 64) u94 94),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3602,(R (R Z7790 u64 64) u94 94),(R u65 Z118 65)⟩,⟨Z1077,(R (R (R Z4811 u8 8) u62 62) u126 126),Z1077,Z1077⟩,⟨(R u43 Z1789 43),(R (R (R Z5794 u62 62) u102 102) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2605 113),Z6863,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z333,Z3817,Z333,Z333⟩,⟨Z1239,Z4993,Z1239,Z1239⟩,⟨Z2044,Z6160,Z2044,Z2044⟩,⟨(R u63 Z2796 63),(R (R Z7327 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z588 u16 16),Z4232,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1413,(R Z5329 u87 87),Z1413,Z1413⟩,⟨(R u107 Z2236 107),Z6396,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u90 Z2976 90),Z7399,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z957,(R (R Z4582 u62 62) u126 126),Z957,Z957⟩,⟨Z1578,(R Z5547 u87 87),Z1578,Z1578⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6620,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3325,(R Z7601 u94 94),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3439,(R Z7653 u94 94),(R u1 Z12 1)⟩,⟨Z996,Z4680,Z996,Z996⟩,⟨(R (R Z1620 u87 87) u127 127),Z5653,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u113 Z2507 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z178,Z3675,(R Z7841 u64 64),Z178⟩,⟨Z1125,(R Z4869 u8 8),Z1125,Z1125⟩,⟨Z1864,(R (R Z5848 u62 62) u126 126),Z1864,Z1864⟩,⟨Z2664,(R (R Z7144 u64 64) u94 94),Z2664,Z2664⟩⟩,⟨⟨Z406,Z3866,Z406,Z406⟩,⟨(R Z1279 u26 26),(R (R Z5045 u62 62) u126 126),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2084,(R (R Z6256 u16 16) u80 80),Z2084,Z2084⟩,⟨Z2850,(R (R Z7348 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4364 u62 62) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1446,Z5379,Z1446,Z1446⟩,⟨(R u107 Z2272 107),Z6466,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3075 u64 64),Z7446,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3503,(R Z7681 u64 64),(R u65 Z34 65)⟩,⟨Z1019,(R Z4740 u8 8),Z1019,Z1019⟩,⟨Z1660,(R (R Z5715 u62 62) u126 126),Z1660,Z1660⟩,⟨(R u49 Z2524 49),Z6781,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3721,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1157,(R Z4894 u8 8),Z1157,Z1157⟩,⟨Z1889,Z5986,Z1889,Z1889⟩,⟨(R u49 Z2682 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z3996 u8 8) u87 87),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1353 90),(R Z5225 u87 87),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2155,Z6302,Z2155,Z2155⟩,⟨Z2877,(R (R (R Z7366 u16 16) u80 80) u94 94),Z2877,Z2877⟩⟩,⟨⟨(R Z772 u80 80),(R Z4408 u87 87),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1467,(R Z5428 u87 87),Z1467,Z1467⟩,⟨(R u45 Z2310 45),Z6514,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u63 (R u45 Z3117 45) 63),Z7479,(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3560,(R Z7767 u64 64),(R u65 Z70 65)⟩,⟨Z1038,(R Z4787 u8 8),Z1038,Z1038⟩,⟨Z1743,(R (R (R Z5766 u62 62) u102 102) u126 126),Z1743,Z1743⟩,⟨(R u113 Z2556 113),Z6823,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3773,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1208,(R Z4944 u102 102),Z1208,Z1208⟩,⟨Z2012,Z6120,Z2012,Z2012⟩,⟨(R Z2756 u62 62),(R (R Z7315 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u107 Z547 107),Z4104,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1388,Z5272,Z1388,Z1388⟩,⟨(R u43 Z2223 43),Z6356,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2893,(R (R Z7385 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R Z905 u26 26),Z4536,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R Z1517 u94 94),(R Z5525 u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2326 109),(R Z6582 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3312 u126 126) u127 127),(R Z7569 u94 94),(R (R Z3312 u126 126) u127 127),(R (R Z3312 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,Z7797,(R u65 Z128 65)⟩,⟨Z1093,(R (R Z4822 u8 8) u87 87),Z1093,Z1093⟩,⟨(R u107 Z1818 107),(R (R Z5800 u62 62) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2617 113),(R Z6873 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3828,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1243,Z5009,Z1243,Z1243⟩,⟨Z2049,Z6188,Z2049,Z2049⟩,⟨(R u63 Z2805 63),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z599,(R (R Z4246 u62 62) u126 126),Z599,Z599⟩,⟨Z1421,(R Z5336 u87 87),Z1421,Z1421⟩,⟨(R u107 Z2240 107),(R Z6416 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u90 Z2992 90),Z7406,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z962,Z4600,Z962,Z962⟩,⟨(R u63 Z1582 63),(R Z5552 u87 87),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6640,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3337,Z7609,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,(R Z7657 u94 94),(R u65 Z21 65)⟩,⟨Z1000,Z4700,Z1000,Z1000⟩,⟨(R (R Z1624 u87 87) u127 127),(R (R Z5670 u62 62) u126 126),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2511 113),(R (R Z6768 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z185,Z3684,(R Z7848 u64 64),Z185⟩,⟨(R u70 Z1133 70),(R Z4873 u8 8),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1873,(R (R Z5858 u62 62) u126 126),Z1873,Z1873⟩,⟨Z2670,(R (R Z7176 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z437 65),Z3881,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1286 90),(R (R Z5054 u62 62) u126 126),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2094,(R (R Z6264 u16 16) u80 80),Z2094,Z2094⟩,⟨Z2859,(R (R (R Z7353 u16 16) u80 80) u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u109 Z664 109),(R Z4384 u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u90 Z1450 90),(R (R (R Z5395 u62 62) u102 102) u126 126),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2276 107),Z6480,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3089,(R Z7455 u94 94),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3519,(R Z7701 u94 94),(R u1 Z39 1)⟩,⟨Z1023,(R Z4748 u8 8),Z1023,Z1023⟩,⟨(R (R Z1674 u80 80) u94 94),(R Z5727 u102 102),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u49 Z2528 49),Z6789,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3739,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1161,(R (R (R Z4901 u8 8) u62 62) u126 126),Z1161,Z1161⟩,⟨(R u109 Z1930 109),(R Z5996 u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2712 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4020 u8 8) u102 102),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5231 u87 87),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2178,(R Z6314 u94 94),Z2178,Z2178⟩,⟨Z2881,(R (R Z7370 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨Z776,(R (R (R Z4416 u62 62) u87 87) u126 126),Z776,Z776⟩,⟨Z1475,(R (R Z5471 u62 62) u126 126),Z1475,Z1475⟩,⟨(R u109 Z2314 109),(R Z6534 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3151 109),(R Z7485 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3578,(R Z7777 u94 94),(R u1 Z91 1)⟩,⟨Z1044,(R (R Z4791 u8 8) u102 102),Z1044,Z1044⟩,⟨Z1755,(R (R Z5777 u62 62) u126 126),Z1755,Z1755⟩,⟨(R u49 Z2576 49),(R Z6849 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z315,Z3795,Z315,Z315⟩,⟨Z1216,Z4949,Z1216,Z1216⟩,⟨(R Z2020 u47 47),Z6132,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R (R Z7319 u16 16) u64 64) u80 80),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4116 u62 62) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1397,(R (R (R Z5290 u62 62) u102 102) u126 126),Z1397,Z1397⟩,⟨(R u107 Z2227 107),(R Z6368 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2934 113),(R (R Z7390 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u90 Z923 90),(R (R Z4548 u62 62) u126 126),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R (R (R Z1544 u14 14) u26 26) u62 62),(R Z5532 u87 87),(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R (R Z1544 u14 14) u26 26) u62 62)⟩,⟨(R u45 Z2330 45),(R Z6590 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3316 u126 126),Z7574,(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩⟩,⟨⟨⟨Z156,Z3635,(R Z7814 u64 64),Z156⟩,⟨Z1097,(R Z4840 u8 8),Z1097,Z1097⟩,⟨Z1837,(R (R Z5812 u62 62) u126 126),Z1837,Z1837⟩,⟨Z2645,(R (R Z7055 u16 16) u80 80),Z2645,Z2645⟩⟩,⟨⟨(R Z351 u87 87),Z3843,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1247,Z5015,Z1247,Z1247⟩,⟨Z2054,Z6216,Z2054,Z2054⟩,⟨Z2819,(R (R Z7335 u16 16) u80 80),Z2819,Z2819⟩⟩,⟨⟨(R Z614 u80 80),(R Z4260 u87 87),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1431,Z5353,Z1431,Z1431⟩,⟨(R u43 Z2244 43),Z6432,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u63 (R u43 Z3011 43) 63),Z7417,(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R Z983 u87 87),(R (R Z4614 u62 62) u126 126),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1586,(R (R Z5561 u87 87) u102 102),Z1586,Z1586⟩,⟨(R Z2483 u80 80),Z6674,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3355,Z7619,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,Z7668,(R u65 Z25 65)⟩,⟨Z1004,(R (R Z4704 u62 62) u126 126),Z1004,Z1004⟩,⟨Z1630,(R (R Z5691 u62 62) u126 126),Z1630,Z1630⟩,⟨(R u113 Z2515 113),(R (R Z6772 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z189,Z3707,Z189,Z189⟩,⟨(R Z1143 u94 94),(R (R Z4879 u8 8) u102 102),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1880,(R (R Z5869 u62 62) u126 126),Z1880,Z1880⟩,⟨Z2674,(R (R Z7184 u16 16) u80 80),Z2674,Z2674⟩⟩,⟨⟨Z459,Z3885,Z459,Z459⟩,⟨(R u90 Z1335 90),Z5199,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2099 u102 102),(R (R Z6280 u16 16) u80 80),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2868,(R (R Z7357 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z724,(R (R Z4392 u87 87) u102 102),Z724,Z724⟩,⟨(R u90 Z1454 90),(R (R Z5410 u62 62) u126 126),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u45 Z2298 45),(R Z6492 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3097,(R (R Z7460 u64 64) u94 94),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3528,(R Z7747 u64 64),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1028,(R Z4772 u8 8),Z1028,Z1028⟩,⟨Z1678,(R (R Z5741 u62 62) u126 126),Z1678,Z1678⟩,⟨(R u49 Z2532 49),Z6806,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3760,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1165,Z4927,Z1165,Z1165⟩,⟨Z1946,Z6014,Z1946,Z1946⟩,⟨(R u113 Z2719 113),(R (R Z7307 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R (R Z4042 u8 8) u62 62) u126 126),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1362,Z5252,Z1362,Z1362⟩,⟨Z2205,Z6332,Z2205,Z2205⟩,⟨Z2885,(R (R Z7374 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4482 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1503,(R (R Z5497 u62 62) u126 126),Z1503,Z1503⟩,⟨(R u109 Z2318 109),Z6554,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u63 (R Z3235 u47 47) 63) u64 64),(R Z7503 u94 94),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3591,(R Z7783 u94 94),(R u1 Z104 1)⟩,⟨Z1065,(R Z4795 u8 8),Z1065,Z1065⟩,⟨(R Z1780 u102 102),(R (R Z5786 u62 62) u126 126),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2591 49),(R Z6853 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3810,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1224 u8 8),(R (R Z4971 u87 87) u102 102),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2032,Z6144,Z2032,Z2032⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R (R Z7323 u16 16) u80 80) u94 94),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z565,Z4208,Z565,Z565⟩,⟨Z1408,(R (R Z5308 u62 62) u126 126),Z1408,Z1408⟩,⟨(R u107 Z2232 107),Z6384,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2960,(R (R (R Z7394 u16 16) u64 64) u80 80),Z2960,Z2960⟩⟩,⟨⟨Z932,Z4570,Z932,Z932⟩,⟨Z1574,(R Z5538 u87 87),Z1574,Z1574⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z6600 u64 64) u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3321,(R Z7597 u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z165,Z3649,Z7823,Z165⟩,⟨Z1104,(R Z4854 u8 8),Z1104,Z1104⟩,⟨Z1849,(R (R (R Z5821 u62 62) u102 102) u126 126),Z1849,Z1849⟩,⟨Z2650,(R (R Z7061 u16 16) u80 80),Z2650,Z2650⟩⟩,⟨⟨(R u70 Z383 70),Z3854,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R Z1251 u87 87),Z5024,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2061,(R (R Z6240 u16 16) u80 80),Z2061,Z2061⟩,⟨(R (R Z2838 u87 87) u127 127),(R (R Z7339 u16 16) u80 80),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨Z618,Z4300,Z618,Z618⟩,⟨(R Z1435 u26 26),Z5364,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2248 43),(R Z6448 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3028 107),Z7424,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z988 u87 87),(R Z4632 u102 102),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u63 Z1590 63),(R Z5567 u87 87),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u49 Z2490 49),(R Z6688 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3388,Z7627,Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3433,Z7647,(R u1 Z5 1)⟩,⟨Z993,Z4656,Z993,Z993⟩,⟨Z1604,(R (R (R Z5579 u62 62) u87 87) u126 126),Z1604,Z1604⟩,⟨(R u49 Z2499 49),(R Z6700 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z174,Z3671,(R Z7836 u64 64),Z174⟩,⟨(R Z1118 u6 6),(R Z4863 u8 8),(R Z1118 u6 6),(R Z1118 u6 6)⟩,⟨Z1859,(R (R (R Z5835 u62 62) u102 102) u126 126),Z1859,Z1859⟩,⟨Z2660,Z7077,Z2660,Z2660⟩⟩,⟨⟨(R u70 Z392 70),Z3862,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R Z1275 u26 26),(R (R Z5040 u62 62) u126 126),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2081,(R (R Z6252 u16 16) u80 80),Z2081,Z2081⟩,⟨Z2844,(R (R (R Z7344 u16 16) u80 80) u94 94),Z2844,Z2844⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4344,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u90 Z1443 90),Z5370,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2269 107),(R Z6458 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3052,Z7430,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,(R Z7677 u64 64),(R u65 Z30 65)⟩,⟨Z1009,(R Z4734 u8 8),Z1009,Z1009⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5709 u102 102),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z194,Z3716,Z194,Z194⟩,⟨Z1154,(R Z4886 u8 8),Z1154,Z1154⟩,⟨Z1886,Z5976,Z1886,Z1886⟩,⟨Z2679,(R (R Z7293 u16 16) u80 80),Z2679,Z2679⟩⟩,⟨⟨(R u78 Z486 78),(R Z3984 u8 8),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1347 90),(R (R Z5220 u62 62) u126 126),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2874,(R (R (R Z7363 u16 16) u80 80) u94 94),Z2874,Z2874⟩⟩,⟨⟨(R Z750 u47 47),(R Z4402 u87 87),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1459,(R Z5424 u87 87),Z1459,Z1459⟩,⟨(R u45 Z2307 45),Z6506,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3103,Z7474,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3555,Z7759,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1035,(R Z4781 u8 8),Z1035,Z1035⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5759 u62 62) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2553 113),Z6814,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3765,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1203,Z4941,Z1203,Z1203⟩,⟨(R Z1967 u6 6),(R (R Z6108 u16 16) u80 80),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2734,(R (R Z7312 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u43 Z531 43),Z4084,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1383,(R (R Z5266 u62 62) u126 126),Z1383,Z1383⟩,⟨(R u43 Z2217 43),(R Z6348 u64 64),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2890,(R (R (R Z7382 u16 16) u64 64) u80 80),Z2890,Z2890⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4508 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1514 u94 94),(R Z5522 u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2323 109),(R Z6576 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3309,Z7543,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3613,(R Z7791 u94 94),(R u65 Z125 65)⟩,⟨(R Z1089 u87 87),(R (R Z4815 u8 8) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u43 Z1801 43),Z5797,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2613 113),Z6865,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z335,Z3823,Z335,Z335⟩,⟨Z1240,Z4999,Z1240,Z1240⟩,⟨Z2046,(R Z6168 u64 64),Z2046,Z2046⟩,⟨Z2797,(R (R Z7328 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨Z589,Z4236,Z589,Z589⟩,⟨Z1418,(R Z5330 u87 87),Z1418,Z1418⟩,⟨(R u107 Z2237 107),(R Z6400 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u90 Z2982 90),Z7401,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z958,(R (R Z4584 u62 62) u126 126),Z958,Z958⟩,⟨(R u63 Z1579 63),(R Z5548 u87 87),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨Z2435,Z6624,Z2435,Z2435⟩,⟨Z3326,(R Z7602 u94 94),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3460,(R Z7654 u94 94),(R u1 Z18 1)⟩,⟨Z997,Z4684,Z997,Z997⟩,⟨(R Z1621 u127 127),Z5654,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2508 113),(R (R Z6765 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z179,Z3680,Z7843,Z179⟩,⟨(R u70 Z1127 70),(R Z4870 u8 8),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1866,(R (R Z5850 u62 62) u126 126),Z1866,Z1866⟩,⟨Z2666,Z7149,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z414 1),Z3868,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1281 90),Z5048,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2085,(R (R (R Z6258 u16 16) u80 80) u94 94),Z2085,Z2085⟩,⟨Z2852,(R (R Z7349 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u109 Z659 109),(R Z4376 u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1447,(R (R Z5380 u62 62) u126 126),Z1447,Z1447⟩,⟨(R u107 Z2273 107),Z6468,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3077 u64 64),Z7448,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3505,Z7682,Z35⟩,⟨Z1020,(R Z4741 u8 8),Z1020,Z1020⟩,⟨Z1669,Z5720,Z1669,Z1669⟩,⟨(R u49 Z2525 49),(R Z6784 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3722,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1158,(R Z4895 u8 8),Z1158,Z1158⟩,⟨Z1890,Z5988,Z1890,Z1890⟩,⟨(R u49 Z2688 49),(R (R (R Z7298 u16 16) u80 80) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4004 u8 8),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5226 u87 87),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2175,Z6304,Z2175,Z2175⟩,⟨Z2878,(R (R (R Z7367 u16 16) u80 80) u94 94),Z2878,Z2878⟩⟩,⟨⟨(R Z773 u80 80),(R Z4410 u87 87),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1468,(R (R (R Z5429 u62 62) u87 87) u126 126),Z1468,Z1468⟩,⟨(R u45 Z2311 45),Z6516,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u63 (R u45 Z3119 45) 63),Z7480,(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3561,(R Z7772 u94 94),(R u65 Z71 65)⟩,⟨Z1040,(R Z4788 u8 8),Z1040,Z1040⟩,⟨Z1748,Z5769,Z1748,Z1748⟩,⟨(R u113 Z2557 113),Z6824,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z3774,(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨Z1210,Z4946,Z1210,Z1210⟩,⟨Z2015,Z6122,Z2015,Z2015⟩,⟨Z2757,(R (R Z7316 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4113 u62 62) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1391,(R (R Z5275 u62 62) u126 126),Z1391,Z1391⟩,⟨(R u43 Z2224 43),Z6360,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u49 Z2902 49),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z906,(R (R Z4545 u62 62) u126 126),Z906,Z906⟩,⟨Z1521,(R Z5527 u87 87),Z1521,Z1521⟩,⟨(R u109 Z2327 109),(R Z6584 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3313 u126 126) u127 127),Z7570,(R (R Z3313 u126 126) u127 127),(R (R Z3313 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,Z7798,(R u65 Z130 65)⟩,⟨(R Z1094 u87 87),(R (R Z4823 u8 8) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u107 Z1819 107),(R (R Z5805 u62 62) u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2626,Z6874,Z2626,Z2626⟩⟩,⟨⟨Z348,Z3829,Z348,Z348⟩,⟨Z1244,(R (R Z5010 u62 62) u126 126),Z1244,Z1244⟩,⟨Z2050,(R Z6198 u94 94),Z2050,Z2050⟩,⟨(R u63 Z2807 63),(R (R Z7332 u16 16) u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z606,(R (R Z4247 u62 62) u126 126),Z606,Z606⟩,⟨Z1422,(R Z5337 u87 87),Z1422,Z1422⟩,⟨(R u107 Z2241 107),Z6420,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2993 u126 126),Z7411,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z970,Z4604,Z970,Z970⟩,⟨Z1583,(R Z5554 u87 87),Z1583,Z1583⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6648,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3339,Z7612,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,(R (R Z7659 u64 64) u94 94),(R u65 Z22 65)⟩,⟨Z1001,(R (R Z4701 u62 62) u126 126),Z1001,Z1001⟩,⟨Z1625,(R Z5672 u102 102),Z1625,Z1625⟩,⟨(R u113 Z2512 113),(R (R Z6769 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z186,Z3686,(R Z7850 u64 64),Z186⟩,⟨Z1134,(R (R (R Z4874 u8 8) u62 62) u126 126),Z1134,Z1134⟩,⟨Z1875,(R (R Z5860 u62 62) u126 126),Z1875,Z1875⟩,⟨Z2671,(R (R (R Z7179 u16 16) u80 80) u94 94),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z440 65),Z3882,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1287 90),(R Z5194 u87 87),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2095,(R (R Z6272 u16 16) u80 80),Z2095,Z2095⟩,⟨(R Z2865 u64 64),(R (R Z7354 u16 16) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4386 u87 87),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u90 Z1451 90),Z5398,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2277 107),Z6482,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3091,(R Z7456 u94 94),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3521,Z7708,(R u1 Z43 1)⟩,⟨Z1025,(R (R (R Z4749 u8 8) u62 62) u126 126),Z1025,Z1025⟩,⟨(R (R Z1675 u80 80) u94 94),(R (R (R Z5730 u62 62) u102 102) u126 126),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u49 Z2529 49),Z6794,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3756,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1162,Z4921,Z1162,Z1162⟩,⟨(R u109 Z1931 109),Z6000,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2713 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4032 u8 8),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R (R Z5233 u62 62) u87 87) u126 126),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2201,(R Z6316 u94 94),Z2201,Z2201⟩,⟨Z2882,(R (R Z7371 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨Z830,Z4472,Z830,Z830⟩,⟨Z1477,(R (R Z5479 u62 62) u126 126),Z1477,Z1477⟩,⟨(R u109 Z2315 109),(R Z6536 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3153 u126 126) u127 127),Z7489,(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3579,(R Z7779 u94 94),(R u1 Z92 1)⟩,⟨Z1051,(R Z4792 u8 8),Z1051,Z1051⟩,⟨Z1772,Z5780,Z1772,Z1772⟩,⟨(R u49 Z2578 49),(R Z6850 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z317,Z3797,Z317,Z317⟩,⟨Z1219,(R (R Z4950 u62 62) u126 126),Z1219,Z1219⟩,⟨(R Z2021 u47 47),(R Z6134 u94 94),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R Z2782 u126 126),(R (R Z7320 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u107 Z557 107),Z4196,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1398,(R (R Z5296 u62 62) u126 126),Z1398,Z1398⟩,⟨(R u107 Z2228 107),Z6372,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2942,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u90 Z924 90),Z4556,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R (R (R Z1545 u14 14) u26 26) u62 62),(R Z5533 u87 87),(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R (R Z1545 u14 14) u26 26) u62 62)⟩,⟨(R u45 Z2331 45),(R Z6592 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3317,(R Z7577 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z161,Z3637,Z7818,Z161⟩,⟨Z1099,(R Z4846 u8 8),Z1099,Z1099⟩,⟨Z1841,(R (R Z5814 u62 62) u126 126),Z1841,Z1841⟩,⟨Z2646,(R (R Z7056 u16 16) u80 80),Z2646,Z2646⟩⟩,⟨⟨(R Z352 u87 87),Z3845,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1248 u87 87),Z5018,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2055,Z6218,Z2055,Z2055⟩,⟨(R Z2834 u127 127),(R (R Z7336 u16 16) u80 80),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z615,Z4280,Z615,Z615⟩,⟨Z1432,Z5357,Z1432,Z1432⟩,⟨(R u43 Z2245 43),Z6436,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3015 43),Z7418,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z984 u87 87),(R (R Z4616 u62 62) u126 126),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u63 Z1587 63),(R (R Z5562 u87 87) u102 102),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R Z2484 u80 80),Z6676,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3357,(R Z7622 u64 64),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3491,(R Z7672 u64 64),(R u65 Z26 65)⟩,⟨Z1005,Z4712,Z1005,Z1005⟩,⟨Z1636,(R (R Z5696 u62 62) u126 126),Z1636,Z1636⟩,⟨(R u113 Z2516 113),(R (R Z6773 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z190,Z3708,Z190,Z190⟩,⟨Z1149,(R (R Z4880 u8 8) u102 102),Z1149,Z1149⟩,⟨Z1881,Z5960,Z1881,Z1881⟩,⟨Z2675,(R (R (R Z7187 u16 16) u64 64) u80 80),Z2675,Z2675⟩⟩,⟨⟨Z463,Z3886,Z463,Z463⟩,⟨(R u90 Z1336 90),(R (R Z5206 u62 62) u126 126),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2100,(R (R Z6282 u16 16) u80 80),Z2100,Z2100⟩,⟨Z2869,(R (R Z7358 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4394 u87 87),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u90 Z1455 90),(R (R Z5413 u62 62) u126 126),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 Z2299 45),Z6494,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3098,Z7464,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3545,Z7748,(R u65 Z63 65)⟩,⟨Z1030,(R Z4773 u8 8),Z1030,Z1030⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5745 u62 62) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6809 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3761,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1166,Z4928,Z1166,Z1166⟩,⟨Z1955,Z6016,Z1955,Z1955⟩,⟨(R u113 Z2720 113),(R (R Z7308 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z512,(R (R (R Z4044 u8 8) u62 62) u126 126),Z512,Z512⟩,⟨Z1365,(R (R Z5256 u62 62) u126 126),Z1365,Z1365⟩,⟨Z2206,Z6334,Z2206,Z2206⟩,⟨Z2886,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2886,Z2886⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4484 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1505,(R (R Z5501 u62 62) u126 126),Z1505,Z1505⟩,⟨(R u109 Z2319 109),Z6560,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),Z7507,(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3598,(R Z7784 u94 94),(R u65 Z115 65)⟩,⟨Z1067,(R Z4796 u8 8),Z1067,Z1067⟩,⟨Z1781,(R Z5789 u102 102),Z1781,Z1781⟩,⟨(R u113 Z2602 113),(R (R Z6855 u64 64) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z328,Z3811,Z328,Z328⟩,⟨(R Z1226 u8 8),(R Z4976 u87 87),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2038,Z6148,Z2038,Z2038⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R Z7324 u16 16) u80 80),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z567,Z4216,Z567,Z567⟩,⟨Z1409,(R (R Z5310 u62 62) u126 126),Z1409,Z1409⟩,⟨(R u107 Z2233 107),Z6386,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z2968 u26 26) u62 62),(R (R (R Z7396 u16 16) u64 64) u80 80),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z936,Z4572,Z936,Z936⟩,⟨Z1575,(R (R (R Z5540 u62 62) u87 87) u126 126),Z1575,Z1575⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6604,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3322,(R Z7598 u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3652,(R Z7826 u64 64),(R Z166 u8 8)⟩,⟨Z1106,(R Z4856 u8 8),Z1106,Z1106⟩,⟨Z1850,(R (R (R Z5826 u62 62) u102 102) u126 126),Z1850,Z1850⟩,⟨Z2651,(R (R Z7062 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z385,Z3858,Z385,Z385⟩,⟨(R Z1252 u87 87),Z5026,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2063,(R (R Z6242 u16 16) u80 80),Z2063,Z2063⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R Z7340 u16 16) u80 80),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4305 u62 62) u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1439 u26 26),(R Z5365 u102 102),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u43 Z2249 43),Z6450,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3033 107),(R Z7425 u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z989,(R Z4636 u102 102),Z989,Z989⟩,⟨(R u63 Z1591 63),(R Z5568 u87 87),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u49 Z2491 49),Z6692,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3412,Z7628,Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3434,Z7648,(R u1 Z8 1)⟩,⟨Z994,(R (R Z4668 u62 62) u126 126),Z994,Z994⟩,⟨Z1610,(R (R (R Z5582 u62 62) u87 87) u126 126),Z1610,Z1610⟩,⟨(R u49 Z2505 49),(R Z6708 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z176,Z3672,Z7837,Z176⟩,⟨Z1122,(R (R (R Z4866 u8 8) u62 62) u126 126),Z1122,Z1122⟩,⟨Z1862,Z5843,Z1862,Z1862⟩,⟨Z2661,(R Z7098 u94 94),Z2661,Z2661⟩⟩,⟨⟨(R u70 Z395 70),Z3863,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R Z1276 u26 26),Z5042,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2082,(R (R Z6253 u16 16) u80 80),Z2082,Z2082⟩,⟨Z2846,(R (R Z7345 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4356,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1444,(R (R Z5371 u62 62) u126 126),Z1444,Z1444⟩,⟨(R u107 Z2270 107),(R Z6460 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3067,(R Z7433 u64 64),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,Z7678,(R u65 Z31 65)⟩,⟨Z1016,(R Z4735 u8 8),Z1016,Z1016⟩,⟨Z1656,Z5710,Z1656,Z1656⟩,⟨Z2522,Z6779,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z206 1),Z3718,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1155,(R (R (R Z4887 u8 8) u62 62) u126 126),Z1155,Z1155⟩,⟨Z1887,Z5980,Z1887,Z1887⟩,⟨Z2680,(R (R Z7294 u16 16) u80 80),Z2680,Z2680⟩⟩,⟨⟨(R u90 Z488 90),(R Z3986 u8 8),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1348 90),(R Z5223 u87 87),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6296,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2875,(R (R (R Z7364 u16 16) u80 80) u94 94),Z2875,Z2875⟩⟩,⟨⟨Z764,(R Z4404 u87 87),Z764,Z764⟩,⟨Z1464,(R Z5426 u87 87),Z1464,Z1464⟩,⟨(R u45 Z2308 45),Z6508,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3104,Z7475,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3557,Z7764,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1036,(R (R (R Z4782 u8 8) u62 62) u126 126),Z1036,Z1036⟩,⟨Z1731,(R Z5763 u102 102),Z1731,Z1731⟩,⟨(R u113 Z2554 113),(R Z6820 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u70 Z285 70),Z3767,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1205,Z4942,Z1205,Z1205⟩,⟨(R Z1969 u6 6),Z6112,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2744,(R (R Z7313 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨(R u107 Z542 107),Z4088,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1384,Z5270,Z1384,Z1384⟩,⟨(R u43 Z2218 43),Z6352,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2891,(R (R Z7383 u16 16) u80 80),Z2891,Z2891⟩⟩,⟨⟨Z883,Z4520,Z883,Z883⟩,⟨(R Z1515 u94 94),(R Z5523 u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2324 109),(R Z6578 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3310,Z7546,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,(R (R Z7793 u64 64) u94 94),(R u65 Z126 65)⟩,⟨(R Z1090 u87 87),(R (R Z4816 u8 8) u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1807,Z5798,Z1807,Z1807⟩,⟨(R u113 Z2614 113),(R Z6868 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z341,Z3825,Z341,Z341⟩,⟨Z1241,(R (R Z5000 u62 62) u126 126),Z1241,Z1241⟩,⟨Z2047,Z6180,Z2047,Z2047⟩,⟨(R u63 Z2801 63),(R (R Z7329 u16 16) u80 80),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R Z590 u16 16),Z4240,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1419,(R Z5331 u87 87),Z1419,Z1419⟩,⟨(R u107 Z2238 107),Z6404,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u90 Z2987 90),(R Z7402 u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z959,(R Z4592 u102 102),Z959,Z959⟩,⟨Z1580,(R (R (R Z5549 u62 62) u87 87) u126 126),Z1580,Z1580⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z6628 u64 64),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3328,(R (R Z7604 u64 64) u94 94),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3462,(R Z7655 u94 94),(R u65 Z19 65)⟩,⟨Z998,(R (R Z4688 u62 62) u126 126),Z998,Z998⟩,⟨(R (R Z1622 u87 87) u127 127),(R (R Z5661 u62 62) u126 126),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2509 113),(R (R Z6766 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z181,Z3682,(R Z7845 u64 64),Z181⟩,⟨Z1128,(R Z4871 u8 8),Z1128,Z1128⟩,⟨Z1867,Z5854,Z1867,Z1867⟩,⟨Z2667,(R (R Z7174 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z420 1),Z3875,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u90 Z1283 90),(R (R Z5049 u62 62) u126 126),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2092,(R (R (R Z6260 u16 16) u80 80) u94 94),Z2092,Z2092⟩,⟨Z2853,(R (R Z7350 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R u109 Z660 109),(R Z4378 u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1448,Z5383,Z1448,Z1448⟩,⟨(R u107 Z2274 107),Z6476,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3078 u64 64),(R Z7453 u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3506,(R Z7684 u64 64),(R u1 Z37 1)⟩,⟨Z1021,(R (R Z4743 u8 8) u102 102),Z1021,Z1021⟩,⟨(R (R Z1672 u80 80) u94 94),Z5722,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u49 Z2526 49),Z6786,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3733,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1159,(R (R (R Z4896 u8 8) u62 62) u126 126),Z1159,Z1159⟩,⟨(R u45 Z1892 45),Z5992,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2694 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4012 u8 8),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5228 u87 87),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2176,Z6308,Z2176,Z2176⟩,⟨Z2879,(R (R (R Z7368 u16 16) u80 80) u94 94),Z2879,Z2879⟩⟩,⟨⟨(R Z774 u80 80),(R Z4412 u87 87),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1471,(R (R Z5452 u62 62) u126 126),Z1471,Z1471⟩,⟨(R (R u45 Z2312 45) u47 47),Z6518,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R Z7482 u64 64),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩⟩,⟨⟨⟨Z88,Z3572,(R (R Z7775 u64 64) u94 94),Z88⟩,⟨Z1041,(R Z4789 u8 8),Z1041,Z1041⟩,⟨Z1751,Z5771,Z1751,Z1751⟩,⟨(R u113 Z2558 113),Z6825,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z300,Z3793,Z300,Z300⟩,⟨Z1212,Z4947,Z1212,Z1212⟩,⟨(R Z2017 u47 47),Z6124,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2764,(R (R Z7317 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4114 u62 62) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1393,Z5279,Z1393,Z1393⟩,⟨(R (R u43 Z2225 43) u47 47),Z6364,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u49 Z2911 49),(R (R Z7388 u16 16) u80 80),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4546 u62 62) u126 126),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5529 u87 87),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 Z2328 109),(R Z6586 u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3314 u126 126) u127 127),Z7572,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨Z139,Z3620,(R Z7802 u64 64),Z139⟩,⟨Z1095,(R (R (R (R Z4824 u8 8) u62 62) u87 87) u126 126),Z1095,Z1095⟩,⟨(R u107 Z1827 107),Z5807,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2628,(R Z6877 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R Z349 u87 87),Z3830,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1245,(R Z5013 u102 102),Z1245,Z1245⟩,⟨Z2051,Z6204,Z2051,Z2051⟩,⟨Z2810,(R (R Z7333 u16 16) u80 80),Z2810,Z2810⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4248 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1423,(R (R (R Z5338 u62 62) u87 87) u126 126),Z1423,Z1423⟩,⟨Z2242,Z6424,Z2242,Z2242⟩,⟨(R u63 (R u43 Z3005 43) 63),(R Z7414 u94 94),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨Z971,Z4608,Z971,Z971⟩,⟨Z1584,(R Z5555 u87 87),Z1584,Z1584⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6660,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3351,Z7613,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,Z7663,(R u65 Z23 65)⟩,⟨Z1002,(R (R Z4702 u62 62) u126 126),Z1002,Z1002⟩,⟨Z1626,(R (R Z5678 u62 62) u126 126),Z1626,Z1626⟩,⟨(R u113 Z2513 113),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z187,Z3688,Z187,Z187⟩,⟨(R u70 Z1137 70),(R (R Z4876 u8 8) u102 102),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1876,(R (R Z5864 u62 62) u126 126),Z1876,Z1876⟩,⟨Z2672,(R (R Z7180 u16 16) u80 80),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z446 65),Z3883,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1292,Z5196,Z1292,Z1292⟩,⟨(R Z2096 u102 102),(R (R Z6276 u16 16) u80 80),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R Z2866 u64 64),(R (R Z7355 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R Z4388 u87 87),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u90 Z1452 90),Z5405,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2278 107),Z6484,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3095,(R Z7457 u94 94),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3522,(R Z7722 u64 64),(R u1 Z44 1)⟩,⟨Z1026,(R Z4768 u8 8),Z1026,Z1026⟩,⟨(R Z1676 u80 80),(R (R Z5736 u62 62) u126 126),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u49 Z2530 49),(R Z6797 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3758,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1163,(R Z4923 u87 87),Z1163,Z1163⟩,⟨(R Z1939 u102 102),Z6008,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2714 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4036 u8 8),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1360,Z5247,Z1360,Z1360⟩,⟨Z2203,Z6320,Z2203,Z2203⟩,⟨Z2883,(R (R Z7372 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4476,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1483,(R (R (R Z5486 u62 62) u102 102) u126 126),Z1483,Z1483⟩,⟨(R u109 Z2316 109),Z6540,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),(R Z7492 u94 94),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3581,(R (R Z7781 u64 64) u94 94),(R u1 Z100 1)⟩,⟨Z1063,(R Z4793 u8 8),Z1063,Z1063⟩,⟨(R Z1778 u102 102),(R (R Z5781 u62 62) u126 126),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2579 49),(R Z6851 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z318,Z3799,Z318,Z318⟩,⟨(R Z1222 u8 8),(R (R Z4964 u62 62) u126 126),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2022 u47 47),(R Z6136 u94 94),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R Z2783 u102 102),(R (R Z7321 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4200 u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1399,(R (R Z5301 u62 62) u126 126),Z1399,Z1399⟩,⟨(R u107 Z2229 107),Z6376,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2946,(R (R Z7392 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u90 Z926 90),(R Z4560 u102 102),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1572,(R Z5535 u87 87),Z1572,Z1572⟩,⟨(R u45 Z2334 45),(R Z6594 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3318,Z7584,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3639,Z7819,(R Z162 u8 8)⟩,⟨Z1100,(R (R (R Z4847 u8 8) u62 62) u126 126),Z1100,Z1100⟩,⟨Z1843,(R Z5818 u102 102),Z1843,Z1843⟩,⟨Z2647,(R (R (R Z7059 u16 16) u80 80) u94 94),Z2647,Z2647⟩⟩,⟨⟨(R u70 Z380 70),Z3847,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R Z1249 u87 87),(R (R Z5019 u62 62) u126 126),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2057,Z6220,Z2057,Z2057⟩,⟨(R (R Z2835 u87 87) u127 127),(R (R Z7337 u16 16) u80 80),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4284 u102 102),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1433,Z5360,Z1433,Z1433⟩,⟨(R u43 Z2246 43),Z6440,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u63 (R u43 Z3018 43) 63),Z7419,(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R Z985 u87 87),(R Z4624 u102 102),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u63 Z1588 63),(R (R Z5563 u87 87) u102 102),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R Z2485 u80 80),Z6680,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3359,Z7623,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3493,Z7673,(R u65 Z27 65)⟩,⟨Z1006,(R (R Z4714 u62 62) u126 126),Z1006,Z1006⟩,⟨(R Z1647 u64 64),(R (R Z5700 u62 62) u126 126),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2517 113),(R (R Z6774 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z191,Z3710,Z191,Z191⟩,⟨Z1151,(R (R (R (R Z4881 u8 8) u62 62) u102 102) u126 126),Z1151,Z1151⟩,⟨Z1882,Z5964,Z1882,Z1882⟩,⟨Z2676,Z7233,Z2676,Z2676⟩⟩,⟨⟨Z474,Z3910,Z474,Z474⟩,⟨(R u90 Z1341 90),(R Z5208 u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2101 u102 102),(R (R Z6284 u16 16) u80 80),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2870,(R (R Z7359 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z4396 u87 87),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1456,(R (R Z5415 u62 62) u126 126),Z1456,Z1456⟩,⟨(R u45 Z2300 45),Z6496,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3100,Z7465,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3546,Z7749,(R u65 Z64 65)⟩,⟨Z1031,(R Z4774 u8 8),Z1031,Z1031⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5748 u62 62) u126 126),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2550 113),Z6811,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3762,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1167,(R (R Z4935 u62 62) u126 126),Z1167,Z1167⟩,⟨Z1964,Z6020,Z1964,Z1964⟩,⟨(R u113 Z2725 113),(R (R Z7309 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4056,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1371,Z5258,Z1371,Z1371⟩,⟨(R u43 Z2212 43),Z6336,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2887,(R (R Z7377 u16 16) u80 80),Z2887,Z2887⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4496,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1506,(R (R Z5504 u62 62) u126 126),Z1506,Z1506⟩,⟨(R u109 Z2320 109),(R Z6568 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u63 (R Z3237 u47 47) 63),Z7526,(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3599,(R (R Z7786 u64 64) u94 94),(R u65 Z116 65)⟩,⟨Z1068,(R (R (R Z4797 u8 8) u62 62) u126 126),Z1068,Z1068⟩,⟨(R Z1782 u102 102),(R Z5791 u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2603 113),Z6856,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z330,Z3813,Z330,Z330⟩,⟨(R Z1227 u8 8),(R (R (R Z4977 u62 62) u87 87) u126 126),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2041,Z6152,Z2041,Z2041⟩,⟨Z2787,(R (R Z7325 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z579,Z4220,Z579,Z579⟩,⟨Z1410,(R (R Z5325 u62 62) u126 126),Z1410,Z1410⟩,⟨(R u107 Z2234 107),Z6388,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z2971 u26 26) u62 62),(R (R (R Z7397 u16 16) u64 64) u80 80),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z941,Z4576,Z941,Z941⟩,⟨(R u63 Z1576 63),(R (R Z5543 u87 87) u102 102),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6612,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3323,(R Z7599 u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3653,(R Z7829 u64 64),(R Z167 u8 8)⟩,⟨Z1108,(R (R (R Z4857 u8 8) u62 62) u126 126),Z1108,Z1108⟩,⟨Z1853,(R Z5828 u102 102),Z1853,Z1853⟩,⟨Z2652,(R (R Z7064 u16 16) u80 80),Z2652,Z2652⟩⟩,⟨⟨Z386,Z3859,Z386,Z386⟩,⟨Z1253,(R (R Z5027 u62 62) u126 126),Z1253,Z1253⟩,⟨Z2066,(R (R Z6244 u16 16) u80 80),Z2066,Z2066⟩,⟨Z2840,(R (R Z7341 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4306 u62 62) u126 126),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u90 Z1440 90),Z5367,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2250 43),Z6452,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3035 107),Z7426,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z990,(R Z4640 u102 102),Z990,Z990⟩,⟨(R u63 Z1592 63),(R Z5569 u87 87),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u49 Z2492 49),Z6694,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3417,(R Z7629 u64 64),Z3417,Z3417⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28332 ok28332)
