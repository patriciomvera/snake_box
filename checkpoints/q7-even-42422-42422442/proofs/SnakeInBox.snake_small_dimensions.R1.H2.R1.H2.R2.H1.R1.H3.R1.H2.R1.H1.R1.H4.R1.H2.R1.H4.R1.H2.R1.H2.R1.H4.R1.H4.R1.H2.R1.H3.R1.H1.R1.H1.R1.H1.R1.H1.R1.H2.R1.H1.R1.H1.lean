import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s37639 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 134151156957240) (lf 57349)) (node (lf 57728185999369) (lf 139654620758136) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443769540) (lf 139654083887216) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835899561) (lf 720652915320127496) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 900803497552822404) (lf 3391821) (lf 1044938478649671716) (lf 900803497552822404)) (node (lf 62125695672361) (lf 7600923333064909127704) (lf 62125695672361) (lf 62125695672361)) (node (lf 8191291231262545068174) (lf 8855446071655795523656) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735783) (lf 855771899526365196) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516071190661) (lf 3449251) (lf 8707664940288851722288) (lf 99516071190661)) (node (lf 93696104730989123407757334) (lf 8265006123018195828766) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 729161) (lf 14161133582) (lf 729161) (lf 729161)) (node (lf 139104933028021) (lf 127552744914956) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 8191075032088930599054) (lf 136350985551916) (lf 13960183888) (lf 8191075032088930599054)) (node (lf 105565935550622) (lf 105564659515436) (lf 105565935550622) (lf 105565935550622)) (node (lf 1925349) (lf 950357389721616432) (lf 1925349) (lf 1925349)) (node (lf 139105067245757) (lf 882808890990297108) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 4630585349) (lf 3326251) (lf 13154648132) (lf 4630585349)) (node (lf 1044931881915941000) (lf 6641584554839210524696) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1053955576194228362) (lf 9150503893848021368884) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 7449960491) (lf 792721504474628104) (lf 7449960491) (lf 7449960491))) (node (node (lf 10403045515) (lf 3408215) (lf 8560081975002093977638) (lf 10403045515)) (node (lf 131954281685160) (lf 9150593950447406153752) (lf 131954281685160) (lf 131954281685160)) (node (lf 114912858317001) (lf 116008006967310) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856716849) (lf 90169349013516) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12282175639) (lf 3539327) (lf 8707746005082144538672) (lf 12282175639)) (node (lf 66524816023607) (lf 9150666011339979096094) (lf 66524816023607) (lf 66524816023607)) (node (lf 1007691) (lf 116009483894820) (lf 1007691) (lf 1007691)) (node (lf 16712130803) (lf 792721505279934484) (lf 16712130803) (lf 16712130803))) (node (node (lf 29140078370853) (lf 112162266251316) (lf 127557308317776) (lf 29140078370853)) (node (lf 869299194305052832) (lf 9150593961442522431532) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15906709733) (lf 1044951123972915250) (lf 15906709733) (lf 15906709733)) (node (lf 115457101795695841518534718) (lf 90170691354660) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221798021) (lf 3506487) (lf 846768000416923684) (lf 13221798021)) (node (lf 26941055082509) (lf 9371720692151699734552) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871749) (lf 9298059833138968330294) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722466349) (lf 846767998537875464) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1171471) (lf 3539297) (lf 8707655929791062081578) (lf 1171471)) (node (lf 31339638579221) (lf 6641602572536254922782) (lf 31339638579221) (lf 31339638579221)) (node (lf 1990867) (lf 1071972718918615048) (lf 1990867) (lf 1990867)) (node (lf 132507057660081) (lf 93467883945996) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88520954929301) (lf 92369580261406) (lf 1062947375842525234) (lf 88520954929301)) (node (lf 94300641436780481776877592) (lf 7084360464600666636328) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 15101305037) (lf 950350791846445092) (lf 15101305037) (lf 15101305037)) (node (lf 113643491687329514818043960) (lf 8707601874500905631764) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1026919682631049348) (lf 112163071557696) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 5302198343) (lf 123157516910646) (lf 5302198343) (lf 5302198343)) (node (lf 7986798631) (lf 1826872) (lf 7986798631) (lf 7986798631)) (node (lf 3350935) (lf 1098969579281874982) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3506497) (lf 7010555471708161441828) (lf 11208417415)) (node (lf 130304007577765) (lf 7600869289869380583448) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854107422429315212) (lf 9298077853035035983936) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590605) (lf 6272559594774731063308) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1234013787166769171) (lf 3309933) (lf 1044938479052324906) (lf 1234013787166769171)) (node (lf 103915996881045) (lf 7379508364282998194206) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827033) (lf 950373879980359692) (lf 1827033) (lf 1827033)) (node (lf 2007157) (lf 1098955282677432332) (lf 2007157) (lf 2007157))) (node (node (lf 19059081228) (lf 100066832859176) (lf 882809985133166648) (lf 19059081228)) (node (lf 1135012671898681516) (lf 8855337967672552390696) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 193520556818512) (lf 1098994318561935396) (lf 193520556818512) (lf 193520556818512)) (node (lf 8523833459) (lf 8707655917696434176020) (lf 8523833459) (lf 8523833459))) (node (node (lf 57727112241189) (lf 136353133035596) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877828) (lf 136352864600136) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129453998121) (lf 1071972722945146948) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375385) (lf 1044931881311469616) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1161938600137375748) (lf 3326245) (lf 114361827065936) (lf 1161938600137375748)) (node (lf 97318121824393) (lf 86871619387416) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262142083443769480) (lf 7084369478396991160372) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789159081) (lf 6567671468958578475016) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 900812294652502148) (lf 3408207) (lf 8560145024297365651492) (lf 900812294652502148)) (node (lf 11216124835161333661736) (lf 7527172385566955733016) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1712209) (lf 8265069198701746569292) (lf 1712209) (lf 1712209)) (node (lf 140203773452495) (lf 1062937482385784844) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 810731505810817156) (lf 3375485) (lf 1044931877552980016) (lf 810731505810817156)) (node (lf 105015642742935) (lf 9371810767442782191646) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120967257) (lf 950356288330924052) (lf 8120967257) (lf 8120967257)) (node (lf 9298276040563618513076) (lf 738678309348737038) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8191210140077751713934) (lf 1572928) (lf 15973449838) (lf 8191210140077751713934)) (node (lf 1144019871287656606) (lf 7527082324569524437036) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1990891) (lf 116011094638640) (lf 1990891) (lf 1990891)) (node (lf 139104664395965) (lf 8707718968091217477652) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2483200005) (lf 3309873) (lf 13959954512) (lf 2483200005)) (node (lf 11544125578) (lf 7527028270378879615000) (lf 11544125578) (lf 11544125578)) (node (lf 42336231399437) (lf 9298167918430513791028) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846266603) (lf 1044923083607834632) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155085) (lf 3359067) (lf 11140530214) (lf 1155085)) (node (lf 3691405331) (lf 9372026936926361485336) (lf 3691405331) (lf 3691405331)) (node (lf 132505178595529) (lf 116009215262728) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129454063665) (lf 8560036924712169029644) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12282224791) (lf 1245208) (lf 8781587024572645507120) (lf 12282224791)) (node (lf 35737953542185) (lf 9372080983420424912926) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810635) (lf 116010289201200) (lf 1810635) (lf 1810635)) (node (lf 17114783987) (lf 855771900063236116) (lf 17114783987) (lf 17114783987))) (node (node (lf 10773348927599102173188) (lf 136351522422836) (lf 129757942218856) (lf 10773348927599102173188)) (node (lf 106115489988768) (lf 105565196386356) (lf 106115489988768) (lf 106115489988768)) (node (lf 16443613413) (lf 14161428530) (lf 16443613413) (lf 16443613413)) (node (lf 1148555360443678942) (lf 1044925284241702948) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1543626759) (lf 3227961) (lf 6494019616045590200356) (lf 1543626759)) (node (lf 97318390292645) (lf 109961363914776) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323589) (lf 8265069186607118663734) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016824868412175078228012) (lf 7231916385199915925512) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1216014782356905994) (lf 3260771) (lf 7010564482205951082538) (lf 1216014782356905994)) (node (lf 64324987412501) (lf 9371720695450234617886) (lf 64324987412501) (lf 64324987412501)) (node (lf 186924762071108) (lf 1004384090159480844) (lf 186924762071108) (lf 186924762071108)) (node (lf 1085498367919390896) (lf 7010555458514021908492) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 119307817394325) (lf 100066161770526) (lf 1062952878098710578) (lf 119307817394325)) (node (lf 4228276267) (lf 9150395800859894513704) (lf 4228276267) (lf 4228276267)) (node (lf 794719) (lf 116009483042852) (lf 794719) (lf 794719)) (node (lf 136905641238745) (lf 6494019607249497178132) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1324114368224616454) (lf 138551351017536) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 13490512007) (lf 139650191573046) (lf 13490512007) (lf 13490512007)) (node (lf 15638257863) (lf 129756533588076) (lf 15638257863) (lf 15638257863)) (node (lf 3227913) (lf 93469226237994) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740061028098481635332) (lf 3195205) (lf 96768029491236) (lf 9740061028098481635332)) (node (lf 103915460010125) (lf 9297969744653746339864) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028197556295) (lf 9150666030031676768320) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298240007368016167116) (lf 846758103201513484) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12013723795) (lf 3342703) (lf 8707718980185845383210) (lf 12013723795)) (node (lf 846776247694688404) (lf 9150395795362336374814) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728711) (lf 9396019212) (lf 1728711) (lf 1728711)) (node (lf 7852679221) (lf 936852085981970444) (lf 7852679221) (lf 7852679221))) (node (node (lf 19059081228) (lf 113260972589096) (lf 13153894456) (lf 19059081228)) (node (lf 8523358271) (lf 9371864816135868874792) (lf 8523358271) (lf 8523358271)) (node (lf 8302034753247350751392) (lf 950357389050527782) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 16980599027) (lf 846774596413046804) (lf 16980599027) (lf 16980599027))) (node (node (lf 31338833174537) (lf 131955220676686) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527527676485861384) (lf 131955086458956) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751456828358694338600) (lf 14161674320) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391773) (lf 11812470832) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138823) (lf 3260711) (lf 1540256) (lf 1138823)) (node (lf 128104984289445) (lf 7526983234382605828120) (lf 128104984289445) (lf 128104984289445)) (node (lf 5167996939) (lf 9150404814656219037748) (lf 5167996939) (lf 5167996939)) (node (lf 8855486620552901755048) (lf 8707493781512778776584) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5033271307) (lf 3342673) (lf 8707800041680603316260) (lf 5033271307)) (node (lf 11216124835161333661736) (lf 9371846792941266337816) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 53331750412361) (lf 8855446074954330406990) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144046262788341966) (lf 6493992581253686394892) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 2080579607) (lf 3473789) (lf 882808892869345328) (lf 2080579607)) (node (lf 1107986125593821334) (lf 9371846796239801221150) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120901657) (lf 103364025901076) (lf 8120901657) (lf 8120901657)) (node (lf 1135043461982748852) (lf 10738581518) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 123708011454617) (lf 1835104) (lf 129755123646526) (lf 123708011454617)) (node (lf 1441187619047669808) (lf 8264961094718503436332) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852597349) (lf 950373882396278832) (lf 7852597349) (lf 7852597349)) (node (lf 1139548161054572732) (lf 9003074038853966594068) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 10000343173) (lf 3227955) (lf 15570567272) (lf 10000343173)) (node (lf 15704875146) (lf 9297915701458217795608) (lf 15704875146) (lf 15704875146)) (node (lf 59928820162573) (lf 9372062981116543303732) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 6125057697579801018376) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552835723) (lf 3539291) (lf 107763280150566) (lf 112711552835723)) (node (lf 133602945179827) (lf 92369580261406) (lf 133602945179827) (lf 133602945179827)) (node (lf 132506252353741) (lf 1004399483054063624) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107241) (lf 765688906225369100) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 31337759301641) (lf 109961363914776) (lf 127555160834096) (lf 31337759301641)) (node (lf 66524279119913) (lf 105564391079976) (lf 66524279119913) (lf 66524279119913)) (node (lf 2056415) (lf 116011631378500) (lf 2056415) (lf 2056415)) (node (lf 16577781943) (lf 1062937482922655764) (lf 16577781943) (lf 16577781943))) (node (node (lf 125905692598437) (lf 109963377180726) (lf 134156257230956) (lf 125905692598437)) (node (lf 125907840344261) (lf 131953475846196) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547813) (lf 116011630624824) (lf 16443547813) (lf 16443547813)) (node (lf 9408965512754617893054) (lf 765703206855852070) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4765048839) (lf 3473723) (lf 7010528450110397169700) (lf 4765048839)) (node (lf 103915460059301) (lf 131951596797976) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306960629957) (lf 9298276005921082507318) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639757) (lf 9127264264) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 927828394254614662) (lf 3211625) (lf 103365501976618) (lf 927828394254614662)) (node (lf 64324987297813) (lf 112160789856286) (lf 64324987297813) (lf 64324987297813)) (node (lf 974937) (lf 1004392886252634124) (lf 974937) (lf 974937)) (node (lf 7852679219) (lf 96766418878476) (lf 7852679219) (lf 7852679219))) (node (node (lf 7969714099905612644488) (lf 113260301500446) (lf 127555295051826) (lf 7969714099905612644488)) (node (lf 106115557138605) (lf 9150404808059149271080) (lf 106115557138605) (lf 106115557138605)) (node (lf 1843423) (lf 1004407181514620964) (lf 1843423) (lf 1843423)) (node (lf 1121531563521933528) (lf 7010528441314304147476) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 126456052383911) (lf 123158724870216) (lf 126456052383911) (lf 126456052383911)) (node (lf 1646665) (lf 131954281152576) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 1540191) (lf 16040911015) (lf 16040911015)) (node (lf 3195149) (lf 1062942981286101034) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740205152083657170948) (lf 3342661) (lf 9002812838871671652388) (lf 9740205152083657170948)) (node (lf 6936768500368374268044) (lf 7527091320773662916632) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364644900102929465358) (lf 7600977402648716738632) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298226494919463764140) (lf 81373255860236) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 172051) (lf 3506545) (lf 107763548586026) (lf 172051)) (node (lf 1098981675319459988) (lf 7527091324072197799966) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 2023647) (lf 950350790370050062) (lf 2023647) (lf 2023647)) (node (lf 8121131061) (lf 7231979437793722482700) (lf 8121131061) (lf 8121131061))) (node (node (lf 1288081174635470862) (lf 138549740404776) (lf 15838576696) (lf 1288081174635470862)) (node (lf 4228309023) (lf 9298167911833444024360) (lf 4228309023) (lf 4228309023)) (node (lf 843877) (lf 1062965521677123622) (lf 843877) (lf 843877)) (node (lf 1144052860663513322) (lf 97866467393556) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 26940786647049) (lf 131956428636256) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595147913) (lf 136353267253326) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404841) (lf 15570985064) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522845) (lf 1062947379332612146) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1089541) (lf 3195179) (lf 936856485370658884) (lf 1089541)) (node (lf 1044931881915957412) (lf 9150296712871999160344) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15772262603) (lf 9298023803242437673012) (lf 15772262603) (lf 15772262603)) (node (lf 1925227) (lf 81372987424776) (lf 1925227) (lf 1925227))) (node (node (lf 9597722763) (lf 3473749) (lf 129753378816036) (lf 9597722763)) (node (lf 132504104607913) (lf 9298077831044803428376) (lf 132504104607913) (lf 132504104607913)) (node (lf 62127843418185) (lf 9372081019704308629600) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946257) (lf 7010501415318493364236) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3691241495) (lf 3383707) (lf 12617908272) (lf 3691241495)) (node (lf 31339772813337) (lf 9371864810638310735902) (lf 31339772813337) (lf 31339772813337)) (node (lf 16711885001) (lf 1071972719723921428) (lf 16711885001) (lf 16711885001)) (node (lf 8523800691) (lf 114358739402766) (lf 8523800691) (lf 8523800691))) (node (node (lf 123158188531870) (lf 2080894) (lf 129755526299716) (lf 123158188531870)) (node (lf 106115691421873) (lf 8855355984270085161004) (lf 106115691421873) (lf 106115691421873)) (node (lf 7315693637) (lf 14966718512) (lf 7315693637) (lf 7315693637)) (node (lf 2089087) (lf 747687708834709540) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074117765) (lf 3522869) (lf 15973220462) (lf 11074117765)) (node (lf 59926672416811) (lf 7527046284777389129752) (lf 59926672416811) (lf 59926672416811)) (node (lf 12249124497688531386380) (lf 8265006136212335362102) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9224444023324234301610) (lf 7010501413119470108680) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828891447050372) (lf 3440993) (lf 792726996664057898) (lf 918828891447050372)) (node (lf 133052988022930) (lf 7527028273677414498334) (lf 133052988022930) (lf 133052988022930)) (node (lf 1080978823360118984) (lf 116011094310920) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192074417) (lf 7674611223571009454092) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10330573011789929414664) (lf 131951596797976) (lf 130853695766576) (lf 10330573011789929414664)) (node (lf 66524816023577) (lf 136350717116456) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056395) (lf 129756533358700) (lf 2056395) (lf 2056395)) (node (lf 66528306077753) (lf 6493992585651732906004) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 810742502202318980) (lf 136351656640566) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1026932878649892996) (lf 105565330604086) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7449944167) (lf 129757338239032) (lf 7449944167) (lf 7449944167)) (node (lf 3227907) (lf 103365234393126) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 93469494558756) (lf 13355786375)) (node (lf 130304812884139) (lf 6715425574329711493144) (lf 130304812884139) (lf 130304812884139)) (node (lf 8707854109071898132676) (lf 9150485886046581620800) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057823917) (lf 114358336749576) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 927828394254614662) (lf 3342697) (lf 11408965674) (lf 927828394254614662)) (node (lf 134702859460787) (lf 138549069316126) (lf 134702859460787) (lf 134702859460787)) (node (lf 581655) (lf 116011094343692) (lf 581655) (lf 581655)) (node (lf 16846348531) (lf 97865930522636) (lf 16846348531) (lf 16846348531))) (node (node (lf 972865490711117960) (lf 138549069316126) (lf 104466221613112) (lf 972865490711117960)) (node (lf 105565801316524) (lf 8265006128515753967656) (lf 105565801316524) (lf 105565801316524)) (node (lf 1843297) (lf 1044951123033391140) (lf 1843297) (lf 1843297)) (node (lf 8523849851) (lf 6567833605142233874452) (lf 8523849851) (lf 8523849851))) (node (node (lf 1384489) (lf 139651399532616) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 112163608428616) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 14966833214) (lf 1908841) (lf 1908841)) (node (lf 3162383) (lf 96767761121328) (lf 3162383) (lf 3162383)))) (node (node (node (lf 92919001325701) (lf 3408201) (lf 1044925280483213348) (lf 92919001325701)) (node (lf 8707709974640019669132) (lf 9297978751853001097240) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131405666967695) (lf 9371864833728054919240) (lf 131405666967695) (lf 131405666967695)) (node (lf 13503584177088541573222) (lf 792721504743063564) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 3556974613) (lf 3252619) (lf 129753781469226) (lf 3556974613)) (node (lf 34638441930791) (lf 9297978755151535980574) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023575) (lf 1044951121556996110) (lf 2023575) (lf 2023575)) (node (lf 139104933028083) (lf 9002893890470824935436) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 105014166282391) (lf 100067101294636) (lf 12752224318) (lf 105014166282391)) (node (lf 106115691372703) (lf 9372026945722454507560) (lf 106115691372703) (lf 106115691372703)) (node (lf 942183) (lf 122606955462698) (lf 942183) (lf 942183)) (node (lf 208915598884980) (lf 936830091722686484) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 57727112224777) (lf 136355548954736) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595131529) (lf 138553498501216) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803301) (lf 1099009165123027054) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473695) (lf 107762877497400) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 90117) (lf 3227941) (lf 1310776) (lf 90117)) (node (lf 97318121824421) (lf 139654889193596) (lf 97318121824421) (lf 97318121824421)) (node (lf 7969930299079227113608) (lf 138555109113976) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108474212521) (lf 6051162634893771505672) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 900812293645844612) (lf 3457357) (lf 1062952877159186468) (lf 900812293645844612)) (node (lf 62126769446957) (lf 8265006119719660945432) (lf 62126769446957) (lf 62126769446957)) (node (lf 8781650092566125297806) (lf 9371954905720602493000) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192058063) (lf 882793497290637324) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 810731505810817156) (lf 3539321) (lf 9002812845468741419056) (lf 810731505810817156)) (node (lf 105015642841255) (lf 8855301933377975222302) (lf 105015642841255) (lf 105015642841255)) (node (lf 991321) (lf 116009215361044) (lf 991321) (lf 991321)) (node (lf 136905641205941) (lf 9003074034455920082956) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 8191210140627843104918) (lf 139649520484396) (lf 15570796648) (lf 8191210140627843104918)) (node (lf 139650863194294) (lf 131952938975276) (lf 139650863194294) (lf 139650863194294)) (node (lf 1990885) (lf 1004400585250062384) (lf 1990885) (lf 1990885)) (node (lf 139105067180221) (lf 1062952876085444628) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1409392645) (lf 3178801) (lf 1044949473497514064) (lf 1409392645)) (node (lf 1400875) (lf 6715371531134182948888) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 9298077846437966217268) (lf 1679437) (lf 1679437)) (node (lf 8255266859) (lf 801728703729385480) (lf 8255266859) (lf 8255266859))) (node (node (lf 11476787339) (lf 3424599) (lf 96768163708966) (lf 11476787339)) (node (lf 1080969475564863656) (lf 9298167903037351002136) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 123709085573325) (lf 116009617580070) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129722695761) (lf 747674507715854348) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671546515) (lf 86871619387416) (lf 107763951239216) (lf 10671546515)) (node (lf 31339772715033) (lf 9298239963929923944478) (lf 31339772715033) (lf 31339772715033)) (node (lf 190223699656778) (lf 122606553661476) (lf 190223699656778) (lf 190223699656778)) (node (lf 17114800375) (lf 801728704534691860) (lf 17114800375) (lf 17114800375))) (node (node (lf 10773132750418941878276) (lf 113261777895476) (lf 8781713142954398154832) (lf 10773132750418941878276)) (node (lf 106115624304816) (lf 9371954890327439704108) (lf 106115624304816) (lf 106115624304816)) (node (lf 16443580645) (lf 1062965522482430002) (lf 16443580645) (lf 16443580645)) (node (lf 140204578889919) (lf 103365100175396) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 1105927) (lf 3522871) (lf 7010510435711887654948) (lf 1105927)) (node (lf 59926672416805) (lf 98966247473176) (lf 59926672416805) (lf 59926672416805)) (node (lf 112713566560397) (lf 9371846809433940754486) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792233005) (lf 765686707202113544) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 43432789794823) (lf 3162467) (lf 9002803834970951778346) (lf 43432789794823)) (node (lf 64325255864371) (lf 8264916051025648255006) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728659) (lf 1098994316682887176) (lf 1728659) (lf 1728659)) (node (lf 132506789224625) (lf 6567833600744187363340) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 84122774184073) (lf 94568603549726) (lf 1098976173398360114) (lf 84122774184073)) (node (lf 94300641405253634983526424) (lf 7379508369780556333096) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16980386013) (lf 950356289404665892) (lf 16980386013) (lf 16980386013)) (node (lf 13872496543862660726840) (lf 9002749779680795328532) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1368103) (lf 113262583201856) (lf 1368103) (lf 1368103)) (node (lf 12027736546106405347334) (lf 131953610063926) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 6912794663) (lf 116011631607876) (lf 6912794663) (lf 6912794663)) (node (lf 3514795) (lf 11141382182) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 8560081973902582349860) (lf 13356032135)) (node (lf 103915728511117) (lf 8264952076524132401176) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898083468) (lf 8855446067257749012544) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590573) (lf 6493920523659648335884) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10134659219) (lf 3342701) (lf 1062952877561839658) (lf 10134659219)) (node (lf 134702859460773) (lf 7527082316872943042590) (lf 134702859460773) (lf 134702859460773)) (node (lf 1777863) (lf 1062965519932293132) (lf 1777863) (lf 1777863)) (node (lf 68727597867123) (lf 9395699724) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 19059081228) (lf 105564391079976) (lf 936853181466918968) (lf 19059081228)) (node (lf 1564735) (lf 9150485872852442087464) (lf 1564735) (lf 1564735)) (node (lf 123709890896033) (lf 14161313828) (lf 123709890896033) (lf 123709890896033)) (node (lf 8523833451) (lf 9002803822876323872788) (lf 8523833451) (lf 8523833451))) (node (node (lf 31339370061863) (lf 138552156323916) (lf 31339370061863) (lf 31339370061863)) (node (lf 99135164195684672269221896) (lf 138551887888456) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66527500509225) (lf 1098994320709419076) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408153) (lf 1062946279820984368) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 127555966599272) (lf 1106053)) (node (lf 128104984289447) (lf 6641539518842936737816) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443753096) (lf 7527091336166825705524) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835670185) (lf 630578718380752904) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1138699) (lf 3440975) (lf 8707718976887310499876) (lf 1138699)) (node (lf 1369155862660481064) (lf 8265042148516679974936) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 44535523156041) (lf 8855365009061525962828) (lf 44535523156041) (lf 44535523156041)) (node (lf 1144046262788374758) (lf 1098966279404814348) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 98966046916740) (lf 3391869) (lf 1062946276330897456) (lf 98966046916740)) (node (lf 855784546461073558) (lf 8265042151815214858270) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510288921) (lf 950357387842568212) (lf 6510288921) (lf 6510288921)) (node (lf 1135043461982863540) (lf 747685508603494414) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 106113677910169) (lf 1638472) (lf 16376103028) (lf 106113677910169)) (node (lf 139650796011678) (lf 8264952087519248678956) (lf 139650796011678) (lf 139650796011678)) (node (lf 133056612319460) (lf 950363986791481392) (lf 133056612319460) (lf 133056612319460)) (node (lf 139104127525053) (lf 104463537258516) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4630683653) (lf 3326257) (lf 1062977066146562152) (lf 4630683653)) (node (lf 15704883371) (lf 7600815246673852039192) (lf 15704883371) (lf 15704883371)) (node (lf 59928551710733) (lf 9150666023434607001652) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726091) (lf 1062937482117349384) (lf 15906726091) (lf 15906726091))) (node (node (lf 5167489035) (lf 3391835) (lf 936852087726800934) (lf 5167489035)) (node (lf 7717969971) (lf 9298275989428408090648) (lf 7717969971) (lf 7717969971)) (node (lf 132506252353743) (lf 950349690455752712) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510992464) (lf 91268860657676) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12282159239) (lf 98966247473176) (lf 114361021104176) (lf 12282159239)) (node (lf 35737953542169) (lf 94569274638376) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056413) (lf 122607358967856) (lf 2056413) (lf 2056413)) (node (lf 16577880247) (lf 882793497827508244) (lf 16577880247) (lf 16577880247))) (node (node (lf 10773348927599370608644) (lf 138550545711156) (lf 130857453863016) (lf 10773348927599370608644)) (node (lf 1613893) (lf 109963242962996) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 14966734898) (lf 15906676933) (lf 15906676933)) (node (lf 1148555360443547838) (lf 1062939682751217700) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 2617368583) (lf 3277113) (lf 6567806592340562624548) (lf 2617368583)) (node (lf 103915728511147) (lf 112160387203096) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724033677) (lf 9150593966940080570422) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016824881924623227781164) (lf 96766150443016) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 113810124955787) (lf 3309923) (lf 8707664936990316838954) (lf 113810124955787)) (node (lf 31339638464533) (lf 98966650126366) (lf 31339638464533) (lf 31339638464533)) (node (lf 186922882859028) (lf 116009215295500) (lf 186922882859028) (lf 186922882859028)) (node (lf 1085498367650955440) (lf 7231916387398939181068) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 119307280490633) (lf 105563719991326) (lf 12617924658) (lf 119307280490633)) (node (lf 172631513350194) (lf 7084369471799921393704) (lf 172631513350194) (lf 172631513350194)) (node (lf 778319) (lf 122606552809508) (lf 778319) (lf 778319)) (node (lf 1121531563521933528) (lf 6567806583544469602324) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10847144912192706764806) (lf 139650862661696) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 15503843527) (lf 109964048269376) (lf 15503843527) (lf 15503843527)) (node (lf 15638257831) (lf 130856045215854) (lf 15638257831) (lf 15638257831)) (node (lf 3293449) (lf 103365502828586) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740205152082650513412) (lf 3227973) (lf 801730897383931940) (lf 9740205152082650513412)) (node (lf 130304812884133) (lf 9371756720948718764056) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028197556239) (lf 9298239982621621616704) (lf 61028197556239) (lf 61028197556239)) (node (lf 9298240007368016167084) (lf 7010429357724455305228) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12013756563) (lf 3408241) (lf 9002866885365735079978) (lf 12013756563)) (node (lf 1098981675319574692) (lf 9297969747952281223198) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2023635) (lf 950340894765252622) (lf 2023635) (lf 2023635)) (node (lf 8389599349) (lf 1062952875548573708) (lf 8389599349) (lf 8389599349))) (node (node (lf 1302559) (lf 123156577386536) (lf 13959299128) (lf 1302559)) (node (lf 35738356211743) (lf 8855364989270316662824) (lf 35738356211743) (lf 35738356211743)) (node (lf 1013431976714764448) (lf 116009617260582) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 16980599019) (lf 7010564470111323176980) (lf 16980599019) (lf 16980599019))) (node (node (lf 57728185999399) (lf 136353267253326) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595147973) (lf 136353133035596) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205487591464) (lf 1062977069569114216) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3440925) (lf 103366039699506) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 882809991307231294) (lf 1204359)) (node (lf 128104447385737) (lf 7600770210677578252312) (lf 128104447385737) (lf 128104447385737)) (node (lf 7181295691) (lf 9297978767246163886132) (lf 7181295691) (lf 7181295691)) (node (lf 9150634525732254580904) (lf 720654014831771656) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2885804043) (lf 3375445) (lf 114360215797796) (lf 2885804043)) (node (lf 106114751766697) (lf 8265060162915189489688) (lf 106114751766697) (lf 106114751766697)) (node (lf 62127843434569) (lf 9372026976508780085344) (lf 62127843434569) (lf 62127843434569)) (node (lf 1144045712696983758) (lf 6567779557548658819084) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 3691192343) (lf 3506557) (lf 1044938479454978096) (lf 3691192343)) (node (lf 1107989974220062870) (lf 8855355976573503766558) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101272265) (lf 950367283447365652) (lf 15101272265) (lf 15101272265)) (node (lf 2023543) (lf 90169483231246) (lf 2023543) (lf 2023543))) (node (node (lf 105563922088088) (lf 1966192) (lf 134153170223166) (lf 105563922088088)) (node (lf 175926223028280) (lf 9150404810258172526636) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047258181) (lf 1098994319367241776) (lf 7047258181) (lf 7047258181)) (node (lf 1139548160517701820) (lf 129752305074196) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 11074084997) (lf 3277107) (lf 1071986464424575084) (lf 11074084997)) (node (lf 1417261) (lf 94568200896536) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 9372080995515052818484) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 6493992579054663139336) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552835717) (lf 3318163) (lf 114360350015526) (lf 112711552835717)) (node (lf 100067639189650) (lf 6641584558137745408030) (lf 100067639189650) (lf 100067639189650)) (node (lf 132506252353737) (lf 950357387037261832) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107217) (lf 846770197829599244) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 31337759285257) (lf 112160387203096) (lf 8781713125362212110384) (lf 31337759285257)) (node (lf 66524279119897) (lf 109962437656616) (lf 66524279119897) (lf 66524279119897)) (node (lf 1728715) (lf 116012436684880) (lf 1728715) (lf 1728715)) (node (lf 9372063017957968363702) (lf 1098966279941685268) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 125906229469349) (lf 112162400469046) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907840311429) (lf 136351522422836) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369543845) (lf 116012436029496) (lf 15369543845) (lf 15369543845)) (node (lf 3162371) (lf 792724804620124198) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3506491) (lf 7674611236765148987428) (lf 9597689991)) (node (lf 95119232770189) (lf 136349643374616) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 9372062982216054931510) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639725) (lf 12617580552) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 113259295359110) (lf 3228009) (lf 855777391849963562) (lf 113259295359110)) (node (lf 11363716797751741530132) (lf 123155906297886) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 729111) (lf 950357387305697292) (lf 729111) (lf 729111)) (node (lf 8255332403) (lf 801717703244398604) (lf 8255332403) (lf 8255332403))) (node (node (lf 972865490711134356) (lf 123155906297886) (lf 9003074055346641010738) (lf 972865490711134356)) (node (lf 139101174472885) (lf 9297978760649094119464) (lf 139101174472885) (lf 139101174472885)) (node (lf 1827023) (lf 950367284521107492) (lf 1827023) (lf 1827023)) (node (lf 136905708339416) (lf 8707628896098669903892) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 126455112851590) (lf 131954818023496) (lf 126455112851590) (lf 126455112851590)) (node (lf 57729259987013) (lf 136352327729216) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 1827004) (lf 16577781927) (lf 16577781927)) (node (lf 3244301) (lf 1098971778305130538) (lf 3244301) (lf 3244301)))) (node (node (node (lf 92919001325703) (lf 3211591) (lf 97867541135396) (lf 92919001325703)) (node (lf 8707709976289488486564) (lf 7600878297068635340824) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644900102929432590) (lf 8265060189303468556360) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9298240007367613317292) (lf 738678309214519308) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1677893637) (lf 3178869) (lf 8707800044979138199594) (lf 1677893637)) (node (lf 1499191) (lf 8264961087021922041886) (lf 1499191) (lf 1499191)) (node (lf 1826967) (lf 950357387439915022) (lf 1826967) (lf 1826967)) (node (lf 8389566565) (lf 8707718963693170966540) (lf 8389566565) (lf 8389566565))) (node (node (lf 10551960982613777367054) (lf 139649252048936) (lf 16375513144) (lf 10551960982613777367054)) (node (lf 8523341879) (lf 9371954888128416448552) (lf 8523341879) (lf 8523341879)) (node (lf 876645) (lf 1071972720931880998) (lf 876645) (lf 876645)) (node (lf 2072701) (lf 103364025581588) (lf 2072701) (lf 2072701))) (node (node (lf 57727649128485) (lf 136354475212896) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035269) (lf 138552290541646) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915977) (lf 1071986467847127148) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359007) (lf 11946688562) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 872488965) (lf 3244331) (lf 1044942876427747396) (lf 872488965)) (node (lf 8560081976655523119240) (lf 9297870665461944008728) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13758980235) (lf 8855337974269622157364) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 738678308946083848) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403029131) (lf 3490133) (lf 134151425392676) (lf 10403029131)) (node (lf 105564995944616) (lf 9371864807339775852568) (lf 105564995944616) (lf 105564995944616)) (node (lf 62128917192781) (lf 9298276037806919712880) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946225) (lf 7674584201973245181964) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10268893331) (lf 3408255) (lf 8707718983484380266544) (lf 10268893331)) (node (lf 66524279136309) (lf 9150593953745941037086) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564270233) (lf 1098994317488193556) (lf 14564270233) (lf 14564270233)) (node (lf 7986896951) (lf 738678309751390228) (lf 7986896951) (lf 7986896951))) (node (node (lf 1008911880453079192) (lf 100067638165556) (lf 134153572876356) (lf 1008911880453079192)) (node (lf 106115691421857) (lf 9150503889449974857772) (lf 106115691421857) (lf 106115691421857)) (node (lf 7315693605) (lf 116011094655026) (lf 7315693605) (lf 7315693605)) (node (lf 14093884496544902529118) (lf 765702107344224292) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13221601413) (lf 3359031) (lf 16375873652) (lf 13221601413)) (node (lf 24741897609229) (lf 8264916047727113371672) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124497688531337228) (lf 9150449851752004452406) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1941613) (lf 8707601867903835865096) (lf 1941613) (lf 1941613))) (node (node (lf 112161729912970) (lf 3473761) (lf 846773498377797674) (lf 112161729912970)) (node (lf 133053122240658) (lf 8264898036627138740254) (lf 133053122240658) (lf 133053122240658)) (node (lf 1080987069898670284) (lf 950367282642059272) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507191877809) (lf 8560054939110678544396) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10330573028832560988180) (lf 136349643374616) (lf 134152230699056) (lf 10330573028832560988180)) (node (lf 66524279021593) (lf 138549740404776) (lf 66524279021593) (lf 66524279021593)) (node (lf 1663131) (lf 134154579869812) (lf 1663131) (lf 1663131)) (node (lf 13872496543863466164312) (lf 6567779561946705330196) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1026919682631073957) (lf 138550679928886) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 125357748953220) (lf 109963377180726) (lf 125357748953220) (lf 125357748953220)) (node (lf 7047274567) (lf 130856044576824) (lf 7047274567) (lf 7047274567)) (node (lf 3252619) (lf 936839992696242214) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10134610055) (lf 3408193) (lf 6567833613938326896676) (lf 10134610055)) (node (lf 130303739125901) (lf 7084360455804573614104) (lf 130303739125901) (lf 130303739125901)) (node (lf 8117504253868195217548) (lf 8265060184905422045248) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091597) (lf 134149546344456) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1204243) (lf 3178861) (lf 855787294702420010) (lf 1204243)) (node (lf 99517816152213) (lf 139648580960286) (lf 99517816152213) (lf 99517816152213)) (node (lf 974871) (lf 950363984375562252) (lf 974871) (lf 974871)) (node (lf 16577880243) (lf 103363488710668) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671579283) (lf 139648580960286) (lf 114361826410552) (lf 10671579283)) (node (lf 138551351550132) (lf 8855301938875533361192) (lf 138551351550132) (lf 138551351550132)) (node (lf 1585320401457315920) (lf 1062965521542905892) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 8389615731) (lf 792714902036152340) (lf 8389615731) (lf 8389615731))) (node (node (lf 26940786663461) (lf 113263388508236) (lf 26940786663461) (lf 26940786663461)) (node (lf 57730333745221) (lf 113263120072776) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642343) (lf 950373883738456132) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293455) (lf 103365905481776) (lf 3293455) (lf 3293455)))) (node (node (node (lf 110511187370117) (lf 3424585) (lf 1062939679261130788) (lf 110511187370117)) (node (lf 8707709976289488437388) (lf 9371765728147973521432) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405532717199) (lf 8265069196502723313736) (lf 131405532717199) (lf 131405532717199)) (node (lf 13503521126143666995278) (lf 801728703997820940) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 172037) (lf 3375481) (lf 134151828045866) (lf 172037)) (node (lf 31339772698647) (lf 9371765731446508404766) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002143725928598) (lf 1062965520066510862) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905641320629) (lf 107761535320076) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 105014166282383) (lf 112161729380396) (lf 1062957276816310340) (lf 105014166282383)) (node (lf 140200686117047) (lf 9372062974519473537064) (lf 140200686117047) (lf 140200686117047)) (node (lf 942187) (lf 1099000916034355242) (lf 942187) (lf 942187)) (node (lf 208915598884972) (lf 1062930883168108564) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 31339370061833) (lf 138554572243056) (lf 31339370061833) (lf 31339370061833)) (node (lf 128107668971721) (lf 139653010145376) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789388489) (lf 15973638254) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490079) (lf 114359947362360) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90119) (lf 3260709) (lf 104466222415934) (lf 90119)) (node (lf 92919941079177) (lf 6198817661073102192664) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560226109437932765320) (lf 139654620758136) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803273) (lf 6124949611188743929864) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7379454317793297612932) (lf 3490125) (lf 1098981674178215972) (lf 7379454317793297612932)) (node (lf 62126769446953) (lf 9150449835259330035736) (lf 62126769446953) (lf 62126769446953)) (node (lf 8781650092566125265038) (lf 9150666034429723279432) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735759) (lf 936836692819181580) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 83572884127876) (lf 3187075) (lf 97868346441776) (lf 83572884127876)) (node (lf 105015642841239) (lf 9150449838557864919070) (lf 105015642841239) (lf 105015642841239)) (node (lf 729113) (lf 950349691261059092) (lf 729113) (lf 729113)) (node (lf 139104664461493) (lf 129751768203276) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8191210140627843104910) (lf 1474612) (lf 1099008064067895404) (lf 8191210140627843104910)) (node (lf 1144019871287656606) (lf 138550008840236) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1925351) (lf 116010288349232) (lf 1925351) (lf 1925351)) (node (lf 139104664527069) (lf 1098981673104474132) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2483134469) (lf 3211569) (lf 1062963872007028816) (lf 2483134469)) (node (lf 1342130966025822218) (lf 7084306412609045069848) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 44535388921869) (lf 9298086853637220974644) (lf 44535388921869) (lf 44535388921869)) (node (lf 7181262891) (lf 87970057486344) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476885643) (lf 3490135) (lf 103365233541158) (lf 11476885643)) (node (lf 1466419) (lf 9371954879332323426328) (lf 1466419) (lf 1466419)) (node (lf 132505178595533) (lf 116011228192830) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129722695729) (lf 846767998806310924) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12282159251) (lf 92369177608216) (lf 8560226095687728234544) (lf 12282159251)) (node (lf 66524279136297) (lf 9372026940224896368670) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827037) (lf 122606687879206) (lf 1827037) (lf 1827037)) (node (lf 16712130791) (lf 87970862792724) (lf 16712130791) (lf 16712130791))) (node (node (lf 10773348927599370633253) (lf 123157382692916) (lf 129756331606096) (lf 10773348927599370633253)) (node (lf 106115624304800) (lf 9372026947921477763116) (lf 106115624304800) (lf 106115624304800)) (node (lf 15638241477) (lf 1062972119552196658) (lf 15638241477) (lf 15638241477)) (node (lf 140204578824383) (lf 855774099891798052) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1006706695) (lf 3178809) (lf 8560036937906308562980) (lf 1006706695)) (node (lf 59926672416781) (lf 100065759117336) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871693) (lf 8265060179407863906358) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016824881924623630630956) (lf 792708304966385672) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1215988393071165446) (lf 3195235) (lf 96768432144426) (lf 1215988393071165446)) (node (lf 29140480991253) (lf 8855211861385427648542) (lf 29140480991253) (lf 29140480991253)) (node (lf 7852466245) (lf 14161084424) (lf 7852466245) (lf 7852466245)) (node (lf 1085498367919587536) (lf 792710503989641228) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 88520954929289) (lf 1294366) (lf 11945836594) (lf 88520954929289)) (node (lf 94300641436780481776779288) (lf 8264952085320225423400) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 16980353229) (lf 1004399484933111844) (lf 16980353229) (lf 16980353229)) (node (lf 13872496542763149099064) (lf 90169885884436) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1324087979945549830) (lf 131954281152576) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 13893181639) (lf 136351656640566) (lf 13893181639) (lf 13893181639)) (node (lf 16040927463) (lf 116012436914256) (lf 16040927463) (lf 16040927463)) (node (lf 3178761) (lf 792727003643379754) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122313) (lf 3547567) (lf 8707655926492527198244) (lf 1122313)) (node (lf 130304812916909) (lf 8855247886883911794712) (lf 130304812916909) (lf 130304812916909)) (node (lf 1695823) (lf 9150593972437638709312) (lf 1695823) (lf 1695823)) (node (lf 130307497500845) (lf 6567707499954620760076) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10403094675) (lf 3162479) (lf 1098981674580869162) (lf 10403094675)) (node (lf 134702859460757) (lf 8264952079822667284510) (lf 134702859460757) (lf 134702859460757)) (node (lf 2023641) (lf 1098994316951322636) (lf 2023641) (lf 2023641)) (node (lf 8121131123) (lf 855787292689154060) (lf 8121131123) (lf 8121131123))) (node (node (lf 2326548) (lf 109962437656616) (lf 1062953972912341048) (lf 2326548)) (node (lf 4362592311) (lf 8265060171711282511912) (lf 4362592311) (lf 4362592311)) (node (lf 123709622460577) (lf 14966620196) (lf 123709622460577) (lf 123709622460577)) (node (lf 1040507) (lf 96766955749396) (lf 1040507) (lf 1040507))) (node (node (lf 26940786663433) (lf 139651667968076) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754527523827993837576) (lf 139651399532616) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 108807751488355205487820840) (lf 14161576004) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3424537) (lf 1071953479075741744) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 129754989854828) (lf 1138821)) (node (lf 128104447402121) (lf 6715326495137909162008) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663051) (lf 7600878312461798129716) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063176) (lf 846753704886501384) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1006739467) (lf 3457359) (lf 104464611000356) (lf 1006739467)) (node (lf 1369155863667154988) (lf 9150485864056349065240) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 53331750412365) (lf 8855446073854818779212) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080995317913796814) (lf 10738565132) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 98966248267908) (lf 3416479) (lf 1098975073886732336) (lf 98966248267908)) (node (lf 1107989974220161190) (lf 9150485867354883948574) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120901705) (lf 116008409301012) (lf 8120901705) (lf 8120901705)) (node (lf 1117027414004498612) (lf 765699907113009166) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 123705863954585) (lf 1671244) (lf 107764890763326) (lf 123705863954585)) (node (lf 1581121) (lf 9150395803058917769260) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1004407182319927344) (lf 1876069) (lf 1876069)) (node (lf 1139548161054703836) (lf 107762072190996) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 4630814725) (lf 3162419) (lf 1071984265401319528) (lf 4630814725)) (node (lf 128654404575370) (lf 8264898033328603856920) (lf 128654404575370) (lf 128654404575370)) (node (lf 59928820162629) (lf 9298239976024551850036) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 1098966279136378888) (lf 15906726059) (lf 15906726059))) (node (node (lf 5167751181) (lf 3440987) (lf 12617826342) (lf 5167751181)) (node (lf 11289920813158069854226) (lf 9372062965723380514840) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 123709085556937) (lf 1004392885984198664) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510795824) (lf 6494019602851450667020) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 6715326495144419672198) (lf 100065759117336) (lf 8707908134668730171440) (lf 6715326495144419672198)) (node (lf 66524816023605) (lf 98967321215016) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810587) (lf 14161281080) (lf 1810587) (lf 1810587)) (node (lf 17114783975) (lf 936836693356052500) (lf 17114783975) (lf 17114783975))) (node (node (lf 99517413531813) (lf 139650057355316) (lf 134155988795496) (lf 99517413531813)) (node (lf 5167980613) (lf 112162266251316) (lf 5167980613) (lf 5167980613)) (node (lf 15906676901) (lf 14161510456) (lf 15906676901) (lf 15906676901)) (node (lf 1148555359906676926) (lf 1098968479770247204) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4764852231) (lf 3359035) (lf 765702100364902436) (lf 4764852231)) (node (lf 97318390292621) (lf 113259898847256) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301325) (lf 9298167919530025418806) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104396091627) (lf 103363220275208) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 113810124955783) (lf 3342691) (lf 9002812842170206535722) (lf 113810124955783)) (node (lf 64325255864357) (lf 100066161770526) (lf 64325255864357) (lf 64325255864357)) (node (lf 186924762071060) (lf 122606285062156) (lf 186924762071060) (lf 186924762071060)) (node (lf 1085497268139327664) (lf 8707655913298387664908) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 119307817394313) (lf 109961766567966) (lf 8707718984583891894322) (lf 119307817394313)) (node (lf 172631513350186) (lf 7527091329569755938856) (lf 172631513350186) (lf 172631513350186)) (node (lf 1040479) (lf 116011094540324) (lf 1040479) (lf 1040479)) (node (lf 136905708437736) (lf 765693304271880212) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 127005875314855) (lf 112163608428616) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893165191) (lf 113262583201856) (lf 13893165191) (lf 13893165191)) (node (lf 16577847527) (lf 134154580099188) (lf 16577847527) (lf 16577847527)) (node (lf 3326217) (lf 882798996190953514) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79791760605869319544422404) (lf 3260741) (lf 7010564478907416199204) (lf 79791760605869319544422404)) (node (lf 130303739076749) (lf 7084369463003828371480) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465414) (lf 9298276011418640646208) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8855504637150434525356) (lf 8707529812508821061644) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7748434236364146507923) (lf 3457393) (lf 104465013653546) (lf 7748434236364146507923)) (node (lf 1098981675319574676) (lf 7084369466302363254814) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1728663) (lf 122606285078542) (lf 1728663) (lf 1728663)) (node (lf 68727597867061) (lf 1098981672567603212) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1288081172555022350) (lf 131952670539816) (lf 15570108472) (lf 1288081172555022350)) (node (lf 69823350956087) (lf 8855446054063609479208) (lf 69823350956087) (lf 69823350956087)) (node (lf 1013431976714698912) (lf 116011094556710) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 17114816755) (lf 8707664924895688933396) (lf 17114816755) (lf 17114816755))) (node (node (lf 57727112241161) (lf 138552290541646) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035271) (lf 138552156323916) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205353373736) (lf 1071984268823871592) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473693) (lf 936846589766008882) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204363) (lf 3326247) (lf 1062953976402378814) (lf 1204363)) (node (lf 128104984289417) (lf 8264852997332330070040) (lf 128104984289417) (lf 128104984289417)) (node (lf 12175328513094859710474) (lf 8265006135112823734324) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 9150666052579047833768) (lf 720657313366704136) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5033287691) (lf 3391829) (lf 127554355527716) (lf 5033287691)) (node (lf 132503030833321) (lf 8855355973274968883224) (lf 132503030833321) (lf 132503030833321)) (node (lf 62128917192783) (lf 9298276029010826690656) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 738667308461096972) (lf 1974385) (lf 1974385))) (node (node (lf 2080563219) (lf 3539325) (lf 1062952877964492848) (lf 2080563219)) (node (lf 35737953558581) (lf 9150503881753393463326) (lf 35737953558581) (lf 35737953558581)) (node (lf 16711950553) (lf 1044951121959649300) (lf 16711950553) (lf 16711950553)) (node (lf 8523817079) (lf 96766553096206) (lf 8523817079) (lf 8523817079))) (node (node (lf 123156108132504) (lf 2031736) (lf 114362363281476) (lf 123156108132504)) (node (lf 175926223028272) (lf 9371765739143089799212) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047258149) (lf 1099000916437008432) (lf 7047258149) (lf 7047258149)) (node (lf 9335178535360133824700) (lf 130851816718356) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221568645) (lf 3309875) (lf 1099008062188847212) (lf 13221568645)) (node (lf 26941055131685) (lf 6641602569237720039448) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124497688531386436) (lf 7527136373262611120182) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16846250155) (lf 738665109437841416) (lf 16846250155) (lf 16846250155))) (node (node (lf 94567463469188) (lf 3375457) (lf 127554489745446) (lf 94567463469188)) (node (lf 133053122248883) (lf 6715371534432717832222) (lf 133053122248883) (lf 133053122248883)) (node (lf 8855446076609906966728) (lf 116007603994632) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192107185) (lf 7010528436916257636364) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 48932092846089) (lf 113259898847256) (lf 9003074054247129382960) (lf 48932092846089)) (node (lf 35737953443865) (lf 123156577386536) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056403) (lf 127557510103144) (lf 2056403) (lf 2056403)) (node (lf 2039929) (lf 10738630676) (lf 2039929) (lf 2039929))) (node (node (lf 99517413499013) (lf 113261912113206) (lf 99517413499013) (lf 99517413499013)) (node (lf 125358017413317) (lf 138550545711156) (lf 125358017413317) (lf 125358017413317)) (node (lf 9003074085041038983332) (lf 127557509644344) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3187075) (lf 801732003874881574) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 3522875) (lf 8707628904894762926116) (lf 10134560903)) (node (lf 130303739125925) (lf 138548666662936) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886822541) (lf 9372080996614564446262) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900154029) (lf 104462731952136) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 113260302033034) (lf 3260777) (lf 1062942977796014122) (lf 113260302033034)) (node (lf 103915996995749) (lf 131951999451166) (lf 103915996995749) (lf 103915996995749)) (node (lf 778263) (lf 116007872430092) (lf 778263) (lf 778263)) (node (lf 16577896691) (lf 7010564465713276665868) (lf 16577896691) (lf 16577896691))) (node (node (lf 972861642219094152) (lf 131951999451166) (lf 129754318340146) (lf 972861642219094152)) (node (lf 139101174472877) (lf 9371765736944066543656) (lf 139101174472877) (lf 139101174472877)) (node (lf 2089183) (lf 950373881590972452) (lf 2089183) (lf 2089183)) (node (lf 136905574121688) (lf 9002776801278559600660) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1035927981128999046) (lf 136352864600136) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 57729259986953) (lf 138551351017536) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 1062972120357503038) (lf 15503777959) (lf 15503777959)) (node (lf 3293453) (lf 11409817642) (lf 3293453) (lf 3293453)))) (node (node (node (lf 110511187370119) (lf 3293511) (lf 103365099323428) (lf 110511187370119)) (node (lf 8707655931444491223180) (lf 8264961083723387158552) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405666967751) (lf 8855355999663247949896) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 747685508469276684) (lf 1957999) (lf 1957999))) (node (node (lf 3556974613) (lf 3195253) (lf 114360618450986) (lf 3556974613)) (node (lf 34638441930803) (lf 8855256897381701435422) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023623) (lf 116008006647822) (lf 2023623) (lf 2023623)) (node (lf 8389566517) (lf 9002866868873060663308) (lf 8389566517) (lf 8389566517))) (node (node (lf 88521357615247) (lf 1409068) (lf 936853188714823742) (lf 88521357615247)) (node (lf 8523341855) (lf 9150666016837537234984) (lf 8523341855) (lf 8523341855)) (node (lf 942181) (lf 1098994318696153126) (lf 942181) (lf 942181)) (node (lf 68727732084845) (lf 855765297222058004) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 31338833158153) (lf 138553498501216) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455598217) (lf 131956428636256) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835915945) (lf 1099008065611399276) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408159) (lf 12617777208) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1409359877) (lf 3260715) (lf 1062957274937262148) (lf 1409359877)) (node (lf 1044928033423917192) (lf 9371657641756916432920) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15772278987) (lf 9150485879449511854132) (lf 15772278987) (lf 15772278987)) (node (lf 7315742795) (lf 747685508200841224) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476770955) (lf 3539285) (lf 6567806593440074252326) (lf 11476770955)) (node (lf 131953275011240) (lf 9150512885654113337368) (lf 131953275011240) (lf 131953275011240)) (node (lf 62128917192777) (lf 9372063014101892137072) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913489) (lf 8707601870102859120652) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671562903) (lf 3441023) (lf 9002866888664269963312) (lf 10671562903)) (node (lf 35737953558569) (lf 9298167906335885885470) (lf 35737953558569) (lf 35737953558569)) (node (lf 16711884953) (lf 14161182740) (lf 16711884953) (lf 16711884953)) (node (lf 8523800679) (lf 747685509006147604) (lf 8523800679) (lf 8523800679))) (node (node (lf 123158188531864) (lf 105565196386356) (lf 8707908152260916215888) (lf 123158188531864)) (node (lf 106115691323553) (lf 9371864818334892130348) (lf 106115691323553) (lf 106115691323553)) (node (lf 7852564549) (lf 950367285460631602) (lf 7852564549) (lf 7852564549)) (node (lf 14093884496544902398014) (lf 792723705108496420) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11074183301) (lf 3408183) (lf 6494001601647080685604) (lf 11074183301)) (node (lf 59926403964965) (lf 8855211858086892765208) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724082885) (lf 7527172402059630149686) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930637) (lf 90169080578056) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918828891447050372) (lf 3490145) (lf 7010555475006696325162) (lf 918828891447050372)) (node (lf 1482805) (lf 9297915704756752678942) (lf 1482805) (lf 1482805)) (node (lf 1080987069898670280) (lf 1044951121154342920) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507057856721) (lf 8707628891700623392780) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 84628054252196339615170568) (lf 138548666662936) (lf 103366038847538) (lf 84628054252196339615170568)) (node (lf 94298575369917379513745432) (lf 139649252048936) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 2056347) (lf 1728672) (lf 2056347) (lf 2056347)) (node (lf 13872496543863466164280) (lf 738671706507608084) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1026915284316102788) (lf 139650191573046) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 125358017388676) (lf 112162400469046) (lf 125358017388676) (lf 125358017388676)) (node (lf 7047274535) (lf 134154579509304) (lf 7047274535) (lf 7047274535)) (node (lf 3285391) (lf 1044926383753330726) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 792723698129174564) (lf 11208351879)) (node (lf 103915728511141) (lf 7379508360984463310872) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707800064226900869260) (lf 8855355995265201438784) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091565) (lf 720657313635139596) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1543675923) (lf 3195245) (lf 882808892466692138) (lf 1543675923)) (node (lf 134702322573477) (lf 6715425577628246376478) (lf 134702322573477) (lf 134702322573477)) (node (lf 12618104422856315682838) (lf 1004407179904008204) (lf 12618104422856315682838) (lf 12618104422856315682838)) (node (lf 16846315699) (lf 855760899175546892) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671579275) (lf 1376296) (lf 134153036005432) (lf 10671579275)) (node (lf 138551351550124) (lf 9150449844055423057960) (lf 138551351550124) (lf 138551351550124)) (node (lf 1585320401457315920) (lf 1062972118612672548) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 8389615723) (lf 846773496901402644) (lf 8389615723) (lf 8389615723))) (node (node (lf 31338833174565) (lf 123158993305676) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259970569) (lf 123158724870216) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 1044951125180874820) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326223) (lf 855780696961564720) (lf 3326223) (lf 3326223)))) (node (node (node (lf 110512261243017) (lf 3162443) (lf 1098968476816965668) (lf 110512261243017)) (node (lf 1450033) (lf 7379562404179991855128) (lf 1450033) (lf 1450033)) (node (lf 131405532684431) (lf 8855365006862502707272) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735787) (lf 87970325921804) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 434197) (lf 3408249) (lf 801737494453698608) (lf 434197)) (node (lf 65424767508519) (lf 7379562407478526738462) (lf 65424767508519) (lf 65424767508519)) (node (lf 1777753) (lf 1071972719321268238) (lf 1777753) (lf 1777753)) (node (lf 139104664576181) (lf 8707800028486463782924) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 105014032031887) (lf 123156845821996) (lf 13154877508) (lf 105014032031887)) (node (lf 140200686117023) (lf 98967589650476) (lf 140200686117023) (lf 140200686117023)) (node (lf 1594336947366314084) (lf 14161362986) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 1711436586065756268) (lf 1098959680723943444) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 57728186064937) (lf 139654083887216) (lf 57728186064937) (lf 57728186064937)) (node (lf 119311039013001) (lf 136355548954736) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789388457) (lf 16376291444) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522847) (lf 127554087092280) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155655) (lf 3309861) (lf 107764757299268) (lf 155655)) (node (lf 128104447402149) (lf 6346391613663047041048) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262138234951729288) (lf 139654889193596) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803241) (lf 6272523563778688778248) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 900812294652502150) (lf 3359055) (lf 12617809956) (lf 900812294652502150)) (node (lf 1369129474381414440) (lf 9371810764144247308312) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 8781650092016033906830) (lf 9298276015816687157320) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773485263) (lf 1044923083876270092) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 98966248267922) (lf 3219847) (lf 855780690384846896) (lf 98966248267922)) (node (lf 135802505322675) (lf 9298023791147809767454) (lf 135802505322675) (lf 135802505322675)) (node (lf 6510288969) (lf 950350790772703252) (lf 6510288969) (lf 6510288969)) (node (lf 1135043461982863588) (lf 134149814779916) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 8191210140627843072142) (lf 1490998) (lf 15839232108) (lf 8191210140627843072142)) (node (lf 139650863194270) (lf 139649520484396) (lf 139650863194270) (lf 139650863194270)) (node (lf 1990887) (lf 122607358115888) (lf 1990887) (lf 1990887)) (node (lf 139104664527037) (lf 12617678868) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630618117) (lf 3244337) (lf 1098992669026058320) (lf 4630618117)) (node (lf 129204227498123) (lf 7379454317788934766616) (lf 129204227498123) (lf 129204227498123)) (node (lf 59928551710789) (lf 9150593965840568942644) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 103364831543304) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 3539287) (lf 1044926379994841126) (lf 13624500363)) (node (lf 3691421747) (lf 9298239960631389061144) (lf 3691421747) (lf 3691421747)) (node (lf 123709085573321) (lf 950340894362599432) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722499121) (lf 7010510422517748121612) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10671546503) (lf 94568200896536) (lf 8707800048277673082928) (lf 10671546503)) (node (lf 66524279136281) (lf 9298275992726942973982) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810643) (lf 122606956314666) (lf 1810643) (lf 1810643)) (node (lf 16712130743) (lf 103364831641620) (lf 16712130743) (lf 16712130743))) (node (node (lf 10773348923201055662084) (lf 131953475846196) (lf 8781713156148537688168) (lf 10773348923201055662084)) (node (lf 106115624206496) (lf 100067638165556) (lf 106115624206496) (lf 106115624206496)) (node (lf 15638241445) (lf 1098994319501459506) (lf 15638241445) (lf 15638241445)) (node (lf 140204310388927) (lf 936838893184614436) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 2617319431) (lf 3211577) (lf 91270471270436) (lf 2617319431)) (node (lf 59926403915789) (lf 105563317338136) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301381) (lf 9371864823832450269238) (lf 121510062301381) (lf 121510062301381)) (node (lf 110016382146554406048989228) (lf 7010555456314998652936) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1216014781350232070) (lf 3228003) (lf 801734195918815274) (lf 1216014781350232070)) (node (lf 64324987412517) (lf 9150359766565317345310) (lf 64324987412517) (lf 64324987412517)) (node (lf 7852302357) (lf 950340894631034892) (lf 7852302357) (lf 7852302357)) (node (lf 1085498367919587504) (lf 846773496364531724) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 88520954912905) (lf 98966650126366) (lf 936852088532107314) (lf 88520954912905)) (node (lf 94300641436780481642561560) (lf 8855247895680004816936) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 138553499295948) (lf 950357388916310052) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905775554793) (lf 7010510426915794632724) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1324114369164148775) (lf 136352327729216) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 15503794375) (lf 138550679928886) (lf 15503794375) (lf 15503794375)) (node (lf 16577798375) (lf 127557510332520) (lf 16577798375) (lf 16577798375)) (node (lf 3211529) (lf 801734202898137130) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40134926082057) (lf 3178821) (lf 9002803831672416895012) (lf 40134926082057)) (node (lf 130304007577741) (lf 9150395792063801491480) (lf 130304007577741) (lf 130304007577741)) (node (lf 61028331806735) (lf 9371954901322555981888) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127393965) (lf 666609714423037964) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12013707411) (lf 3285391) (lf 12617859114) (lf 12013707411)) (node (lf 134702322458773) (lf 8855247890182446678046) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777815) (lf 14161117196) (lf 1777815) (lf 1777815)) (node (lf 8389566579) (lf 882808890453426188) (lf 8389566579) (lf 8389566579))) (node (node (lf 2326540) (lf 112161460944936) (lf 12751192120) (lf 2326540)) (node (lf 4362592287) (lf 9150503887250951602216) (lf 4362592287) (lf 4362592287)) (node (lf 1013431976714764496) (lf 950356289538883622) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 17114833147) (lf 801722101290909716) (lf 17114833147) (lf 17114833147))) (node (node (lf 57727649128487) (lf 123159127523406) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485877768) (lf 113263388508236) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807456308923179341512744) (lf 1062965524495695952) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375389) (lf 1098975076840013872) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 134153036365940) (lf 1204357)) (node (lf 97318121808009) (lf 7379409281792660979736) (lf 97318121808009) (lf 97318121808009)) (node (lf 5302231115) (lf 8264961099116549947444) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052579048063144) (lf 7010393326728413020168) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 2885787659) (lf 3490127) (lf 107763145932836) (lf 2885787659)) (node (lf 1369155863667154984) (lf 9298059816646293913624) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 62127843434573) (lf 9298276018015710412876) (lf 62127843434573) (lf 62127843434573)) (node (lf 1144046262788374734) (lf 6272631652368769122316) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1237015) (lf 3441021) (lf 11811618864) (lf 1237015)) (node (lf 1107989974220161174) (lf 9298059819944828796958) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 5973286937) (lf 116011094409236) (lf 5973286937) (lf 5973286937)) (node (lf 1135041812513980596) (lf 792721504877281294) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 123708011454623) (lf 1687630) (lf 9003074061943710777406) (lf 123708011454623)) (node (lf 35738356228145) (lf 9297969755648862617644) (lf 35738356228145) (lf 35738356228145)) (node (lf 7315726437) (lf 950367285326413872) (lf 7315726437) (lf 7315726437)) (node (lf 1139548161054703804) (lf 114359142055956) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 9463472261) (lf 3195187) (lf 1099005863165591656) (lf 9463472261)) (node (lf 128654404575370) (lf 9150341748868272947224) (lf 128654404575370) (lf 128654404575370)) (node (lf 44535388872717) (lf 9298276004821570879540) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846282987) (lf 10738532360) (lf 16846282987) (lf 16846282987))) (node (node (lf 9887797121270128132100) (lf 3490139) (lf 104464745218086) (lf 9887797121270128132100)) (node (lf 100617462112403) (lf 9372080980121890029592) (lf 100617462112403) (lf 100617462112403)) (node (lf 132505178579145) (lf 950350789967396872) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312604388730732592) (lf 6567806579146423091212) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1253401) (lf 105563317338136) (lf 8781695110963702595632) (lf 1253401)) (node (lf 31339638497305) (lf 100066832859176) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827019) (lf 14161510560) (lf 1827019) (lf 1827019)) (node (lf 17114783927) (lf 1044923084413141012) (lf 17114783927) (lf 17114783927))) (node (node (lf 95119098552453) (lf 105565330604086) (lf 130857722298476) (lf 95119098552453)) (node (lf 11953940561512800755716) (lf 123157382692916) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16443547845) (lf 116011227922488) (lf 16443547845) (lf 16443547845)) (node (lf 1148553160883421374) (lf 11007164452) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 2617434119) (lf 3391803) (lf 846770199440212004) (lf 2617434119)) (node (lf 130304007577771) (lf 123155503644696) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323533) (lf 9371954895824997842998) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057873069) (lf 1044909887320424456) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 86871016292486) (lf 3178857) (lf 97867943788586) (lf 86871016292486)) (node (lf 64325255864341) (lf 105563719991326) (lf 64325255864341) (lf 64325255864341)) (node (lf 186924761907220) (lf 950349690724188172) (lf 186924761907220) (lf 186924761907220)) (node (lf 1990771) (lf 9002803818478277361676) (lf 1990771) (lf 1990771))) (node (node (lf 720660063086346376) (lf 112160789856286) (lf 104465550524466) (lf 720660063086346376)) (node (lf 172631513251882) (lf 8264961092519480180776) (lf 172631513251882) (lf 172631513251882)) (node (lf 778271) (lf 950363985986175012) (lf 778271) (lf 778271)) (node (lf 136905708437720) (lf 846770198366470164) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 100066833784966) (lf 113263120072776) (lf 100066833784966) (lf 100066833784966)) (node (lf 1035941177416278150) (lf 123158187999296) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16040911047) (lf 1728700) (lf 16040911047) (lf 16040911047)) (node (lf 3178765) (lf 1044928582776586282) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740205152083657170950) (lf 3293509) (lf 8707664933691781955620) (lf 9740205152083657170950)) (node (lf 130304812884109) (lf 7379517368183718068248) (lf 130304812884109) (lf 130304812884109)) (node (lf 100948774286038799349235726) (lf 9372062987713613070400) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298240007368015970476) (lf 9002677717688710758412) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1220629) (lf 3482023) (lf 8707746001783609655338) (lf 1220629)) (node (lf 1098977826827436180) (lf 7379517371482252951582) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827015) (lf 950349690858405902) (lf 1827015) (lf 1827015)) (node (lf 8121131109) (lf 12617613324) (lf 8121131109) (lf 8121131109))) (node (node (lf 1288081174635470870) (lf 136350717116456) (lf 1099008059235991608) (lf 1288081174635470870)) (node (lf 69823350956063) (lf 9150593959243499175976) (lf 69823350956063) (lf 69823350956063)) (node (lf 1013431976446263456) (lf 950367284655325222) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 17114816747) (lf 9002812830075578630164) (lf 17114816747) (lf 17114816747))) (node (node (lf 31339370061861) (lf 139651802185806) (lf 31339370061861) (lf 31339370061861)) (node (lf 114912455614601) (lf 139651667968076) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803303) (lf 1099005866588143720) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490077) (lf 1044932980823097394) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 80273610948740) (lf 3162411) (lf 12751994942) (lf 80273610948740)) (node (lf 792726454291169416) (lf 8855148807692109463576) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13893214411) (lf 9150449850652492824628) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052578913616040) (lf 6493920521460625080328) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5033517067) (lf 3424597) (lf 9003074047650059616292) (lf 5033517067)) (node (lf 132504104607917) (lf 9150503878454858579992) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750395977) (lf 9372063005305799114848) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946281) (lf 846766899294666764) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2080563207) (lf 3359103) (lf 1098981674983522352) (lf 2080563207)) (node (lf 31339772813353) (lf 9298077834343338311710) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101272217) (lf 1062965520469164052) (lf 15101272217) (lf 15101272217)) (node (lf 8121147447) (lf 12617629710) (lf 8121147447) (lf 8121147447))) (node (node (lf 1008911880453079192) (lf 2064508) (lf 127556503011396) (lf 1008911880453079192)) (node (lf 1441187619047669808) (lf 8265042159511796252716) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852630117) (lf 14161412144) (lf 7852630117) (lf 7852630117)) (node (lf 1139544861982818492) (lf 134150351650836) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 10000375941) (lf 3506485) (lf 15839002732) (lf 10000375941)) (node (lf 26941055131661) (lf 6715389545532692463640) (lf 26941055131661) (lf 26941055131661)) (node (lf 12248998395249496195084) (lf 7600923349557583544374) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15772246187) (lf 846766899026231304) (lf 15772246187) (lf 15772246187))) (node (node (lf 112159649513604) (lf 3408225) (lf 6567833617236861780010) (lf 112159649513604)) (node (lf 1089971177462849682) (lf 7379454321087469649950) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1008921229322191048) (lf 122604673761288) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507192074449) (lf 7231889365801174908940) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10330428896601853558792) (lf 123155503644696) (lf 129754184122416) (lf 10330428896601853558792)) (node (lf 66524816023593) (lf 131952670539816) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728667) (lf 127558315409512) (lf 1728667) (lf 1728667)) (node (lf 66528440393785) (lf 6272631656766815633428) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 125906229502117) (lf 123157516910646) (lf 125906229502117) (lf 125906229502117)) (node (lf 112163609419908) (lf 139650057355316) (lf 112163609419908) (lf 112163609419908)) (node (lf 1892455) (lf 129756532932664) (lf 1892455) (lf 1892455)) (node (lf 3195139) (lf 91270202982438) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 9002776810074652622884) (lf 11208302727)) (node (lf 103915460059277) (lf 139648178307096) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306960629901) (lf 7527172407557188288576) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091621) (lf 107761266884616) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 113260302033030) (lf 3309929) (lf 1098971775351849002) (lf 113260302033030)) (node (lf 103915996995733) (lf 136350046027806) (lf 103915996995733) (lf 103915996995733)) (node (lf 974919) (lf 122604942196748) (lf 974919) (lf 974919)) (node (lf 16443662515) (lf 8707664920497642422284) (lf 16443662515) (lf 16443662515))) (node (node (lf 972865490711134344) (lf 136350046027806) (lf 134152364916786) (lf 972865490711134344)) (node (lf 139100905971885) (lf 7527136365566029725736) (lf 139100905971885) (lf 139100905971885)) (node (lf 1826975) (lf 1004417077119418404) (lf 1826975) (lf 1826975)) (node (lf 2056315) (lf 93468420816916) (lf 2056315) (lf 2056315))) (node (node (lf 126456052375686) (lf 138551887888456) (lf 126456052375686) (lf 126456052375686)) (node (lf 57729796874309) (lf 139650862661696) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 14161526846) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326221) (lf 801737501433020464) (lf 3326221) (lf 3326221)))) (node (node (node (lf 110512261111943) (lf 3375433) (lf 855774093315080228) (lf 110512261111943)) (node (lf 8707709976289488486540) (lf 9150404799263056248856) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858267791) (lf 9150503904843137646664) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826572574799) (lf 765699906978791436) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 204821) (lf 3277173) (lf 9003074050948594499626) (lf 204821)) (node (lf 31339772796967) (lf 9150404802561591132190) (lf 31339772796967) (lf 31339772796967)) (node (lf 1630359) (lf 950367283044712462) (lf 1630359) (lf 1630359)) (node (lf 112434676557187077582389300) (lf 104463000387596) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 105014166282395) (lf 98967589650476) (lf 1062953978281427006) (lf 105014166282395)) (node (lf 69823216672799) (lf 9298239969427482083368) (lf 69823216672799) (lf 69823216672799)) (node (lf 876647) (lf 14161330214) (lf 876647) (lf 876647)) (node (lf 1711436586065756268) (lf 882786895388934164) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 57728185999397) (lf 139653010145376) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107668906181) (lf 136354475212896) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108608430249) (lf 15839420524) (lf 128108608430249) (lf 128108608430249)) (node (lf 3440927) (lf 104464342564920) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 2483101701) (lf 3309867) (lf 1098986071956291652) (lf 2483101701)) (node (lf 1044931881915957384) (lf 92369177608216) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 15772246155) (lf 9298059832039456702516) (lf 15772246155) (lf 15772246155)) (node (lf 7315742763) (lf 765699906710355976) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624254603) (lf 3359063) (lf 792724797640802342) (lf 13624254603)) (node (lf 131954281685164) (lf 8855446045267516456984) (lf 131954281685164) (lf 131954281685164)) (node (lf 12396716465226540220488) (lf 9372081032898448162936) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129856913457) (lf 9002749775282748817420) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10268893319) (lf 3506559) (lf 104465416306736) (lf 10268893319)) (node (lf 35737953558553) (lf 9371954882630858309662) (lf 35737953558553) (lf 35737953558553)) (node (lf 1117015867454455960) (lf 14966489108) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8523800631) (lf 765699907515662356) (lf 8523800631) (lf 8523800631))) (node (node (lf 1351717) (lf 109963242962996) (lf 8781695128555888640080) (lf 1351717)) (node (lf 106115557105825) (lf 8855446056262632734764) (lf 106115557105825) (lf 106115557105825)) (node (lf 6778560549) (lf 950373882530496562) (lf 6778560549) (lf 6778560549)) (node (lf 14093884496544365527102) (lf 801730904363253796) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221666949) (lf 3424567) (lf 747687701855387684) (lf 13221666949)) (node (lf 59926403964941) (lf 9150359763266782461976) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724082829) (lf 8265042165009354391606) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930605) (lf 747672308692598792) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112161729912964) (lf 3514795) (lf 7231916403891613597738) (lf 112161729912964)) (node (lf 31339638579237) (lf 9371702681051725103134) (lf 31339638579237) (lf 31339638579237)) (node (lf 1080987069898653896) (lf 1062965519663857672) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057856689) (lf 9002776796880513089548) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10330573028832560971784) (lf 139648178307096) (lf 855781789896474674) (lf 10330573028832560971784)) (node (lf 94300641436780481776877608) (lf 6715425583125804515368) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 9224371956932425629850) (lf 1826976) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13872496543863466033208) (lf 846766899831537684) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1026919682362613892) (lf 109964048269376) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1630279) (lf 113261912113206) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 1728568) (lf 7449927719) (lf 7449927719)) (node (lf 3293443) (lf 1062940782262845478) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3473729) (lf 846773497975144484) (lf 13355835527)) (node (lf 97318390243469) (lf 7527082313574408159256) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132620) (lf 9150503900445091135552) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057627309) (lf 6051198665889813790732) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3422724115) (lf 3244397) (lf 936852087995236394) (lf 3422724115)) (node (lf 134702322573461) (lf 7084360459103108497438) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777875) (lf 950367282910494732) (lf 1777875) (lf 1777875)) (node (lf 9224480056519836713138) (lf 1062926485121597452) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86871821664394) (lf 98967321215016) (lf 1540152) (lf 86871821664394)) (node (lf 138551150149804) (lf 8265042157312772997160) (lf 138551150149804) (lf 138551150149804)) (node (lf 193520556818520) (lf 1071972720797663268) (lf 193520556818520) (lf 193520556818520)) (node (lf 1024123) (lf 7010555462912068419604) (lf 1024123) (lf 1024123))) (node (node (lf 22542605918217) (lf 131955086458956) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 131954818023496) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642281) (lf 1062965523690389572) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391763) (lf 882802294725836848) (lf 3391763) (lf 3391763)))) (node (node (node (lf 756688309476966532) (lf 3375437) (lf 11006312484) (lf 756688309476966532)) (node (lf 35737416605737) (lf 7527136356769936703512) (lf 35737416605737) (lf 35737416605737)) (node (lf 8781650092566125297862) (lf 9150512912042392404040) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192090831) (lf 103364831576076) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 99516071190675) (lf 3424633) (lf 7010564485504485965872) (lf 99516071190675)) (node (lf 93696104730989123407855638) (lf 7600923336363444011038) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794713) (lf 1098994317085540366) (lf 794713) (lf 794713)) (node (lf 139104933028069) (lf 114358605185036) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 105014031999119) (lf 131952938975276) (lf 1062963873886077008) (lf 105014031999119)) (node (lf 140200551833759) (lf 100067101294636) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892581) (lf 14966669354) (lf 1892581) (lf 1892581)) (node (lf 139105067245805) (lf 9932570644) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 57727649128457) (lf 138555109113976) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035209) (lf 138554572243056) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835899593) (lf 16376389748) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178789) (lf 129753110380600) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p37639 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d262a6871f06da1e729a3c0fd26414d162a6871f06ee1e72989c36f26254d0e285855ea6831e7499fc917123221641c9533d8ebe4cee2a78119054e0dc41a5884f121a1fd40b753398e3e0db498e530f8aa24c3a99bc3c508114cd68f68778a667243448553318a9e0d9c0b7532f921e225c266532d913622fc4898778a6570fa4994c895264f243443c53258ef24c8e8f691baa613147498448979202225a990c4ff263f13348fa91baa63b15343ac92ed0f3a4c6e4859319921a246a98bc4cd02764c5644a890d0fc54c4e2a6875925da242c48687f512364c460b784db0f394c3e28a92f2a61b1334985c89712021fac0b2530983164c1e08e8152a60b17143d453038ef2157c8f6d1ed12154c0639185550bde162c3b7867d0f514bfe0908152a5fb1be437f858aa5f722fc3fd52f986c605ba97bd1ef02c94bd648687e8a5e7150c2b5436b86d646f41c992f18fe6246442c52ef82421cbc18752ed8eb21de2975d1bd25d30594973c7f325cb24643f352e3883e14fa970c15d03054b7e01681a6a5bb027490f480b80d6202c48287c4a5b717542e984faa5b318cc34552d78e5e1eaa943c5d5250d4b5602b81d2a5a700dc05e52d1813a02d2967c5a10c1d4b362d0866c845f027412b822ea597108c323425b8c5a027412d822ea5932cac5968351166148be143922f10014abe17c85bf255d4b1e2e59282a58b174434552c3814a14fa05fc5a90f2102ee05d800d017d4b0628c84faa4671744319923303ad4afe07b8a32a57b18b411552bb89f2055295cc62125654aae2e5820b24b520660258819039215c42bb81a525564aca40cc80b101a241448387ff103206942b992b28c2f138c2728616a56f171434552b581ce0b7c91152b381260892958c17b07014abe0ee81c6a55b028c11652ab902e1ffa954c0b50016033a437c8b310dd4a9e92c87fea54b111422b853ea5471e1c1b052a181ce4a7e01b8102a53b093494dc09d04514a6630f8648a52f0934117528f8d2e4a3a94ac5850b12075c00982baa52720049178288a523004400a81d70b0e0aea947c61b0c894a362d18610a51700fc08552898d621842943c06303a91d5601f91fc8e9b1d34272875491a723e446952858c4e19aa941c05d03ad1f4648387d0a50315143c8527f90361eec90e527d8b121a2a3d9c7b3001149ee02e822d0b0a075a93cc80b120a49de41182868f6f1edc00452758b5a19aa939c17f019d49c634f85e4a4df23e446f48f591ea241c468526da49a0a3a935c4550779114601e82e10381110622884410a7d20b6482882ca4d314e422f4797906223e440d478f8f1e14ac3cb526780c613ea932c5c50c21498e2e2860e91ef239c47b52618c8a0a2492fd22f11b9497601c82690371238e30f88e2a4b701740e9522f920e2092471c08f0866191c3dac8db0f6a48ba3e0c7c111c54966482880aa4af01042d981be901f236c32347bb8f76203a466c57d0f82233292ac05f08fa494e2e783cea4a318a4315853ea49f0a24926c80b120a208a925c5b10dae070400782b6a4932034923c907103148d61019245037a15fc2c09234a48b002c00681d30b0a08b2419c62d04591ef63de8832a48720b448288448f9f205c3e7524185aa19ca91fc0410b660ee291ec041247716cc1dd4817920a205a417c907105d48e60038043055a0bcc0ea523783d60bdc2058007055948d60e99233802208b2231c4630a5211723eac8b30fa948c647c886aa45f205c112522d808216cc0de522b91be200e47c8802a453166c01481aaa44f18dc053822ea44b039c911c6d7057148862d886d70572003c0e048c78f76231c2be521f8c6608b2339c2b3056a003c2c181c08cdf19bc2c08672a43b012c0e4521b92321fca06bc4dd0fee240445140d581aa004406b52198dae0b743865217a432485c24c848b13d1486690b89d3091e273a907c9a90dea27fa8cdd20f07ba466a90bc9db13be124c4e65215808e2dde2de81c896eb2ddc3758b74a427029c29f52118dae168c383520f9ca21ce472d520d8146482e31682308c2f15442b287a90a7211fa30ac6170afe1852904c5510a2a15aa903c5510946105c24044858aa612121fbc09d049a02d21f5c3f707d613ea66ec6330d19336e66d8cdd09f5481636d83070575480e3d3868ea40318d411646d989f614fc36c858b0ede1cca8e8d1d1031247fe0ae8016881716f40e544058816138c20251fd8b5e0ef28fdc6310c5e14fa8fcc51b02a947de28d8156a3eb22dc2f6c90d112917ae2f685710bd547ce0b191f1912e24043f551ef8fd247b648688b6a3d7103c21b488f8aaa13ec3d1853e8f871f0c44751e58a26154425391e50a52159a26ac4db09aa1e728f4c553078a105c2508480a3cf15442538485878a12128f2c3c50aa2129c24051e38aa212b42a08566a3c31b7415c46918c6608c2347c6910b0a1a3a8efc7f312321f828eec72f070d476e28e8156a3b31e740acc7fb117e247a0a7c15909ce053a8ebc0a5045d475630f8644a3a716e4310867aa3a3048c0ad8188a39f1a1c06951cd8b4618328e5c651239319842c551bd8a9e46f28e3c6530cc6162a8e2c2a705fd470e27a84e500fa101a8e0c2a705a546fe28883270e7d46f61b591b8a377152427f855ea37304640b751b78136027c29f51b581ce0ada8d9c037016d) (ReplayFast.packedGroup 6 0x159e2a885668903154c240456f8aa215ba241c553090511fe2a9847e890f154c24347b18aaa1ec23d4c5550f511eb62aa87aca95704848ed41878aae061a0c0c5570301060e2ab8182830b155c0c247ab8aaa1eaa3d7c5550f5d521e2899486a9531d9ca0753eb86f64faa9a9c72926a548d61249234a3c7144c8f154a78e9e1d34a098721275d52963b7876d0d024c049b8874c8313155c0c454a38c7a45c2a50c3c709f5527e28c949d8c0a1d2a9e9d3d30e7d526e017807ea9330dfc9ae413d80ca04f2a4bc5870c1d4c163969304a92b1d9c96b54938aa60f1427d5491859e0b4483a548f909e1fd2a46c3f109f5522e094830ea913131c6c9532f8dea4cbaa43c5510a8212b42b454858aa21464259856ea4df191c435d26f10d54dd63939374a9071bd4a184885917e2212a40c89b122551fe370874ca76315449d85327878247ac1f19327110151f62d38610a8f704840aa532f8ef203f499754798e461d3c3a986fb26014d0e2a49342a8ef4f7c3a053f98a224fe2a3ac0a102bd157e2a4855ea8e70c9438b873ea8e31d7c981546f91fa1ceaa36c54f022205baa35c0ef02a51fce1b3940309a61fcaa34c76b0ed2162a43dc90110f5519e07b816523e2132aa14d4290e995196033833528bd193632b864c90bb0ca48af47e58fca240442e8392a8c750e41c8546181ee4bda3f8c8650fe1517e07b937da6fa04da3f4c90d0fd25012326c64d0b1551762a193cea8b70b940a954598dfa1c149b353e58a9a1d949f248fb8e8623ec48bc9190a9a245c3ce54578aa24bcaa2ac797055920c647c8830a8a71c9ca28c7010e9d513e3b2854d06e61c7c3ce544d8eca512e1ba935ba6b6134c26891d8a8931c9c3a953bf8eca0dcc9df54478e021d32a22c32528871c5c3a152d78aae0dfc96b4877910e21daa20c0f50de24c5aa1fc551032615aaa1ec0f7262d1fce2a7839710b2217448c89010fe623fc0b784db0e8550ee0b29439a5ea216a9c1d3830f1d50de370930ca86b14743a754338ea6172427d543181fa4c32a17c7230e9d50b607e8164a84b0baca1282ec906b20d43dfc00911661efa9d1c54f274550ae2d0858aa5f3153c38984db25f20c3aa14c6b10f1d509e0778164a373153c1bb91b8a84b00f40de489b917e226aa11c05f01a5221e48c8886a84346dca0fc02f016950762a1813f8aa2063428b856a826f04fc2698136a83712bc23154198a0603f437884cc91db23bc476541789ce13e43a754158a8a196c3c654138e4a17bc3a554118a8a1e32a07c5550e461eaaa05c78f28161d3aa06c28517054f2628293c8a817195c3269396a81315143c9540789521212a02c0f702c9242e39f830d861a242aa01c39325e24cc2a00d33310b54ffe07a93ad26f604ea9fec76506ea47662a691d8a7f74f7c39f53418a9a4d029fcc0f727d14fde3769302a7eb1b843c753f3882e14fa9e0c5490eb24f029f8c0fd0de24c32186c90d11f90c2e18584f906194fbe3f788bf122522563ac87150a061bac44a53ed8ebe1bb43bc51d9a3b205ba9f5c72f279b15549e653e98dd613329f3c5110dd64dba9f2c71506d24d029f1d2f1072d4f8623c80d4a6bb14b4292935c912b133444a889b121a22fc47e891b12261cec3cd86970eed4f7e2f688fca7bb1c5498e53038a92142498153db85fe4f661a5883d907a213e486884ea7af0eb4264483b923220ea9eac8fd0e7d4f4e9a688fa913f246444f84dca7a31ca4396858aa79f154425985130acd218e4328862911b23bc44653cd8ece1eaa9e5c6e105d94f2607b813aa72b153c1bb9394a38b1c5c18d91c4a78f0d4c1d453c58a12157a9e1c5490e2e1d941b993c18f3a4d3c2af53bf854e0d2a9dec50d0bba1d0a2adc507093a156a9ddc5cb0c214ee68db8016a76f1da43c853b58e4e1d3a9d9c75926894ec62a084b10acd4ebe2fc93ab0b154eb607a81649193212c2be88e711914eae326876b0f194c462d381baa5cb1d641ba816525ca4c429d4c16525ca245a9d3c55706f24e940298186a74b155c1bc935f25c2056c00b53958eb24e548dc445d89fe156c2658489075611729bbc2a5061d22f642c8861123222fc3f988bd26ee05ba9d1d343022223040b787fd90ca1ff29d0cff5201e0b347d1539f8a7a1e429cec7f705fe20fe480883ea737142c9a1813b11724e6648087e4a72f1c94390858aa72b05649a25393921a242c3bd53918eb24cfe1b6933f26914e3e2aa837d030614f43d55361a6c21fca9c6c4790d194e2e3b7876d0b154d4e260876d0dbd1fee3fd935307294e262a48859116a24241ca85610d4e1dea9c3c5a10cd54e1645f88bca70715149c0c6270d624b329bfc0e705654df60b2937ba5ea1f8a8efc11125d205ba044d1df0275021e043800b01114de62a18790a60317e498052898b8a1684944537789a6157a9bac5d90ea54dce153914aa6e31bec381858aa6d31c8c2aa86f90dfe1d9c9b4536f81ee4c329b6c5a30e1d4dae3af8778a6d31ea49b3c67d0d02162a9b2c51d02a54d8e18c82fea6b715349ad5361923222d2988c54d26214d7e2ab837926bb04a40c1535b8abe22d448c93118fe6245c98852ff8a3a4bfa98bc505262d210e4328842a6b346ec9abc39326ab22f49a9c8bf10c14d4628c86050ea54c6698c8894a69f22d49a6c919122d4d2e2a2865b0f25)) (q (ReplayFast.packedGroup 6 0x529639187ab294a1ebaaefc5cb03ad577697b91baabb74dac99987f4abb3003404053fd8e2a04449fe55d78a2a4ed2aeac8a10fcd574e28280f70a2a1c9cae8d4370e9d573e07b837711cd56762a185152b39573633b83c12a09572e28a850501ee4c2c26686e1285d572601c80b4ab8f028c00b527b814649eaae2c5a10f1d570e2d0874cab83176413e86aeab7f4ba4a8a532f8eb24cbaadec6eb28e149d63169274ab7703dc0b295b9a3de4d0aadbc0f706e2239aadac319262d56ce2948566ab630d4c38083a32b5f56a43c755ad8dae1c32ad5c319027556a635f874cab4f00d41de55a58b621c1aad1c29907455686342847eab3f4d848dd559d8ece1c8ca5487a9073650bc3a987930dfe1be42e2958aab371bd49b555998e4e50bc1bd87530f561ebc38195978b8a4e2aacac7ab0f5e50bc3a9876f0eda564e2e285a30b1556468dd8371116a486ca5a535b8eca4d6a301c039038117de2fb86030b15563e2d4870cab1b16a4ac5c6270b15562639786892b05561e3058752ab0b05ac0ca558386f64e2c3d55581837a002c0e9557f83e2443aabec871101155ee89184c71ec955e634486870b15032e0ae80cb0301544e33b8759269a544c3cf80c106c6061aabbc3cf09f552f607e8f86a3b304648ec443b899252f421d5575a3d652f42644885910a247a9efd3df0e7555ce3af88a0aab321ec43a83e7021e5562ab8c6f501fa3e12ab7c875123955b68db80b4aad7168c8e695698b0e1c22ab3c5af076955961a5956390aa245220dc41b08c1240e3fe8902aac347bc2af555fa70a157aaaec11f0105556e04c80b4aab301940ab55578242055aaaac3c508fd554e8e59551a8d21e32aa7d2f502c955362908438aa97244caa4d3850ac1551e039811f2a3d551620788a0aa871474a9c954189f2054aa9fc607288d54f62d783baaa770f0494755398a3a54de3038752a97713fc24b83ad297554d6303874caa670eec2d5845eaa631ce47ff480f8afa203aa97c61d114154b63918752aa57233c2f25529a6c21572a93c7672a4b1c8c3d455238e3e52daa90c6010b15547e28e8154aa3b16cc1de521185d24844178551b89f2055aa8cc11d02ad545e244855caa2b0dc4a5a5513a69a221c3ac86770f36135c23955118c4e19b2a87c057043154361bf8182aa171714346532b875a4cac26553fba7f61332a84c03b0771541ea408776aa0b1534439c1130e3e21cc48f879aaa0713e40c1550181f21bd426654ff82521cbc1bf830ea9fb14e423054fb80a60202a79c71529e553e6370874ea9ef51a429f54f5866604ec26d873ea9e719dc3cd54f189ea1d4aa77c035005e118aa76c53908be116401d83baa9d700dc05a4137a62a04daa74c4190b15539ea0c86f127f50ac639582b10dbd539690d91b8a9c7186c2c785e70c8e22c446854e18e2a1e6aa6fc0310101537600a8102a9b7161c38354d987d24ca699484c8a9af028c90f54d58eca534e38a879ca8870c9ca2154d1878a1202a67c5e5114e2342a66c035076d532e2d4866aa993026405e54c78a2a15baa62c5150acd05b6088816ca3eb1bac8dd91f50991530e3c1853ea9834d3c2af54bf916e157aa5ec883113152ee26585ed11e322dc2ae47c388da1aac3e188f0a9731c54a5bc7590f391c4620b847e8e171c442c1870aa7ab141437584cd262e17b426d93d4a3b31d941b891d8a81b4a4c0d353c58aba47d426640ed824603b29e1c5d103ad4ebe40181a691531efc45453a78e5e1eaa9d2c5a507714e6e02085b303814b7e3b387a8a51f103c236521585b6081c1884009801202ba902c4170901477e3058404a3a316941da400980121f4a48cc3c508012436095890780b213ea482c5a90b561d2c27a840088bb152422e49018bde4eba47fc51d28f123e609493a491df04a49d348e98a924e6a473c54f23bd22f62a488bc91cb155c8e848e38a124f0a46ec23f11c5236600a9204919709fca0648c58b3e4b7a461c549278922fe2c7928e91670b5c912486583da48520b8c54f02e111be2a5846e8ac315242b0479d8a9a1e720b9c54f02e505b62a7816c8f3f15343cf479b8a9a1e6a3d0c54d0f4111ce2a5847288db152c23644718a9611c242ac86510a920e64328838914722fc4514873917e21ca3f7c8bf0fdd002647c80088f9323e43e4484991f22122453c907114d1ede48387b690d3241c4344801920e2002458c90711b9220e477888290eb240443a48af920223fa43ec90d10f9038648680e09103243444048a192322282426c9191099215e42b88e8915b215c46c489190ae2242438c85710e10f0e45983c28fb722cc3ed47cb91661f2a425c8e7109515f6482857c882b241420a47b3920a1eca455c90511c91f6648287d88afb230c2be48a9919615f2453c8c50af9148e4588522914b22b429148a3915e148a450c8a90a4521f6455852289bb229c26e487591461372439c8a509b91f7e45084dc882b21f420a43c390ea0f0a3dcc873078503863ef80e080131ee4004455b8a92156aa5ac11902df153c0b754b38a1615762a4855ca96308ac2c48229295f005415c54ad823a060a8dfc717237d4c162aa9304a8931474a2452e18aae4b82979c55525e548662d89218a4430b74910524b85ba492a36fc4c10dbd03b626180ec8adb15442b6456b8aa215aa2b4c5510ad1) (q (ReplayFast.packedGroup 6 0x4532769cedd1da54ffeb5f89772d6a5a541cf93eb06a659ec1aa93cd09d613e427287670f5a52a42aa818b2d9a2604b49946d21db3b5486482452d521e2c8a64edd86320dc450c4ed386e22ba2560c9772d6a5a549f583532cf60d543b387ad29523b4c560839f2d713b4e5c682a7227e0dc4563818f03165a62560c9772d2a4fac1a9967b06aa4f3439484eb0ece1eb4a5485551da62b0476e818b2d4e0d2408396191e9a434e07b8a669dbb4f343b387ad06a60d54560855509d64facb3d8ed312ee5ad4a5483712d412b06b6190d3158218cc1174977ad6a5a541cf93eb06a659ec1aa93cd09d613e427287670f5a15549ff818b2d9a43b488796c512ed2b0676e8241048a2b02b62d6c52d4e3ac411a82391d2a5b2c76f56c5846e090412296c52d9641fa560d0772d9645924bbcac1227e0a9c4bb4ac186e22b04b67c2a7228943b618d90ed12ed5a4e11c82372d265b2c76b56cd817615148db80b5005e00dc0aa50ed86361d9c3d696a721da5b261b88acaa7ff0d4c9f5907127fd5b16b5390d49da75b148638633045e5aa4769878b2d915b2e31385ad27a158660838f4d05920b1486b961920995b261229140a7ff4ffc8b356c3846a08e411b907722ca584c76e53ffad7e5ad49f583532cf60d54b6193ff2d8f0d2486c53ffa18e5b145be8a330a22044c9ff56c5846a08e411b906b2282584c76956c38ece5b06b5387acad7f5a541cf93eb06a659ec1aa87670f5a5afcb5cd6a72d715afe9f583532d2a0e7cb5a967b223e0bd488256bda36e53aab5dd105221e0b0c16082bf22763d94b109068ad7343f4883834921715ade8f78166ad6b4fac4c35097a7d62e9a82bd057212e08e48334e9f9d3e425c1229066ad6741a4750824521315a56b4a83550ece1eb4b5396b2ad5b40dc11f8fd4ad575aac1a496acad67405cb58c3491fa95abe15f8faead5b459c15f908cad57436415f9058ad53489c31991d7a3ae14fa876d0ed223e08d411c8237211a4644b098ef6ad4f18cc11556a580f201cc00b55b9ab724eb2b51c20f03715a8657482a715ed5a7e61382a718955a761b8914ead375a6cb4e823d04763b5ab4ed06f047e3a4ab4dd0cb2096091c7575699947e2e84b2e8b92a287450cb4c9101046a41bab4cc239047a416ab4bc0150215450e86590b70486412a838d071064e0c6c5215071948a0ccc5d34f3ba2865a5c83882cf1e755a5e16682cb1edd450e8a18f6705a241aab49d6931d2608d47615695a7d60d4cb3d8ff2ad2708ec11b905aad2316b40dd568f806e042ab46c0ad02d14a0e2e89282ad17171c39956898f5a1ebc396938aad0f00ecb42c099016d5a0e04e80b6ad0312dcb3fc6cd08f21b1a611c5810d192e3e0eb872d0ba21ec2356c8ed0d592e265c7863f0c7a2e225c7cc230c822e3a236c52108d922162078677087222143cd567da38e1e4ab3dc2b50dba1b6c3d55679a5b6075a8ffc5a10435049e0918187030a049c8ff5677a7a21ebab09c0392c2559d604c80d2ace7179c456880889ef139c27b8406ab3f567ca5a567184864142b37c5890e1959b67f58f27058a3e8ab35c71f2781048e0ad8123030555f6abe83ae81db056c07653d98ebe4f62b34c0150459472631391c8906f20dc2665667a83203f441b56658482091c7b056638bce5986035965f8f96235ab2ec1132be9596e23c84baacb300bc05b565784e6595613d9653813a08c2a73c50329cd594632e8792a38b140c9f84841a38a2104a8a531781f24c5ab27c5432b1f4f343b387290f22563c3c9564d98a21bd4608564ba77e213c48d944ea7b30a9c1b893d92389540ea81856b2c931394273938eaa0714b4295837d2a06591e1be87aaac8b15342a589eeac031504b0054778a0651dc266564381ee3cd2b20c113287958fe31e875f0ef558f628984b30add58ee1d69020ac730f0406b51c582324712adac0f92b6958de2c4866c90834bec420443b875a10eab1ac6ed28e147161b891c4a65b4cb42665633ac4a3b3c11d90c2ac6308a4b13562f90061f4aa80c5050dea540444b890f26d54706321877a906f20dc8e0562d8e2e1c5462a490b8dda242ab13d6272c5e58b485d562f846a0904759562d84763b1ab13d05f2c4e413ab15c2350486438ab14c23d2229589e11b8e96ac4b08d41208ebe825b038c09656238c1a161c3865621807a587e2d881c0ac3b0dcc1ba8acca8db0dc456b408982220224a3643ed87f60fb427d45c98b92171c27d561b89fe14142808a8aac3316c438655c58b465712b0bc2a7136d58568c5914b058e421aaf3d5e70ab9584e2d6826d0381584638a8717137904ee089813aac1f0eb4265560da9024bb2b05c6f11355582638a8717189d581e006822caaeb0eb4aba5605895615b2b01c29304f5210e4218920906f226c41b5601896215b2affc5130ad557f660886eb1825242e48593ec907b044c15383730e3e4efc41e82feabf7491c41253d38e2e4f4ca2755f98dd6299aafbd2f7118557d607a88e8abe71c143c755f18f82191aad5c0f52b5553b6a2e85430962196ca76934aabdf0eb477d55ed8eb20dd49b5931b0f3957ae97a8166abd31c9c9a855e7922e22d2af2c5ef0e9920e60b2810d8fde214a083c10d001e041a169c4cd113a20e416947e9a7921fa43f155e381ee23a2af0c6eb0e7d56d608986f52b69) (ReplayFast.packedGroup 6 0x37526a5c2372d8532de10a86c3054532c635f82a2995b32dc6568d4503ea32c2656c1fb03de32b265bcd871a9607c465b573787fe020ab9ac5cb03a923762cc88dcae67172c02b81d4ae63187c112572f8ba20742b96c05d039d5cae30d8646ae530dbc1bb8bb8ade315542ab96f115b65c9e1b88bc8ae4b00c4041572380ae073ab90d5fb05195c7e02b971d8b96074ab8dc04500d15c660ac87a0ae0f5c1c6e95717904e200cb6f51d98e3e4762b8ad2a72df55c4e567837517ad4d6e1b3935aae230e1c187544b8ebe512ab87c0472ded5c36104970b80ae5c262e881d2ae0f0d442a88557033234fab82c04703955c0e2a985550d1d5c063108224a4d716ac01d926aace7165434f85b92ce60692b7fc69f2dfb16e42f356fb80965bdab7ccb3d06ea2ac2b7bc5bf03915bd62a985550d621a3ab79c6212d815bc62ab961caddf1884b7156ed8d2a53da32ac6550b152dde0258b76add7028c34856e98aa2155c0cc56e78bce5b964568814adc7024cb60d6c1050d5b862e8925aadbf00940d156dd8a2e15aab6dc51d0ea542161659084adb3146428e8084825b050c09656d7846a5b5600f81a6ada718b412792acada3166cb65922ba456191ab66c5b92d995b0e04796c2ad9b1654b3996caa71b189c2e886b327195b2e01281a6ad8b0fd491f56c38c420a2cb60d5fb04495afe02585bd249b0a2c92681c8ad7315c42bb8646ad3701acb4cc8710f995a4e0478224907b0c6441e477d8ebe0dc4a5a87f525ea213c9998167069a08fc3be56558a2e06440a9430989f21ea43d585d10612075a645c6d7056d31f6017968498eb31f463a84911915593e16582c120b55866b0c82cb058241bab0cd07b058a4502638c49b18e1563e247849318e531c624a849d18e131f6246849718f953de3138668a8db12fc23f53579e6a3ebc1659002a2d73e3c84982cb22d5485e34183cb08fd473e2a294f6a3930fe42d28035077510ee280843aa38f16842d4874aa2ff03940508016a2eb4d5c2af51478a0e1274af351139d8e417c1239114a067595411543b9806a16941fc83b8a05b18b42d682550cd93f968198fe50d4a40b2870c253007202f2840c33106360ccc5114b8d852e1a2a5a3c54507792d0e5a385dd168525de88c908704823bba3c2c9770f0a0e8a51fd0e1210208d4889478592ee4f343968729171a28fc8e3878f0e0a25dc3c293eb228d456e0188084947f28fc4ba5147acf6452a5c7c4810d1928fe5c693cd0e5a1ca43b387ad046628fc8e480bb12ee28fc2d68b8f21bf51b484350ab85e23ba607382ba971f1d9c11996c0947f08cc3c289770ece1eb49f5878f0e0a16c451f96a72cf65a6a5c6c78512ee4f3439487670f5a52a49f593d126ce189c31987930f1e15145c68b8f22960aec00a800f1dd1412e855904b1d6608f474b504b847e412a855ceeb210608ec8714ee9ad260a725c7d21922952e369e68729295225dc3b387ad27a2189c3c9878f0e1a15142a1852d26ce55e45c6878509ea13e427293eb052612ec5c7924b041e08448a34b8f874a02ec31986272b1e2e3c05d84bb0c66189c16f82bb002a473c0c4819502aa01f490b90ab1dd2437c11f917ea15745d48ad90ab12f30be44bc558f80260aec5c7d69b12e92e363c28977279a13d427287670f5a4fac5c6867d0d0e189cb0c8793171e4a542a1854500ae0e8c25d820b228f102490b9146971b4f349e88767279a1eb49f5928312ee1cb4394958f03a22e3c104800b00262e3415d909c971b25dc1d293cd09f21394a548b8d2c9e042c296815503120652b4ac00d002a0412b29c00b00260412b0cc72d03a11e163c287670f5a58644bb96a72bd5436e35892ce82eb05d405080ce9dcb45dc86d823f1dc942760d9870505d53c662d681bc8f0b4f34394872d12ee1d9c3c2967c9dbb0a4c1d147859dba25dc9e6872d0e5213d427287670f5a52a42a185450f0a06b40da81b7077a4d9cabc909d0976100490b91808f0b3b7415289771e321e141754f1992ee0a9476e93cd0ece1eb43c787051e324f443198279006e0ba278cc9770ece1eb478c827304f64f1631996529e333b744bb878f0e0a08cc3b387ad279a0a4c14b8f1904f218cc9e84f19a7d64f3439681d1295225dc84e8edd0f1e1c142a283bd0a860af439484f509ca1d9c3d683f7016e0264abc84bb08023c6287ac4ff27893c6690b84bb22d6468487a909321663c640fb8818ad2702dc13c4edd9dba58664bb91789dbb25dc76e95eb8692439a9a3c18b03053b764bb83a312ee1d9c3d696a70526093c14b878f0dc24f349f58b8d0e262614153854329523b749a3969eab1f25dc1d154778946159aa36ceef0476439a9ffc19128ad43b62d881baa13b5714307506d815a2ef2825c247209d3b765978bc30662177c37880fd28ed3b4e01c81b8971b25dca54958e947f25dca5480bb0a8a563a4bbd4a906a625dc51f8bb2958357ac3fa4a3fad6a0a9c56089772d6a0d541a994a927fe3b4c5c68319147d3b4e9ff96bf158225dcb5a9695073e4fac1a9967b06aa4f34396872909d61d9c3d694a90aaa3b7417c8ed32d4e412cb4980bb0a8a46dc836504b8e5a1ca427c909d250606240ae906d1d5e0904122904b2d96432a836c0bb016a00e48e491429dbb13ac3b385551dba43b496e90c89dbb08d411c906d2d96)))) (q (q (ReplayFast.packedGroup 6 0x50043bc546b821e51aac41c4a30ad16206498849312691e5e3cb8224b0ff0e341ad9010b0fb4fbc0b3587b9fd238bc0f88faeb0f3043c0b7587781ee290a44cc89930e561d61d698738a061322614c6f10dd630a2a50c73129415fb612997ec8fe70a142ef83370fe561c62d583b4b0df1d9c1c087aab0db048403e91f8b0d71c1437e858ab0d3144c2538566b0cf1bc43758c2cb0cb144c1e284a70805618e2d585a10801185e34284ab2c0a185c2b35861aaf21ea2c2fc72f0f51617607c932cb0b708d4843473f8e2e0c8439f58598b421832c2bc40f10f9202e43280471015615617885a92f0d614e3758778aca31d9cb284899911a2262c28c23104e9613e01c97eaaad315fcab45565aaca4daac26c1d707961744243584ba5b60752c0ac57f3029612696a8156a7f7140c9fd58478132610ac22c20f300d610e02980ceb0830c4c185872b057160fe14983a8b07b0fd41f982212a3b0104a8e583b876e0ed491f80350b4a0882c1cc6b30f5160de20783c1114b21d4452583586660c9c6095833807a06fac18c3ff0c295f9607797e4b05f00f4bf7582d835a0bc2855d0ab05d560ae04c80ceb053039c15c5827839e074403092da96ab54545aa582583a6018418740a7814e08c2b1bc5832c6d608e913853eb04346fc4819514b03f107429f581d89ca139c188581b8442085c2e591ccb03306b4b0158178d2a177c5a153a587e64e929f4c50327d160562c28668b0270a5c1d4581189ca139c18743c9879201dc20347098b021624384572786ea5c9ac07c05300fd6016c02973d20555e063ac9780b01b0dec9d3580bb00a3ffac04c5810b121c1ac03c5b104be5b0ac02cf31026638aac01c303057504961858313024a0ae2c00c2192f9a0882bffc24d2fd95ff601d83bcaff75fccbf351fda3fa1012bfccf7b1e825fde15f8f6cafeb1cbc3d75781af0252e2270c4e10a7d5f3e36b97ceafe7160c2c48668afe312342ae57ef8b5a0702bf6c09d01715fae2d881beafd30dd45fd57e78b521c1abf2c3270e2e22bc41f91bf05fe1b8415282ec879b0f3424357e38ece1e4abf0c909269a4ecaa87d50f04415f7e8f6936aafbb1bc453457db852e0e8abecc37b0745193e327858aafaf0a64597550faa1e0202ab1d56306995f56284855f117222bc9cc94f4afa700bc1d0831304125f4602b8082af9f16c438444838906121c1e284beaf9b015c0eb57cb892e579ab37c5812cdd5f2631d86e10f291cf6186873caf8f17742ef8964a80350041ca57c58016003406757c38a26129c99b57c1850a2492bdfc28505062caaaa6d54d0ef517c62f885fd27155ef610b95c10439306637586f118315eee0d68216a29345dc871834922915ee6116858103815ede96785a12e715ed68b4917108663b8abd9c4df09da054282bd0572f635ec4121823521ed5ec689a823d218543be76784c71cc542fe85f8245046e43ba85fd121047e42fabd7c5810b0a184abd6c4df09da054aaa0c4e52a81397e7368e5f0486398a888c4eb09820ae41884f5da222445c2638f5caf4b45cc7bf84c722d14ca61b397a493cf102420185a507791d16029802f0105123e24d848f13cd0f8648d884f069501c699483e080df01bc00080708e7b1cf42688744af570bc417486d705755ea61b497a78e2a1bac98e57a586ca0da457d567383e659cab68c2472da15afe0f396bea62f1bd498b55ab822656aa995c501265524162d08904aeb718b4bad57a3846e5a4a63acc7118e9563e24a958e9dbb0d4476e56d783e25b5a842c2cf210958a611a9628a3eb13fc8fa54438a22510abd0c3532f0951de3ac9348a1b7171486d53478a8251da184c11d268d04b6030830880ab015409650e1813a4382b51c0332d455e7e0518228af3b1454a17550d8252543244ac54d11294ffe28b93feaa07063ca81562185ce5882bcdc54329895e663b2836929a55e5e152834f044609dc16a8274af2b0484b2a579386420daabc8c50329055676ace930eaf1f03f4aee578d8696214c42792fb12365dc2357c7fb02e1156e2ad849d117623b4357578b8e5a1ca49c593670f595e262a79572af0f0bc417486d70e0d5e16380878eaf0713c429f532d8dea4cb2bc0c91b26661dda442c48f11095dfe1a883a8aefb1454bbdc5410ad55de639196daa33f050c27d519da33a449434d919e9e873cec7be82bf1e855dde10781bcaeeb14f43c9577389ee47dabb8c3750f3a136c0b7576f8532181c10f576daed6435412190b8aed708d411e910aaed31404a1857618e5e5d82bb3cec51dbe08e475856b7ad6e1582bb2c21128495d8e1089742aec3048427d575f823a4d92baec12906255d6e127866caeb303f497557578e025d5628e942eaea70dec15d5297813a4a5aba8d4f70cd218a43d45507aa0e133248cc4a9123154862fa9520a6df14149b755958a2a1c8caca574fa6865d369a7944e81b3154c2ab800b001a0362ac0c5cb0406169cac0574b842206f2ba4c1d704395d16114822b001a5d12ba3c6390b154936025924c9a7f015c03f419b833634fa78cc0391e315d162c081bc9a4f348c69582351a4d5d0e2d396c3807206f266dc55109e6155c270819902a513be27784f109e61384b618cdaae83361c1228db8ae7f172c0e8573d8b4e084cb9dc03303795cce1069732ae73161433656c3848e) (q (ReplayFast.packedGroup 6 0x75403084fab3231afc967597987f265e2b8ad715035132c61328cb0b31f02d404d8180b31b00440068082b3170044006807eb3131a6cb954029805200b47c659878da20ab2cc2c0932572031c3ed881eb2b30bdccac5983902a2084cc0c1c9000a0892cbfd011202e0e647f4597d8a7a0622cbdc36f11cd04ee18f813ab2f31694309597786fa1e12cbac87d12361e82cb9c0532ce965c60c896dc826f04dc94a555d82a655740a756b1a02e5ac47f9596f84d25d0acb6c23d25313dc67b882cb058a45127b8cf7f057e3dc2cb5cf35058a3fcab0bd617134965a68438f87058a452acb3ce5307ba45f216fc2df2369659620e8486b2c7264c1428988b2c3004c00a80d2b2bf4a0c2e880d50d1e1a3496b8581271546be34f86a5235d482e905827ab2bb03940af5815b02a4b3acadcbaf27b22fe2cacd259105a5c142bc82acb2ab164c1ee806f2d320eba9c7c79932aa4e3ccab8bb30a12062caa080ef25ef4bdc2af538f831604749c7595783160474391938eb2ab2ebca818bb6b2a714748bfc15702a6014c018917eb02f00cca61c5a7037d306e261810a96871e2ca6145e3b02e2d0c2f18c1ab0671b5c15a417382320dc40b942e785ce60caca8c045329f006c035594d8b1e16f41ef86a30bcd4dde2c9886522270ebc434880c9d2f028c11844d9801a034a1f3d1131d2d04c628784d902620f9a48bc8b5109a4ddc1a547fb8eb20dbc3fd839509b6245aca5c37907495f7ebef91bab0e71c94390858b25fa61caca4c6852a4d651e16a8251324e0ae400a97b8b28b0944114594383e65b2aca0c08d015d64fe82e907903ce40fa79ecf3d059241f2889d93f22260904775593f848e090c7634e97a1063a5c889593da5b655dac9dc76726f164e638f8300b26f18d4115593581ea239abc2c3572f0955162a59544b2673e5c8b982cb213564c6260870eb25f182cbe1c07d2f8564b639787b0b2571c8c90494c70a561aec3d45929823a06340c35927801e0034128822d0b120ae2c92c01b0b1e10ccc91c3dd075d648628e812129564bfc3939449276a4ad410a971f0621647e3919538b23b134498e52ad8c5a4ab2485c50912154d86a8a936111855696ad282ecb13f062c09091f700f623babc0d1e10f55579e28487152972579cbc0891d0d46627ac12c30b0b0e1cacc12591b82560c3ac8cc0f711cd645e1b38170b22b4da4c5645ff8bfe17cc9c55913895e181432d86c4b22322dc99998e4920b1464482560f89fe133294ac5012c1d029e31b80a6a5230c0c9489295046155662869558a9eb1444a7a56bb857a5aeaa6cc50129b1560e3979582a64f122c99358a7b14e116ac87c6750f416436bef855eb2170b74c84c6d70e1d53c627194f0aee34d3490d87652ee1622e051988ab20f082c1504917922e2162c82c5b10e1d3a5e1228e96b2071c943a95901807a0702c7fc7590ef50e5e18e839691e723cc37b58fd97fa19dc5f843cd882e0f32aa4d549123d63ee2d78458b0e717e43a644f780fa13dabe4c5ad035a19b221ad8732f9210d2c7cc5cd0e6513de28d84f702a95696ad282e8a35b46b44df58f78b9e1a32c7ac46108c6105c25e58f3a0b2426411f8ea0b1e346148728239222d63be0909710a35b12744e2519ba33646b2a0dc65b283563b632d84af08b163ae260870c921b243404158e9a3da1deac73c4c309820aeac42c417310a121ac72c75f31c718fc3bd58e18c7e461a9f9c55327e55f96bf288b8b1bf47a430658dd90d22342c6dc37b14896366375873a8943105c2509554b1af1cbc1bd87aeab43105c25295a0aac30c948014163aac2058a9efd3df09994ee6276811f277105660ac8172b1ab4d4c9b3551b89ca546ac69c5d90d5551162ef9444b1a31d9c9a554598ece62b4a2c87a8b19f03dc266544182220ccca20578baf161eaabeac0f90de25f52c66d8cd144a0cc452d58cd86660cec5a058cb801e160c15c58c99f5e076c7e1543ba8760e4ac63c0e7318b00f408558c3872a21649a69798b183166c0d258bfa60a61648e6878cb17b00fca9e58bb85060e52c5cc2471fc5485610f9215042d215e42b8814aabf557c43048fb8e2a23eac5bc03d03710cde196833706722882c5ace2f1f5e077c7e158b386ae4042c58c1e52e1d62be90d9330b15b1d9ca0a48458a561eaa19ec84506790f8e1e0848b07c562ae0548168b15300dc08258a78b5619aac52c64331224fbc3bd58a3881e5e22c50c5850cd5627e457873aa63352e498c93e8b13b18ecbb3823f048a42e2a47d48f0699626e0298016abc3140caf0473f8a061bac39f830d861a4daac4cc395287350e40b3589787123fdac4ac9d7075a278aa99d53308b5624ea1d839491e715f44795891815a059ac43c387202d1b8e37189968f2f0a941a546e38dc61e5c4c846e3b0fe0af4bc986e2af7f02b451b46e38a12157c4608863116e4ccc45a884d24361b8aa35d03b20621ce48014797b10e145c375936b1212244c90d889b266251ac9f446e386ce1d7c9b5978926620d340b8839506961dec371861d022a024c15682390f2d232e46597bf12d9623e32180ad1d116236375936ab11701740674899875a2264a9d47fb8ff605bac44c6170d0a12ac294852b08fe13d43d45887a0060ce4494554d8fda1fc444189152a9954ee245953ab10b13a429f54018ebe) (ReplayFast.packedGroup 6 0x16741ee8feb1fea3ee417b85bd35235c14d47d6e50bd16a36d468f34af6f1afc10897b6b51b0194263814f20026a2e0999a89815a24cad43cf1f1fa6131c7e65661846667d400d803d2a6206e40ec820333d608fc8159a811f7e16f402396610bd167ae7e88fcf1f9a3ec4c9283dd0b7a67aa384c5b1046640441718708b327664c7f547098f0e1c243385a81a0560f7480e5531846600f4d409531350616b40de82111fea402c39c900eaa6311442d385ad2a616a06119823f35023f4c22885a71f9e6a1639c8fc8aa6340d4a98902ab5074034d40c23f1f9569fe05689e0b4fb16b417187870ce216243875a7bb4f639dc11a8e72b4f7090411b8f9ab4f369d47468fe9046e3f52d3bc5890ce169d611980bab4e70b548f05a7185c6587ad37da6f048a08fc7e25a6f9fa208dc7f155b39cf23a2411c8e76a7ab03dc9ea55558a26129cad9955489ab246c3fa876509aa4cc2d36c36922e969ae28c87272b0d69a602e80d2b4b7696c94a5a6781ee0d9c4735a658e3e20fc43a9939077e070c2eb5a638e4e1474a24928d0e9d69863978312a7c71c8ca1787672a4e1be43a987930c4e54826c0c36706424f8ca8a4c0da89e30326b3cd851b020bdc6b34ded8d361a946f65a5f8ed20ac2d2ec0f70995696e44988872a756966017808134af004405b5a558946116ad29c60b346d694628a818f0add693e0c79456b49b1534a0287652ba94fbe9f792ecb497486c0b75a4982ca691e3f392f5269a22dc3ce84d10abd69161b781670fce486c9a684db82de136ca5b5a43829e55041ff96dab4471d34a1a85d9344555d628686eb2ae9690603c8154b47f1d7c37588a312264daa996c501265968f63859172b0c31464391942f0ea61c0c37d85ff30c168ee2d2874ab473046c9b25a378a321022d1ac4790d1d526608e949885cf16c41735a3389f60fc40ab48458e46211490459238b26648acc0c5bf0c426602d18d259102e48742bb92b2b45f0a84b928087073a054ad16c1c92dca1792334c5a10cd1490e1619242b457125c2b05a298e4e1474a24874f0b466422d13c07d23ed03fe08d80ff26c96896b1382711701688eaa0951b01de01949955a21866a03dc0338136a7f71bc419993faa3af489c31691d6ab830d4cbd0874d075218ecae05a1f857e454ad09da1134252b861d68ae0b43b130415c5a1b842a053ad0cc1210626055c0a980572e49685e08e818095eb2b9c1538af49197232c5c0896305022712d0ada1115d1684e3758aeab4231bc437a8b26b41f0d9c1b28accaec31554bb05a0d8bc22752483c11f120d6826d048f9cb41708fc82458a18afe6282d04cfc5047639e2c33d8092995483ea01920e9833306463686f5182d01661f78059079d326ec338c9b0dea30aad03cacf06e22ee2c7bc4fb23f663dab05c121023a0e029dcc11b2771500e375960aa6830dbc3ac934109b6500ad02c7270e9e58ae370936eac531fc426e490da95604849b280310e4e145c2a892092a725214293890ca58364dcb5387a8a1070fac1dd505f8c22183c39392c0a09f413cb1596292175413e82f90830472413aa40c6eb26d652049f45a038646457ad00d15f210e077485659ff8d7266facfec0b533f702ec2a291b6b3f3462c39c9182b3ef0e641ce9010a08307d40f49040a923113c05d515d9ee652448ae59f584224c42bc0c37b0e5e5e0497759f38aaa0dec39784fb0a6a1eaaaf9c3ad29b1195e32b95f2b15f5b6c2d19754adbb134cc5787e6a4ab1474391811d0aae0634b6e85270a5614b427d952524aa0602ccdc18d333567c628e9586b3df1adccdf59ed82f60352921c3432486661acf5d8dd0bd14a9e00f9705254e069acf4c25d2d45679e2cd82472d956796393830eb3c7048418758838a82620acf0d2ff295600c408559df8afe172cceec70f0ea1676e3218eeab3b34c6cb1f53bd864e4ef2cebc5150a860d4cbd087013362171acead33302ce0d3411f877ab3a713948bf51eda3da1572ca9d953030d67463b283752f19673e28e81210e4e1544aeb81912f2a65c4ccd96db29564ad429383ed0b461724188820d0c216736085815487c30a9c1f0944e9baf375cc1390aeb3971d7c1a559c9a2ce0e6488759c7862a0e4abc2c65d2f09557eaaf8394b38b4dac07782a50dc20bbab28c3572ca166f63ac98fab25309dc1708274a933063428b99bd3251508e0c6851702521544397837f2a1a5264c9492e10a6e15a427d84772845670e1b6943ab383018c0e959bfa6021db4a92413d81de04f2cded17f030566ee111827492171c5c48555658ebe5592cdcc75f054e5592bccc50929825e622e3c7910e9a1d3c2e3946880eb047c03a91f6b1f70c7c99f54eda30e421c11e90e6a7cb12c432d85430f261e3ca76853931f5215619c93e481bb0d9c207854f1142148c43e87e70ffa2154444816702ca645c998834d2a76008c05580dd01864ae4cdbc7bf103d66d697a9890b36713b426f8154b3631c0cae159af816202cc00b59ad891a1574aa288b4b3570a2441387bb2df549fe93f92b2b3531c8c3d759a78b96496aba3c4c10a6614d4ba359a59e4e403c1678ff4b34716941dd59a18c3e4acaccfc42d07b20ebaccec3f30769666e28b856eb3331154bad59978d860fb430a5995858a0b247d65993a00a0d247e552878242146ca5041d5a50e))) (q (ReplayFast.packedGroup 6 0x24c2bc81d90b3208cc7398fbf01b66a041d740db90ce21c43d987cd01b601b409781331e3600dc08182bd05ca1bdc7d648f59e1e3ebc2de8233040639d447a8f0a9e1f16f42bc82331f3a39e47878e131f6600e404c805d11ee69c47ec8fe70dee0b3c1618f211fae039c00b4f0d83b240442cc8e1f047e08e4bdb82331e3e3c347ce8e791c2600e447b9a711fb23f9c39c84c70bd23c8446882e135093c3678f8f0d03b240442cc8e1f047e08cc7d882031f3639d478585e90072026446880b910d26a1a7d8d7b71f5d3c7e0ec8f1f2022166470f823f04725edc119921d1f62234443483af08463f147e38203017639ca7e3c0bb1ce93f1670f82391fd13ec60ec8599046617a47d88f9d1cf200e4d388fd90e723f9a7d8cfaf1f37080c7db8e750e7200e4d388fc09c3b3e6c70e82031c353e6e104820f1f313c7e2cc880d2d5a2052786c1d910da387c11f82392f6e08cc47b8e13041e39cc7848e77805e556a709c2331f3a39e478780332ab523de1198e1b1c02384c47ac0392ab521b62de83dd004216649bb88650c825b9a37bc7390b320084100886d075e190c32086f711ea17aa436c86d10de23dc46b86f70c7e17aa70fcfc91f8e3f3478697b71f3618ec1198e771f623f4c7e5901b037206ec01e80330b4e3c7c70f97731f9e0b3c100813314413ec61198e2b0b62406c0de80392a6139de7e581d91f8e3f342cc8f0d07a25edc7cd863b0466406c7e28e2b33ea67a41018fd31f9e387c7d887390b7a67ac2f484c71cee234478f803935093f16bdb8f9b1f8e3f3478683d12036076431d823334de3f14ad9803934e23f4c30185a71f9e1a9439c85eb11a221a42638f1f2eee387c03e81069f8f3c341e897b71f3608cc2d98041245a07040ec82bd1f92407c70f973d2cc208147e78fc51f62163c35285bd0bce3f2c4679a7105aa49644168fd31f8e1b4491b501f9f925edc7cd80410466407c7e99a711f95407ebdb8f9b008208cc2d9922d03b23c341e8863b203e3ec4101820734de3f147e795b30d4a1ce47e585eb08a2235c78f87cb003a04ccd3e501faf6e3e6c02082330b66070415e922d03b23c341e88047203e3c7c00e813300da1f1491d8fc705aa3f2a91dc0df32b1407ebdb8f9b046616cc80f4f0daf6e3e6c786923d1f99407e2288fca9e1b48ecbdb8f9b32de08447e782031f6216f4786858f03b218ec7e58e1f07ba0eac7e48233203638ac7e99a930e7200f480f85e91cee2344d42c8692eed406e170901ab2df48ecbdb8f9b0c7608cc9168fcd32de3f3c2d399f52e8606f4a98803d20370b8c80d8f1eb2df5edc7cd823332de00f40dc82e11f9565be7868e1f2f6e3e6c119922d1f9a0f7491d863b1e3e65bca989a8521da3f4cd49cf1f1c3e3f240a78133059e2972d42c2e3203565be9168fcd300e406a91dcf0d1c3e5edc7cd863b046669bc7e295b300723f2c91d996f245a06e47e78fcd05c20f740ff8f1f1f92053c0998a26a47708ccbdb8f9b0c7669bcad980391f8a3f2cd388fd31e1a387c0ec923b08a20b842d385b31f9e3f341ee86a52eee21bc46b9a850bd55dde01099230846042c00a92d2a4775edc7cd863b34de56cc01c8f1f2eee48ec7e6577784665edc7cd863b34de56cc01c8fcb34e2406a786d7b71f3618ec11980332e7a3f3c2c79a9334de3f14ad986a51f9669c47e9977703b208147d88fc90b7a1ce42f288cf24b248747865777846600ccd388fd3245a06e4bbb8fccb5275edc7cd8233006618ecb519661041e16c42d98fd31f9a6a2ca98977785c25ddad48c081351b004405a5a8bb31a02d2d43c423075d55b63c087892ad968b62de804b34596a0e10593bab503108c05d5a7d80da0114786d55b1e195ede11e8fd49f7f3e8411e8fc89c5708cc87696210b62587c30181d90032010401997b734de38accfa820334fa3f447989a812056602c7df808f0b7a011c03687c524b21eccb8280df05e6492c7f85a7d847e3c7c7e68fcf1f923ec41ee99250266011c43887cd00d95ede0ec82331cba56cc7448e831c0267d410185991d0e39d473e83dd0b7a011c099806d0f8e1f34b56c869115a0ebc32085e6aa636a0c73f5035898e4082384d5310e1269e411996ad350638ac019820f2d4669c491682e1206a08fcd435777898e3c7a81ad01d206a131c7984e2b9c5608fc70f56ad8e1269e411985ad1c5e598601997768e131c24a98cfd504763eba7fcc01b085e648a795c42f139932c67e5823b1f451c26d3c82332a3a1c2439a8cb13506401c2d68ff9007a5884c1781bd201e0b6c0ec8203042216747f58ff51f723cac8054ff9996201947938ff5029e6a2a658cff90e125474d3c8233203e54c4d3e874d0d7e67d41088cb106a619baa98c23f0e6a547400d806504664074a9882e333ea43b4c05902b3502076410185931f7e16f402385e92cbe01b2a98c23f1e62547480e84c72069407e119901e9ff35474d3c82331f963fe480fd62108a20b842c685ad2cc13fe67e5951d1f9a1c2439a9a7904663c7c7fc9a7d2037131c7e94ff9aa3a3f347e89a870b320b8ccfa90ed03b2080ccf54f2b8b7a0bdc1ee9a908e1308ccd3c96ad2f6e16b4a8e80650e1254c4803901f20361144795814f1ff204cc39c893aaa6308ccd3c96ad2f6e16b4d46803d2a621144c1781bd201e402c16d81d90406) (q (ReplayFast.packedGroup 6 0x5904b3356e78636457ab33cbc9180a3c3c5db56418eca59045e2934fa9a64d3c461564187c22612afaca4514ae238c52955af930e238c4ca55a7932240441bc837d06c6599cbaf95a7125257d41a895af130d57d6b2095b9174d569eb5695a72bea295cb72d64b14855ab61a98996accf0df44cc837901de553c48d944f130d59762af84d1296d54161bc8bc518062fc4c7e9a4f09fa144ca8283c117c15906b20850b2cd6577ab20ca5707c2290aafad74f2bbf044c5db83192be956bead78b870ebe4d0c45a88b7109a4bd4cea55af8a1659aa474c113064e4d0cbf288e8ab4f2e9c522850b020e03d4a188f250dc20cbca9a8b2e919b16fc4665597ac323deaab6c323200555760f790a2aa6f1d34390870ea2a345448b682f7216954ae10b95df0441538618f900287c31d941f048438e3e210ca2753fb8ece62fa9eac51528a5124e0838f7e88db0f04249867708da53829dfc0f527f54e960ee9108a6f71bf4d2f5363aee24d563f3816491e7633cd2e859d11e54a061a9994aa4bb1c9c81751c3801a0702853d79f2d61210e4218113054e4d8a84fd1ef02c140be28a953690ff0e340c9443990fe10e2813c0ef2901408e1b498c2a03f0ce49ea501b820e3cd2805c4ab0add38fe9af811d03024d940ab80531c7e5c927e9c515096618149a8874d09ea3f4a804c37f2fe93fbe44f889330e93f6e72e94cd029d3f662a099709fa71004d1b85af2b4d3f3e933993c80e314041d6848b078201c27e6c31f2c8120e641c93be9f970594973816e9f930ffc25f4fc78e4250d27e2c3111f830834b8f4fbf82423ef695a831085bf1b5c16f4f999f7a07dc7cc4fbb824261227dcc7250bde1d4a7dac2e321d9391627c91c300fa1d548fc4e3f853254e4a9a86070e4a5884c004139a6f604e271ace451c7e076c71a4fb386325972774cee905760bc4007974a9f635d941754f9b8ed24a04b1b4f2d8e0256ba78ec7011e393c8e2c387311e3f0ae41874f1dab5e0ea2787c6f10636599a786c31f1e17044c3f44f098042648a745c37b2fea1a04ac14e8786f60c4a2ffc7230a3217fc3a94e7da14e07cc84f4e41a082390273dc7233352565c3d54e758e4666fcb6d4e5d807e0eda093d72d039e002c0934e598b461c1c2c386129c5b5a44876878e9c53618c3664e2387224d542b046178c2e1a1470fc52b2a4938762d086b10cd5386e31386b52995380631386b50cd9235622593a48b671694a8441cb8d461ce41ef82010bd50066bdb8faf003240840e58e1f04725edc7f48041046616cc0e082d5245a0764d388451047e5984108820311aa38747108e011cfa3a1c7458e5d1cf6386c73a4e1da0463fec7f690271cb23cb47dd8e1b85ee1ce40998e1381be490a46ac233245a080c10885b32cc201040e082d5057a076422888d51e5e3fbc7148ffd1f7a04cc00e923b008e1f1403448d5846648b410185b32cc201040e082d5057a0764d388451047e08e43518e131c3a3e6c78e8fc11f6a3edc1ef85eb0266037c46a924310960bd4c4c83469c271a8c2c781d90b7a386c7128e2d1c461ce4709952a9c37386cca641cb8032387c11c863b046654c48038fdb1fea16cc91696610c06076410882031c4e402c7dc85bd008e388480483df329a233c46b92590f96072c17b8feb05b63c9c715c133003a01b2710c44b01751bde2de86f69c37233c436d25910c91bde2f396e524390066bdb8faf0032404470f823f04661bdc743803910da0b84710486d846600e4d388e1b205d1bde8088e1f047e08e431d82330b4e114443695b31cba67d417186f690db08cc2d3845100725d0cd38821110d9386e2638f2e8bd322ac33d4019a022166470f823f0c3e08e4bdb823300320f441ee85e91c5634846918f9d1ce6386c01b80b52ab60054cc68f0903b2387402585bd039220344538f0b05ca55b41af4f0b9f5a1b4408582d71f3d38ae01e82e11c56388473c4e2b85c200f4cf48e011c435a5c05a45e980320f741e890111c3e08fc11c97b70bd23c6c70a8f251cba3c84107803333d2611404380832aba0b54799954100ae047c28e8f230e723c7418881eb05ee2d42709d25903b238742de88f785ee071a2f4d7b70bd23eba47ad5412db517a600c83dd2022387c11c863b0bd238ac2638fe733d238b22f4c01907ba0f448088e1f047e08e411982e3098e3f9c7168e8b041e00ccd454019a022387c11f82392f6e08cc00c85e91f3a39e401c925d34e20b84436cfe7098e3c822f4c0192022387c7d8823f046617a443681b933d206ec0058e010afe074c06d8e7490db0b841718e5d0def131c74545e9b00e1764a35874d1329036e0f6886c803340442cc8e1f047e5edc11981d901b60064010802b0dee38742de88f51ce63c6c7df80b52ab60054784921d102a22b42f4873902160b947d648f58dee38742de81d90b3208fc119820f34e2389447b8e2d243a1ce4d4746f783b2166411f823904663e747109a71040a384c7f38fb31fb21ce42de9a8f2439036e8088e1f047e08e4bdb82331e1a15e42de80db1f3a39e47d98039040a69c47ec8e211fce1bdc15e82cf05863c8447a8fd681b73c342de85792022387c11f97b70466387406d82031f6e39d401c9a711f821bdc15e82cf05863c747da88f581ce042a06dd7b71c3e08e411f90111e1a23d42de8e1d008a) (ReplayFast.packedGroup 6 0x4cae98d877aa6330df418451bf8dd63eea8a3c1650fe224549b5509da1323c1411d90f8a0fb103cd1f5051875a519a7dfd0e7223208e48c3430d8dd60c34af04fbb8ef24ccca374f3d86fe4b5c094997c9e771464ac34bbb97763cec16182c71e793ed645a97f09087210c8309051046e3a627b4d52902dd3d0e28e872725fe3eec7df93b49d6b14f43c64eb1af3a1b849b54e3f8ebe059c0b2877b0046023c600c0af0f9e5cc25ffc6f526712ff61538f6897e7150c28a943e97db14549d84beb865623ca5f2c50530b92f7e1b6966a977f0d44c0c4bbb9e763d0c16082c520f92eae1099816966702c41d2490581de4bfa47dc501290522ee29a853109f5210e4218241047642f2421cec9046a3ad23bbc52d2ee91cee12e8fb48ddf15042b346e5815a2792327c6590c9d18a62a185668b8f1f543ed80af0002031227bc03d05c206e2234d17d08663bba22ec5b132150f8612882d52f71070e1d183a902f6610a09ec2492cc103fe30f97a281630de41be80b1031e062c4c8898713325d3c49440b1827a0f0c234837906fa0d8c0588bc117f667dc5fa871f0ebe52dc1f0891b175e4bd4427933302ce0d34c72877b0152088c4ba863b06a209da058c37d13320de423481c301622f0c5fe944f2e9e246c52892f5023a509c9b240b1827a0d8c1bc875f0a92070c4c389950e3e513cba783e1228e246c48f8929130a262c2f69333270a04749b280ff02026394b1f877b01de01d44518975131a18ec00b840d016211720e1c13d07860de41be8363038613dc4cc875f0dd6579a27bc36317822feca9183e112362ebc99998e512ea104e1a8901083870f0c1be846906f22fd45e188e3180104f6234899306fa266409e81c3132e0de420985c70bb613dc5e245c786a6122424d849d132a26344c597a10e02151428c89050b8d176eaa4944e89ef158438088bb11da5702209c98506f20d8c1f0898683870f0c4c8413d87860de41b18715132e140c20984f7178267dca278113064e210c3b2891d27a623ec5d79399107e1b842ec85df06a664e417f8b3503860a9410f813d05d913de39a83792b5d104e281836329aa247445787650e2a0f0c1bc8991130e24a48a39445023a262cd13895c878711a41bc837d06c638fc5df86290a26515c27b8c072c5a2ffc5e394d5123a22bc281944516760f0c52a811d344d0f0ea6a891d115e140ca22883f12361d942a68113064e46fca21993910ea1bbc37285db00a207244068813114e0f0c209887c89ef2efc234837d06c613dcbd38c0089ef1d7c3148beb177e0de41be8b3317922fbc38b85030dd618f4a83877701de244c487889b115e1324a22873b237e0eac59e85d909ee295a599cbbf06c65e9a314cbeb177e38fc234837d06c62f7c5f28bd929aa246c99986292c7e2f8a314c3631c7e0df45f28bbf08d22f7ca6a891d107e22bc1bc8bbb0e3e2fac9ff9a4f0a86292427e8113064e210c8df944505fe2eac3708b33054a0d4c3c78791307e4274314866c97d72efc71f846906f20df41b18541290e2f7c5dd8be50e3e1534a6a891d115e20fc5f58be327fe693c52484e509fa15b408983271086510c8df944509460bfc5d585d90dc22ccc34782a506a669943c8909d28d12fae1b18e3f06fa521c5f297a7177f38fc5df8541290e48245f04bbf86fa11a471f899906f20d8c5df8eb10e3e2fac5f68be11806144cd274bed8eca153498794c717c62fb42538bf30cee103ccba4beb97fa4c3c5ff4bbf88d2264c1be84691c7e26641bc8363177e2ef45ec8beb2a46531c48d84a726660f843478be731ca2eb433b897506a246225dfce3f06f20d8c3b2854d2c7e24249a688a1289e1e7c2078bbb0cea55545df44398a96103c45084389c7f0df471f89989df31b84d114eb1978e4c3c5e24e3f86f2261c2348993289e2474457891b26661c7c71f93bd1d62265490485412c7e2632758c91b0bda1d942808469132e4c3c2a195050ada128c5f583ad34b938fe71f892927fe265a71fd44f123a22bc48d93330e3e0f44234959b31ca25d44748929132a261408e85172412531c1a8977f307e14b42a084b92a3268bc066818091d314042ee98d88caf46cc138450b8216136600584d888df014ccc680d288d3142c0c796012c7a0df41b18469023a666ccb8965527fe145c7ed8489095614b40778157030201940188c7d00a60304cb0972501a6042c14c80a307525dfc17282e112ea38fc32b80ad08de21de7628e95046a3ac232bcbef17d64c645f6446f88de195c5f197a717c9195e1d6932b0e723be2237cbe117e214041e083ad081e0f8c43b846e88d3142c0c796012c7a0de41be8469349e150cb0284fd130e2664494898b131a59144c781130eca1c7cc1b44698a16063cb00963d06f20df41b18987133224a44c5898d132e044c2a687650e3e5e9c28280f7132a4a54a6388930956221c44f88a1131e11a4a9d450b93224f1c1cd818b06f20df41b1850b2bea195c5e4934f1789195eba78c0511d2577a285c18b12520de44c3850b07360df41b18657133259ac4cb46579332044c3b2871f107a261438097850cae54d4a12895d054a0c8c9ed53c7ab4e0de41be83632c822f045fd99f717ee3c3c5d797a7278e2fe2b20c37906fa59041b18995269e2f24ade8c07278e0a64ab08b3ca69f1d949a7564186c6))))) (q (q (q (ReplayFast.packedGroup 6 0x32bcc948c01098e345a600c237004e023c2198c00b13b205cb984caf837a2cac01e81fb098e34323e7cdc51afa08dc013808f195e36dc21980ff0f9e02ba657cb4d098e35f42d38207035a62740ec859d004e130465785c50b161864c7e8d0708a235b2c7ec237011e011cbd196c110361eec3e481c5063e01a2c4ec4c7194e114465c4dc5969a1674c4d8dc5098e32be10381d91afa08dc0478caf05c2346465398371a0d32be10381d91afa08dc0478dcb0c425c04410989d194e32bc16d88cd0da232cac4ec237011e60dc6b64dc59afa08dc5a684c7321636b45a68d7d046e131cc858dc505b6343a6e2cb4d313635f426382373216648c65c8b2b004e023c15e8dcb31fa366cb809837085e1b4440d8d6d1b8a20c43e485cb247262741e8806ab24707ec65c590b85c209ac6868ca703f62caac7ed89b046616742d384c11a1e372c16d86211b360894368881b2462231c1d785b707a2193c3084b4d9b9e5cf412e82e105aa09ac5a684c71a152d3627584ed31fa0c440548527075614cc2308213098e34346848d170866341c0f182f7169963f6109971eb1e3130427584df0b620b8cc76c7530e196366c6e85e6b19f130c08258cd8f9620a414358c389d2137c203840908965472c5fc4c3318962be3a7860eacb71adcb2d589d8b421af4308589b8b8a562a9bbc3dd26ed562e26085a12b15621635a98638c4e1a32c1ec6c30ea55f0e022806aaecf0824b8f54b9806e306a58ac7871629525e26084c305ae0ae28eec4c3006247729ebc04b03894cde01784c30132626a8eec1470209469626198a8a337343c0998cb889c3137c27048578b7e5bec42b867aa22b0f6421789670c12273285dc23304723acc2288e609d8f4454763823f21754156c4e9767046e435275ed89d22153a7674e8241048a08dc82a4e9d9d1e3a7411a8ebc9d1f08e41218e8ea3331c2c90798f0a10b09041228d5a9f0b0b34d0f4ddbac1a0e225e5c4331bb52c562d499308d5f0cd45a444778afe160434543b78862377a02fc17b073a47740bd839d070205ec1ce819333da017c0cc851708ee4f8409088bb1f090e2628093d680bf0e740bd81930d5e017c0bd839d06c603041db838928922f4c0cc94d5162a272c5ea94b9123e4bec0b84b1596122c1ca4b93dc876f1abc02f817b2f8a67b42a9839d03325354c3198890a2e0a7c15093470ace2c548cc83b70a5214ac84287a908fa5d8427d9283028a08740d68c190e162f2c8cd8bd2a333146c03e9336a32b273424d89d0a10b13d43d3847e962b60f43a946afa10a017c0bd97c5073a67b413e83630182064c0cc98890a2e0a849a397c3076e1abcc1e96da8d5f46648d286af162a12644a74b15a32a46842ee83ad16294696357894ca3331abc4aa515d9dfe3bec8ca8431233142161ce817b070d3cae1ec8f2a9dff3bfc8d2842f1e093bfe21684331dfd017e1ce99ed02f6017c0cc9889070d3e161c0985f070d3cfe8ae90851e7e0b347c2588180260054067405f82f60e74be292ab0542085402f819923ba0e040c9960b0a2e0c44a3d80e705ae042ac3ad8f5097d618e29a84eb0a4e0e740bd81930332145cc2e87a880bf0e740bd81930332145c1508211042a0a7c95599ed07020e1cb05947b0e5e0c4495a979d00be149c29a985f30bb4f842b3405f8e5e154cbb094930b92017cc2c80cf0132028c13c51dda3ba0e02c24c5410a8653dac1bc621306d60f63938723071160deb879249044943be07381049d9743bc7655819b1d2157243bc8773032417411b904cb033090411d90b8b02f69ecd045807876a559cd1d57f1aaf2549abf2c0f732f55ee60568efaaf6f12bc4bf577b813211e4d3457778d76596abbada0f340d4dde0109376aee70084caa557d805a55f2b8dc01b2e354c7e27f931eaecb0484d3057638a0a6972960c72f25815d2e2cc999eae331c8cc57490b8636242ab33c59b32d959561209942a223130c88856418472668293ac25524e90f0e0c783c287c358b41f04e1d8c4e3872b17c505319d58b616a9926ac0b097cbb14f1984da3c629efc50327bd5626ac498d6abeb154cc4255e7b10224e2af0d83d307544462769110abbf1514c764337866e6332aedd5db2a29570639285cb2db556be0c583a6ab4f03dc53552d1805e4b42abec59f2afa2312abdc59b034d4e969d2962f33cd4e960128431015d03ae16c80eb244539ce12182451ce542860f281e31c694116abd913aa07b12e4bbd84bca05741ec1228e949cfb39f4815993f03c607ac8314e7da07a39f40f781f7214140f681f903d03fa4112815c1db03c24e92812c54506bd123624689e8a03306ec0dc85812c0d0616bcf81849ccf409421990189ccb399c73782c31cc93f962cd96d49fc33f947f0869b0d3e40aa7f0cfe30d2e3f820c2c18502ba08a2aa4ceff234a091c849553b825261027f8d0151fe20d247e85497960e1bac58240c38b06525a004c08d01860022a94c51d03165462a91c3713269541e0d692109fdf140c2a583c11fdd54162a0853ea3df47bcbf854d58a8615b43148517032547be8f798909117139496f446d91162474236547f8e2e044c44f546f898e39c298fc0f7263d3ed61bb871f2e3246e2443c5072a76221c7da54458c0e51faa21c36302dd4f6e96a8312a7a703dc09d53c7a69a51da9dec5df2305) (ReplayFast.packedGroup 6 0x1efe1718cb903f636b23dec5330a4e547491e83f308bd1b4e260862d0b5a162a2bdc5cb0af607ec0ff8db48bfb131c6ee457b8b9615ec65e81fd196915ee0ec80071afa15fc01981bd04a2172c6e381d9000e35f42bf8033037a09440fe8dac835706ac2e58d1503fa34320d5c2bd000e35f40d58811194e07ec68641ab83b213045bf8d05048207cc0f88d15194e669c2e591c919d6344c046859f0356201c3ea80af019215e6316942a877b079c5bb4049809236fa112c2332d4d012602480071afa373c12896a6809309f40038d7d0c6601241788623103202a413d881d0ba239f42db8233057a5bac6a68b4d0ffe4964680921d1ad9012602481d903c607ec0f78d412e1632aa024c0071afa20641ab804905de089413e83bd04325eec8e484a59bfa34742638de4877b20640038d7d04b20d5c02482ef044a18cc13e84c10ba215e42c583bd0b6a14d427587ab0d161a4c36684a52bc10ef631984c10ba2162c29a84eb0bfa1eac3454225844a0e3e2e881d3055b00443484225854a13ac26f82250e9e2cec59c86eb2ac901260038d7d10325bac1a8835704b208cc5bf863304fa0af416c86230092086473e82ad19de35046ad8d590d4a5afa156c4eb09da0c446be86330c461b84b758b4d0ffe201c4049259105a1f5445682ad011a02bc1c783bd1ad22ddc6d043bd88460bdc6b884331ade1a442d7800d07790e3e5a58b53071e1d7cab1936a855b13ac276831119e632846788cfb19f20bdc91b859b0d4a16f45a9857b0bca68fc21596d08093001c6be86330c460b6440c96eb04b208cc5bf82bd098217442c586910b1a16bc008808b03a6075c0ec82f30fa62d343ff882d009233cc6758cfb19f233dc06f86a508660ab42bd96d080932d3440387d509d613b41878d7d0c6613042c585af015e0edc06480490f7a3672064cd170866344a024cb4d100e1f5405787ff105a1f641b182f30cea037c15686d30f7e0d34026804910a2214c44692fb251e05bc06447d396fe34146ad8d471ab2354c06f86a5086602bc3e987d710621f04156857b0c8d206600396a71af9188e2609592844b130426184eb09da0d8c18982ba800f36fc40c80071b9e0b546b18237011e0af426084c3169a07bc3ff880124b2205c41282250aee188c31282bb05e6071c143838f0696214c4518ca30af23292660c35112e92e4e3e781aa96ff00940118d0491ef07f46a443b7885e0eda417c303278520660038da88f9f62743ff47bd884610bc2198da31b3e16a43c386b329ed18666de84c71b6115e626084c3300515d62dc81fd0e7249c2003cd1d000e009411b808f057a037c3de85792e02206c40f88031062068c0d581d903e6076c2ba82ad0f7e0bcc0218d6b2e6a36d22bcc7bd000e18641a482a509d613b43e78dad1b5e34b467a83110af11f3e3e781db1ad51f3e11b82bd103235aa30cc7bd069236bc3de80df000e0af42998dbb105e18646d68d2d0f9e33d2417c5d103b207c496a8cb48c3303042e88025046e023cb6f87ff1002205c4168825044a0a2c30c857b0d2a1ecc156868d00860bccc2647bd81be001c012819f054a08dc04782bd098213ac26f81ef169a0ba417787ff100e200492c8817105a1f5441297010f7a5cc411286190af61ecc156804305e64f0c6f985a90f0e1c1c2c585cb0ea52076260958c8f9f0e6c0bd852709be61740cc47bd811e08dcb809731044a15dc47b8d731ae216a43c38237011e02bc14584232dd9001e6b18dbf0f9e001c27684df1bf6174440881550f79204610292d48f7b08dc3de881102663472408c0f7194d1ef651981ad143e07ec662457987364ac2003cdbf054a13ac27683110f9e0af46bb81e305ee20bc2bc88110f7a661c00380df038a345c406924701fd2046408881d11ee15dcbd14579905e0bdc11b822304fa02a415e857905c609dc5bf457985ee346c6fa80df01fe206c41887bb055a15e447b482f85ee0a9411b82bd098216b45c98cc10c4e162c2db88f7101a20bc92397a30af60ab406f8d0f05c6346a660cdcb05c637e25c9c6e105da09ac5c9989b2e7a3464cd98cc1026628da5c9c6e109d6137c3a88b930e7237c23e7cdbf046e023cb80881b0f761f3c6bb8c0183c60bdc5bac5bf038d23de0f188f68f9f023c11b9701103e19d468587cf036e35d42e58dcf05c609ac1ab8b75011e08dcb8088210f82207c40d8621180237bc6f5951d0b2e1a6c9654b7589be13ac3a8867504fa07f434f8dfd0d8e2dd26bac08f04465d1c1358d0f0046037c3df804303a51f3e685808f046e5c0440f881b0c42088c595922d03fa07ec600973d197232ec17187cf1985300604782bd1a2a371c6ee802301be0b8c6008dee9a1706b411b897498031b44418859d0f7e231c2db9238969b00940f781a2919b35b46ba82e31a811f3e2d387cf119a08440d68dc508a23622466c7cf169a1b846be85a709d6137c6008233037a00f46e288cd0b8a1ae4c5748cd8466167426385a7037a00f46538d0d1a32343c31082d51a161b44ac08d07008e0bdc0f488cd102a07126e2c4c71a1130065a687cf180263f42638dc4b1fb0b846e74dc59a1209746874c018b4e06f4595803d195e131c6868d0903d2560468347cf969a169c13e8dc50f9e3004c7e81bd007a32bac7ec0a9325232be2638ca6980302a46be823704fa)) (q (ReplayFast.packedGroup 6 0x29f44d74cabb1ca58fc71f4a7d9956136c3d292ee94b7022453e8a5b0aea572c6754a7d91ee022453e8cef150633c627f948299df022453e95b9179d2a060e6831294fb15d447b8a7d275a1fc448a8eb094fb15d429585150ace1d9c1ad88f701121d5c08380fd11f650b46888a7d0fce478c25388a114fe103c5404ceb998602245e795b9148d3316661876d05e60ad43b3835b26e5330e0448ba8997f0034a6e45758ece0d6c0448c190ae932f6980977897372e6cc6b4cbb8be2074a657d75526da5de2655c76d0ece68a415a4ca5874a0e9c149835e99471db43b395d7105a1c3a650c37b0e5e522a600c37b0e5e14f4094948b031265848f04bcb866603e43788f7c903b20749da4b7989ce2074a0b48f78ece23dc0448b7917aa1d9c295997117f123debc788f6978f041c7c34b798ece2de452a4b9baeca5e0497783a701ce2dfeb86814e96f32dfc3b38b7917f12dfe47b8b7f0ece1414a16936f0fd61b849cc95d72b5626ea5bfc7670a0a4fc44ff4b79ab7223da5a6c00f010523de3b38bb4919b0bdc85648bf864214248ba485da6b2298a044c0891309214eade8bae90a3065c8084831b4022caa416c7230a2a5e7440ec5a30ea520668a5915f0fa70b047c347bf8eda1c8c3b3975526da5b6a086c165021a672a369c6ed228d15e62d5845b0cdd15d6385918a81130224a1687f1122a566a0d1c03d298502262ba81a30ece0e341ad8ad906ce15e43b38ad906ce02248ac83152fea2f1a044c76715b20d9c1c6876d0ede1e8c1c086d31806136ca908a550ea60cac07a84fd01111b4e196915e8c330afc84345798f4a45e22bac767071a0d6c3b3885d1675068e1c685750af215640d1819c8bff16b48ff41a38ede068c1bf853d0252062474b872f0ece0e341ad876d0da60c4c18781cd23c260a400a800f0b1617242ff951f1022082430c45ff8e163cfc0d882030bfe2e12369c72f0eda1d9c29a855506260c3c02e81d323c260a42bf92db001e06fc28e95691e7d1866139904f170917262d685a91e7d15e60d185750ece0e341ad85c90af117fe11980b52c4e16b48cc45fdb14e19ba2e4c37f0a7a04a40c4876d0ede1d9c74b8bf9031a295419580f50b2260a47b94591abd6452a2bcc1a306fe15d43b3838d06b62fe40c68a55065645620d1c7670af20c543b682b5071a0d6c0d145798ece2f1a2bac76730fd136e3b6876f0a6a1554090851d289217fc73a95210b92698a1dbc4c3343909661b784da83571a6cc7f41a3854e44f2064c1072979008e1db8bcb1bcd001e6e780071afa008c024c2592579008e2c88049057a008c0648b7f0aea15e40d188090f8237dc2fe8ded0b3609f415e8df11bf659cc30d81ab07a25b446f284233075164615e802301922dfc2ba85790346202445687c10092001c6be8b2b04b20d442c885fd9bf637dc2cd869b0c3606ac3238de5084610c42d2999d1bd1164629a84eb0f5209f43638df11bf637dc2ca85b90d3e22fc9388b5b2f522de22bcc0c91ac515d606482411ac512961228dc88193373c06484a505c613ac0038d7d04a201242748575245a1f5c2d686d3037a49142eb457581920b8c26080071afa651c12884a50046012415e85791bd6345c6f98da31bea36dc06f86d10b2215d446788d724b220b43e59987246e0bcc6b8927b040a33ec65f81332e3515e60038d7d04a24af2064c4a5000e35f41288049015214cc293863b048a0324a8e923d08be37b4bdb40c9848a18ec25282e30982001c6be994704a2008c02480a90a66149c23080c90af210cc3e98de11bba36746f18db10c3616e42c786d10e72533a2bccb2b09be13ac3a8819f173618642bc8df91bde378c6d3869b0c3616e42c794e30c8e0f7446d8cc324b2081460088cc8af31ce42fe40c98152149c299846109be13ac3a88d150192346c6868739173512960118049000e35f40548533098213b429384df094a1ef42308dcf04a2651c171973d02aa20741228b2b040e15e468c8ca71a26032434d861b0f7e20622bcc4eb09da0c444188cbb1b3a36c42bc8d6e906310cc51c84c70c3204cc661481d81521ef43ebcd171bbe131c6fa47d388661a6c6f047bf8036236c47092590faa62c40578d07011a081c2e5925b19d515ee0de800d106515e609982f7146d12960038d7d04aa18b42d384c11b9e0b8c419800d037a17dc217d23d0949008e01181db03c6352401181e703ca078c0038d7d196a36b4128973d1b69008e0118d7683571a6c30d84330c8d008e0ec8049000e35f415e81ab004615ec3df87d3334e172c2bc9085085e07bc0f88cb5239236dc91487d7100e33f46f087d5011a10cc05747d7a3920af42cd92290d36186c40487c10c8e10cc6d8442f8b9615e484281d9334e357c67787d711c2356c34d861b085e354c8e48cab03f63522217c42f103316643234579898215e23ebc08d004613043ea87d71aa610bc26380af1ac242142d4862d0b1510be211842f086635546ad86bd0c5a096496647d78fb61f5404684c123921694655858b008a18b4063908508ce02bc6aa842333391f4e2bd87d303de07cc6da47d391ee35623dfc57b0f7e172c6a681f31b8d1efe2bd81d925aa35340f88cb88af715ec40880071afa07643df87d31972330c128922d195e32ea3e9c7bf000e35f40d581d903f636b4128922d0c31) (q (ReplayFast.packedGroup 6 0x98c8084a198f26151405b48f7a98e15bc289860c90a7399c74247bfa1e63bf411d909085ab17142d386270d6238742c5868b0d1a19b423d854508b64e6c37e935305aa3e6a344c5ad04d611422bac2392c8257ec145424f8aea093c67888f68aeb15d4083824f11ee1a2467c95010ece293c6518cc28d1315d412780890d121efc52795031946471450c47bf9a32093a344c575020e093c0448d19149e1db415a87672a061efc50680fd17fa14ac90485b587365652127c089049e540c5d795bb0aea24aa2c8ca6327ce309a127c575049e2b2c52183633231093e2c8824f0aea02242da88f70aea290c9f38bb28b6b328c0ca83a68b2316d42c885750d120654aca8bb320e2459a344c0890ece32922c8c5910b6b5b245d345918aea16448b3424f81121db43b3824f06be0e7c1cc824b0526049415a96b08767672484682bf229d093e044824f06c60e7413e83b28b23290c5968323174d0ececbf8088849f02243b6868910a60ecc1278591024b1db4397812531ae17440e9801302563c7a1d9c3b3202115e6c3e936a8767214c34485790aea1db40ca8c0104be56541d985b50be33cfcc1496148b6b1d9c38543b3a30e15d40ca959511ee02a40b387eb112e0ecc3b385390a5617c4532870b0c7a29dc8f186150b6a13f42b2845907565d8cafc84c88b6b1db43b7852b0ace112c2da96770b161744d004c0190a615e42ba81950d120ecc47b876f0ece14e42959595180217c453291870c7a29dc23091e324ae09e41188011001a0eec2bf81d334013006083870b2ae129de61093e714bd299664d8a6490a71a241d9829c8d131a241d280888d131a2404482930af225d40448575032a1d9c14983b30ede532c370822b11ee1db44298ca30e15214e15a91490c7e2f0c3be8ad48d131dbc044829304561db43448591856a1642344c0890af21a242ba81950ede0a4c11583b30eda1d9c397812531ae0734101868d10a60c3c27393470cde02ec51ad04b12e9214e1d980890ece14e429591e1002a003c05a958312ea412c2d59a550cdd1a263b78089052608ac2ba876d0d121cbc09282090406664c8f09829002a003c79f80b51cfe389c7939003196204cc51a46898ede0224149822b0eda0ad4cc9457981120df41d9876f0ece14f429c852b16f2214c3978ca1201204a48f08c011d0e06240098015001e1a24ac4847903a63a5c149820312ea02d42bc904a90a715d408380892a060df41d988f70eda0ad453b876d056a0df43b787670a7a14e429599a910a650bca0b874d0a3206242e28e970d1a11e46a09149198a585468d89a69a8317142d08e1d0526184268dc5390a5618ec31f863d12ea0a4c30885a508b22eb2429c2b50dc2214c38785af031215fc2d485b11d2e1a348a4847908b265a4532863d26de297a532d36f14c933162d3858a94ef33141498a76998b1db415a837d0ede08ac2c8c59122f129de6628bb322f2457c8a582f52d3e56e453b4cc5998a45e48af914b05ea296419d8b3e998b42048af4b7981121d9c1af839f049602241be876d02460ae4b58485389f21c2c5bc870e876733142ba885314a60ecc68cd50111ed214e8e283b381120ecc662950310a623da688c76d0ede4d9cb3b4cc581120ecc66295030aea23dca808cf1149d33162ba8cc51485342eaad800b2ce933163b68cc49a0b181cc004cfd8fce134cd254cfb9416545452c4ceb869a32ee05499ba87670ecc2ba88f7020e32ec6758cf92a02282267cd50119ef4cf45224cf5805a5032675cceb14866464679c371174d33ae3b68a0b198b4c04b15874c99771d9c3858cbb198a2b745058ae9064e1bac07b8f7c998b24ac9f395b7182132ee3b682b50ece1c2ca8091c514ee0a9c07e86f51edd1efe3859a110f7e2864510cf0f14191efe07a8f6f1efa0cccb5043b38112635c340837b0e5e1db43b393670f7e139c095881d0e160ecc65d45f196924f9c51043b38112635c3b6936706f615d43b382992b4617c41af865903621b342da82212bc20ecc1fa80809977074c09247bf8f7e32ec2ba88f70ece041c661c70b0dea03f47cb4cbb8f7e23dc2958cbb279e214e4298bb2997b298cade8a66997702241bd872f0eda3c7c397808906f61db409298d726ce1a042ba87670026003c0e98cbb0532568ca8781b106bd1efe04498d70eda1a041bd872f0aea1d9caf499e526024784092874d0026003c22e81d30532543a2bacceb130a15d43df853d01124c6447b8cf3197a242c6628ad6997b33cc29e93190eda32f46614cf38eae4cec9fb8cc5178933ae04487bf0ece14d42aa872f06f60484c6b97811d162e6cbb292ef0d021a1400980e71976074c14c95a330da0d7c7e781b1029a08822bac57501fa02243df852b32e233140b287eb112e50645fb473d8e7a4daa662c76d1979330eb1a8af6995f41fc160907294fb126c8f6963e8aeb15d404447bf91ee022453e8cf10f7e331253eccaf0a7a4c643df8cc50ece14d453e849d092a26a44a3899f13464d8428d83c52ec2266a657c76d0ece32bc6618cc58a5665c44f99791175d330e3b38561116e4ccc9b5940319e22eca53ecc9b28e233c46154a5b96364cf462545758a5665c45d7408999d6330c2ba8a5b11ee02246628a7d19e230e2675ccc30aea296c47b808919d533be3f3942c99d714ac09f894b267a) (ReplayFast.packedGroup 6 0x4941cc8293165a37a459c93a1256a378259ccb391bd33fd47f582bf05860b048078fa305ce3c9a6f3c2e717561d326f2c58724f937867fa8fa305963c9a6efc96d0937126c4b34ddd83a2074c397991a967b3e9c7fd82bf1fd92ce659c99a52446003c4054b39807a60a42c181be824b0a4c13e8233074a09741aa8b3d16722de459681252df23772092c125274d3776ce4908d07660b341659193256a3e2a59cc3a5071a4b2459c8b3b165e0c6c3769a3c967b0e941aa829304662cf480b4dcb812a2cea5bcc1230252061ca9d8f2324b52cf61d2838d25922cec59e8b2f3242540450f4b3d86e60dc459e8ab116f2503a6e2c24f301936f65978373167936ee1ee90309b5f0c24296813e9b4f1c8c12787aa9aeb199c2a298f49ae735cc0fa81fb20c535ce88481f120f1203e2cb880e84b30dbca5b87190e3a1d642a693130ff60964d2287f5266621f4c7f861d0b2e0914215880e9ae36764a274b6fa61222a607795dc8b77062c08e99532959025604a8ab0855758fc24d954a812b2cbc6b88d7316de013638b83710ebe04642a785030dd652049b58fbb2aca03ec078890912260aac90d884d2f12227c44d8173069a189404a804d0b7613242c988a89ae756445974d71965e35c46b99591272a2dca6b9d7550dc2576a6b8c3713232287a23fc371237a1fd442799cb054a4ccc97580ef27964daa0acc47f090219d406081590f4135be15a98330db650d2285d9610a1535ae01e810b05c20ea26b4c1191ed13586b52814e8ebb1d74a97877a9abf1c9ca1a4d5b82aa053c08e81989ab314549a34d539d3a4194860823b1d9921861ca885910c24d349c2965c9a933f3c188486b8b32009c4358648872350e41c84d479db241cc11d90ce9a830afc161909a9a370e643c24d19820e43bc1754cf987361e12661da6f2b65329612393a4917f0d9445f4ca39946329488182bf20cd329616682c320b5328e886905d058e43f2650c5190e4652725fec6f126412f9e27591fb272d2d1ea90874c94ef12aca634a65831a5d7a518c0fd285a28668f8929491ef1474a28445380a611e4229480b85ba5faa334c6972e55009e2cc8027075d151e34b94e288a7028c0694447945e28b4bcd8a30888311e425c443d8b2a07e40d343eb8afe5ce20bfc08f03be08ecc1b417d8df21b7a050c01b1015016e25c903d088e10f4270405580be171435c805508f268d4901868d01aa15540be817f1a7a0fb48fd84b90a8212f202ac6b90b8a01542d280a1013200ec02d83eb0d1a1a2c2a987a7088213042c544418b4a420a1f5c05533ee1ae41f5853702fa1104343838687d7017c02a85a50142114c318862f09c215a435c99f70542085404c805b02ae162414f826304ce00ecb0283ab016e151c2618017020a0eec1f5860b0e1a3cfc3c78baf176647d45da4547a7e61102229c4532d0d0fae35c805f01320a8414f805b04ce098c1f5868f019a0e1a1f5d70700761e943d38a193346182cd1383eb319e541a26ccb351782293c18e8f0a88fb2f3c23dcad3175e5d645e042d580323a247e8823b1f550286cfb80550d72017c13e82a1014234f416a84418b4a1a3c90180d50aaa05fc1f584d907750b5669e847b08fa0b54220860b0cd2151c429c7270705151e1b185468cd311f41b187a70a8f151c0bf94172f8a54f22a3c55309f613f4814955f235911062a3845f0881151e1d58547132a47d44cb45478a8a1106652902885ab16942e288f681431ae402a85c5310a11ecac585c50c4e1a2c3d387a52dea169416a817f00b65f14050853f08822d1ca7b42d58b4a0fac1dd98712f8a05f4220405580aa299435c85470b8a1ae4334868b05aa330c5328a7708fa017c429826317fa02c45f3837b3102160c2d1975321563006b0a898497fb0a840ec821523be2ff202dc05b24e52ff61198bfc8cd30b546618a6514ee11f435c85c500be1604334885304662f9c15081d9042a477c5fed0291802328a5f3c0b10526611c5f3861090a70a7c650829c8cd3015453286b90a8f118c652805f10a50b5602a8cc314ca156453b847d0aa61ae42e2805f2c0a169c108846305420a7430880b10a322f9cbe28bab301e610cbd098610142151c5c691fb09d65eb4173874e80ab0154b02826105a901562e286b90c4e1a2c3d385a1198629dc23e855300be19a41508611073202c41bd851917ce5f14a17980f2b16162c9b89a33130a1b5c02a966c8cd31ae46618a6514ee11ec02f81d9042a33e414f823304ce2ff43348ca320512ff68ef8bfd17d240a267cccc3042a477c2e286b90c4e1a2c3d285a107320a4c6a08e010a8a4bf43c84cc58b4e08443074cc380be40a466180b114ca4aac35c805f194a33142319605308e3284c5a895c998b1ae45328ca5198629dc23d85c533220a4c70e8ca117f9330e53286b900be0a8414f81d9042208541199029194a108c651485390a62632652c99309362632651ce2f20423ebc1ec957c99430264058829325512fa66008bd997d212745ec4c01892e262a532d9f714c92ff62a2845a8cd3108c8ae86270cd1299635c85c500be29945fe85a111ef23dc4c84bfd88c645744c64a658d72299414f4a778d72171402f868d0b0223dc4c886b914ee0a7c05880d497cf14642014a778b8a1ae4c42805f14ca118c8ae8be917ce12548144a6580be)))) (q (q (ReplayFast.packedGroup 6 0xd5465796ab1b5641cc8a290cf059a455c3c38db91b521e043e78ed9006e67f23e7c08f0f9e679a66bc35506a608a411580150b120ae46ae8cd712e935761a9878921fe2eea66bc39f06aa4af4114809d002a0d4c115858905723344052800d326e489c3c68cd7183614fa668cd5d1af2334266bc39f1aa2335c8428d5d0a7d335e1cf8cd71cbd37ce12196192fee565a657cf71195e3d126dcd1711b4b0afc8aa4d8384863b5c15f8ede9af335e41218da5057e36e26bccd87057e360a6aed7411af235741228d449af30afc1238da49ae72b245ca82a72d39353e03e860b0441335e1cf8b2d1d3a399cb0c82431d2a0b047494cc9873e0d541a9878b0f0e1e0c5dd83b71ae6090411a8cd704b633248eb4cd79e9a0b347aa4cad873e0d5486a8def1ac635948484843873e41741aa835320e25a3c6a88f3924460b3c833422f99f20d4c11789ad045e33e4421897296f714745aac6e12769210e421835512ea03f40d08f449087210c117839f19f20e6c1aa835319ae2d545bd8107028e41c46a7898303420a0412286e520f6196c4fe4b7b81c6039c261801303de0cc40f181fb020e051c0a48cad1c6235e4c254b5599ae038c073822f19f20e6c1a98107238a50b40c58b7b0fce2afccf2921b16a9335e1a9908b108608bc67c835519ae02a44b989830dca0684140824513fa196c6f981fb20f5335e1a9908b108608bc67c8cd712e6353e6a78e9503e2382a6a7c1ef03f6380a66bc3532d1d210e117839f19f20d544218cd71a9e25ca6b9cf5b059a3d8a6a8cd511ae63d6c16290fc9ae70b2c15f8f589aa34174b278f389a9f0d541cf8d5106a640940d08d4520ba350c6a78f39059e593c83380eb24461e043c3853f002a003c8329227016a412411f8b2c9a9f0e7c1aa8d51034241741a98d4f028e050471982011ae637f46518e8530521b74a0a80c29bfb0e7c0d0905d062e0cc467c839b256a26f46bcd9e51401354659590692d76443c6fe92b52101353e0d0810701fa3ce266bc0bb165a1b944c14b2d9d223b1415f82cd05963b0c76792b51cc5210e117835319f22eda117c39f045e41a458d8353165a0d4c1aa839b163608bc5be828119ae0dd483b81fd03c607ec84490431c72015c421802f134e020c05d80b5013e0fe4aef4843873635446a7839f06aa3a6442190911fd5335e1a98b1b045e251c0c58107125603dc7a2422f86aa25d458d835312be08bc66b825b0f061e2c1aa8e4703de08d40f88d791afa50847214e47845e335c1cf8d990f0e0e7c6c68e178f160d4ca5c90c09b1b49ac8224cd7845e1e0c3c5839f06aa363466b887703de37c6862823b1da1335e66b8dd59b2e36648eb4cd783de090466b8cd523ad363658d835312bd08be58d839f06a63e9c117895f03de44dc6c5c2471da108be1cf8b1b1b163e9c1a99109165a07d46c6839f06aa0d4c05d94110ed21dac11797b11baa02d400a82b922860d248624dd5806e00bc01d8e17098e39226c6c39f07360d546c694111baa02ec7644dd59fd6091c88d4d8d873e0e6c1aa876b1b1a09046ea8df1013a48026c6d11b048e08f4764822f2179362e58d839f07360d541a987890f02440c89e8d8d12be07bc0fa8d8b2236391c12394211d914526bb887e69d9337c4764513d86a60dd44a3818b2c5624aa884c1ef16593e6688d823d217937561218f989b1b37541218d8ca2070e7c7d350ff801a5a5a879c09d25a543a63c6839f06aa1e0c8eb90c12c6543567509069046e4162860c78306aa5af285cc35321821e3485c8cd704b635e2860d4b919a942e61cf835523ae5af443b50918f161e0c8eb508b828e420e0188102a1030b340f7913a9b0b09146c24e11876e384283cd22320e3005400780b49f4f3e9c8875063848a41ea7fec2d11eb608d47a64e6f85963d8c1208243046a39bc7c8825b1ea93feec998fed9fda0b341678f449fdb3dfc168907e9fd70904122908a9f6f523ca8a4ecd9d9a441a7d4c39f20d13e9e8b8824320fd3dbe7b7908b1f3308d48744f6f847259c279bc5b10c053c7e96182289e1758847a84ecda23a0b0c87f4eb1ad76436411a8239046e41fc8b896131dc53a5e10393109d1700cc0dc4e859abe35ba298c2b505661624b3445258a4a14c43c64e67a4460054114419f833e435416582bf1bf24ad48a14e3b9c4e0b2c7a4823d1ec1389ebb590b89c2303ac29f4df99ea63d241218f369a3f00eccd14b1b8eca15341cd83531bf24ffc0c580fd2c9605948e287e725ea5dc445088b7081a46ec5798b1b02421c9ccf29435076e1e243c092b501d6347c29f4dfd9eca5aec16582cf20d2488489d4df986aa25d41a981070eca15341cf839b01fa592c68e8f8b1efe3d9468f8165238a0dd43f387eb1bfa213445088971bf21034b078f972c5e1e243c08aa1142a29d429f812901d667926fec1070eca063c07e8f7f1eca05943f387eb109a225c6fc962f141137e616682c31e8a0d3c11b82391ce2584c7c948858c8222126f9cdf3048609147014df39c7609047084df19de6090c74c4def84fa5acc12182411e0937b62bf94da9bd740dc1cf91369bd3369c1a883a49bc30decbb2488b91163e647db488b91163ff40ee8fa8911707840f58fa08827222ca2b4125882604926eec30b0ba2377259cc5353259035602980d501a60574184998a824b) (q (ReplayFast.packedGroup 6 0x5e843a683a306261464cd89a829f4f52946d34183830613e4c1e83a691df063428b955711de00c4bca4f9d8ebe62927ccc5430ad93e261a896569f0b1d6499593449147228c48993ec82a3145c0c6811d02a107e6729908703f2460a7baceef230e08fc8734a2f945e1aba7b7d2fd294d288e7b7832b062a288a7b7cb4b063228927afc31d06523d7a7b5ce3d1cf93d9e13a86b11cf93d8e18e8f5f866a2962517c33706560ca45174a67a14207c481f46af866e299c3578c169eb702f4b474e9f9d3e3a4c1218f849d3f0afc1618e9e9a8335048a29073059a455a749ce9320b609148374f599c7a2caa3e9c7d322953d567d78ff330664dfc81d82d11e6935066a0907f058e45ca7a8cf0305923b5a5bbd26d16ed3d3602385bd2cc53d2e27184e50bad3d1e88c8e919d22439a725da31104538f671e8e4b2e663d1c88781db21513d1e0ee955c9c7b41fc83481fb03c638f4b9990469e832cac728ce4b20fe41a40fd8e3c9c973d0472881ef1c953d060fa957e9e73031c785c7db105115ce2b9867a9deb439cc2d91189dab027412d8ecfa4021e4a513ca271456221c5144ecdaf7e29c2764d60703793b1e088962f11260e8c90d944294bb299c3028a5c9d7f4af4c9b87929d7b1b242e286cc9d670f9c94d904e9d5b5fa45694e9d8a96615a74cc7012bc93a5e88b8eed046e4392748c2371ddd3a167638e851d2208dc7754e91a1c63a1612282391d6502f600a800f01792b0656081709cf30b3c7d64e73b02e2cac7f48fc31ce6079c98890309ce763247f44e6fa18a090c87c4e6da0b235ec8344e27a3e25a32117c22f1c4d39ae28e8fb925fa61cca1a4e678296306c8cf4e63845208ac00880150b0a16240e982b9061539269ff8a429c8f004c005810a9c8714749da812125fe4ad4cf24e3b813a005a71cd0fd20d6090c8a04e3380323ffa713ce2720b938c6c20831301ce5502596cf6f1659385e87f995c9c07006470b8e031fc5385e00c8fd09c0708d47d54d95a53635e66bc8e731f5609047444d799f3a62e473c4d7381620e9a67cc02f1cee663a5d3ce9d174d2c6e114979f014a060236fc0b10b7511460839642833f0d4c58d818b033e251c1a98cf9033e26b48ec86de833f2c6c0c586df05e60d541a9819f0ce633e41cd84512c9635ca228c4511636062c36f8cf91af20dc44ad4d7986e61b7a58dc6df1af20dcc58d8353020e0e6c6ca80f71ee9365658d8353020e1b7c1798355033e19cc1cd8d9501ee380a705c0332e7a587c3a64e039ed60bdc7a34d9596360d4c1cd81071b2a04cc7c54d9586a60d540cf8e030736395258dcb1b06a624aa58dcb1b1af333e436f82f306a60d544d680fd020e067c33982a71ece0c6452b46df9afe0d541a9819f19f236546bc867301fa4714a168c530fd6225c36f86e126de583c53d93ff189d1b7e3a693110b4e182c2fa946918864a5462386df282135e68e2835306aa0e6c0cf8d7919f23012701c033040a06e26fec245216d37e66fc8f4d21ae0b248634df99bf23d5416090cc9bf30b3c1618f4a9be33d241228e609b33430c75f824521ed36361678ee29b0f361c11b823f1ec1361e73182391cd911460cf839f07360d541a98dd508a237c46c38d8d1b32459c70182c11e6e3b52228cdd5073e0e6c91084511c06382c6fc8dfc9c17382c8b34e039baa459c7018e0ba1d60b3c7a84e039bf23662228c4510b0660a26fec237047e3d7c344911a9bf337e411b9107059e44726fcd167059e447477a82392c26463a6f8d16721920b0c1608f0b21d5375611582290b02470a6dcc333132936ae1ba89449b53415475e4d8dac421a2476682391b1936667af8e6b0472584c7c44d95963635fa6c6d14d22ca0b0c8c74d87846e08fc7668787223535fe1a989849af335e474b830b244221da6bcc7270e9a1d4c91084e733c932b61ba991890ef1c9ca0b8312833f0d541a9819f10ee2df236fc65123964e5c36f487790ee0d546568d791af64a6c87c824320b135ee11a8239213135e665688770f161e1c6bc82351aca426c6b190c11e8a49ac263908e9af30d5495e87870f1635f46bf90fb21823d5c9358d5d898e43c2656c87706aa37bc65692bd1aa708d41208ec099af37c48344877873e365c43b4cc98c4e1ac495b4877999221dc3c3878b073e366483490c504763b448608d8c999321dc3c1878b073e0d546ea4877873e44dc1cf88771b163ea25d3cd53174e091cd054ba79d2208f47564b8786e62e9a43bc877073e41a4862823d1bd52cb67cc906090ef0d5494d47cf8cb602ea117d76d1ab9067e1aa819f19f22c6c5c3419f99ae0e7c0cf87cf045e2cb443b8d8720ba385c7fe4b2d845e1f3c1cf82cd20d108be3e7819f0f061e1c3c58353045e0edc1cf910d20ce36548748e6e8f9f067c3c38cd7073e1f3c11a8b2d21ae35ec7378e172c492cb63e78241046a067c3c187870f160b4416690b919911f3e0cf87870f9e3fec6b28e168f9f335c1cf90d4833f0d4c1178cd7073e0d543e78e9d033e35744218b2d059e41e482b4d5da09a08e483d4b2d9bf208e47a0484381ce5a3a0cfc2352eda090c166819f21ed1f3e1178cd7073e1f3cbb68e3b059a4ad482b47cf99ae0e7c8329049047e210c596422f845e335c1cf839b195e5aac8a18da91b56351c3c590c0845f335c11781d90736) (ReplayFast.packedGroup 6 0x23fc04495250cfa1a143918555010a4d44b6d94350a3a048473586231a910216391838d01125494340867d0d0a369cc8f85552c165b6c35c86b10bf24d44a1a851d1cd6188c042835b09f60fb415683ce888f004c08d957687db09ccc278276810b0d840dd80851eb24b741f3408584e6413c7ac4071855602141f6885d2b96369c1b18bed0c2e1454bce952d0dc2176467e8a5d14c201c452f43ed871a2174ae580892a4a1a0433e86751b4e2fb430b85150e4615547e9902f2f3a20b4a9684470d721adcbcd94c732620fb40bc835b010e13ec1e7800b002206fc05b82312cae3a147a043ed9416283c50983ed1421217628a9478888f1af43588e1f298902161558447010a041c6d38363071a05ac0cb96430112549434286750e464d4452180fd19fa3c9479386e106520d6ca9a98ad144e28b2042c2ab088e369c042837f071a065c391935108a228545058a0f19e228c450d9915142102162238085055513665318a8b14622a4a042c4d9010a1b8439193512c36369c1b19369071a0d6c42e8887145633c418a8a7894576434534488794c60c5453a485d820e3dcc07e885c810b0e34044952509b21d342fc98d5056654d4b9f86b90e464d4433e86850cea369c1b19159285262b41ac8a4f144e3d7c0098015001e08c40df80851ece38d40548a670721136607b872326a2586ca1b872326a20e3404495250e9a54d42fc86b10d6e4564c5683b509b20cac7b1831f167d136607b810709b23dec7bc8f77085a2ef47d98bac888f0aac223888705621c04370936f149e5f7c52a4887871a05ac0cb90168bdf417453a44478556111c44382b10dc21c0451442b18e9a17bc2fc930127160ac2514c4db26de2854c868a1a910f0e341c094a4888f0aac223837f1f4d111e155910705561c04650961b2a4e5e14b538675329241243b994290e9a54d42fc99ff33de1ac44ba98d5248208bc8b28447145229cc537888714e128a618e8a2b23de28a2223c447063a29d28b2c31f066a2cba883d1650dc21c0c37d936722e6441c49e5173aa4a1d5c39193512c364dbc49b93350abd459639193510e9a54d48acc5f92c3666fc73d98d506c60a948ac8a551e1a2d4ca328c40a1ef43dc551515989b2157c45a884d3395417618e8a2c89b713fc2828a14827704ec50d42ab8556264a1f6c0fd34b50aae82e82ab09b6369c1b1838d07da45641c08d5f0dc233f44c2515987da251267ed42d19fa50c287ec9ab2eb226ea3bcc58721f9136e1f69757132e20b4bce86e10e4614743a989450ef239ec1b1915909b654928acc6fb0dc21714abc937119ba189ca00827d05060a144ba895d0af206b405482748ef30e341c09a0f0f561ebc29587570ede17142b387790d1a242423a921b30f222ea1f6c51d0e46155408e9255333604fc29384fb07da53c2155c2ab132543c69c595248557264482e82ab09fe157c45b92f5116a486c1c690f1208e2512878c987237a2512155c991055613fc2af88c110c643c4a54836306fe261cce38984a2af266c67889baa1e326146788996855741744c884ff0abe22d442688b725ea4ccc46088632eae0aac4cb898706fe4bbc152834e855743c44cb82830555453699990e29c7f4ccc71f436586ca43a44fa513d850a25aa29bc537030144762968180a23732ac57251179abe1b84655c1652dba4c321a7ccab0ebe0d3a874c75f072a216442d884d25ea4ccc874510d812a2dc2881c0951579417682e91031251442628a952ca2070e3407b91090326440a884d10906fe5652884d59506c6141407b80cd130d441e78689baa0bb417449450f186ca0e5282ed5bb20ba43c280bc381341e405a878da6715a541761c6819d20ba43c2881cf35020e4044172979ca1fb16243464e3f86ca438a155c2ab06ca38fc3af834ca1e356ec87850f79e1a3132878cf0d178143ae3af836521d332ac1a647e586ce05948a3810d0fce4bd490d885b26620e4c1ca8115050a490a09dcf0d15f1033618f87e50275032e06580cd002d438ece599c502c9435ec4892e7237943362118c7ca193064caff50c783220e92861c51d0e02502a860c607035a600285ec1ad177e5a0c139411f823e055a743c35530252e6e0c5837925020e9c14c8b7887870f0c6d74b7f82421cbc1bd8e8725de5fd45cd83a716fe0e9285cc00b34ad42de253856ea1430a5c6e283512fb1422639191c72ea1420624184ba9f7714a429c87909d7b556ca994d1f8dda3eea349cebd0d92347c20b8692a0f70de41d0507986f20e8a68fc6cd08b2347c22f4d119a225e2a83bc90931c541ce88c839d22f141bec9b9524a0d7457c7c387d3059e488c8c550678ebe606265dc63b19751dae090876aa0c314743a881551f820c4a82ed50d0a7a4b5a3b5d04d0a8a14743938e6b1f7254e4a1a876b08324d2c708905b86223f0c00981d29a9368a46a4469388321a4a82bc01927252dfe16b8b7ea0ab0d548084f43a892181c28e8fb91e85245e45a934d0eca0da43ce8713122d1e5e3cb82eca09b15149bd87011201412638098aca08f15640b58165120b06644825043849e549281fc53d0f553ffe1bd851d2b32369a7e1c51d1f7254e47e14ffd847a44da7f5c5451fc71c04a534fd181de547a7e1c1d325aa002cce6490192021d327d6c33b22bd3ea61a98701282e1c9ca2995b10e02))) (q (ReplayFast.packedGroup 6 0x3dca9a949f072252ec4ec439196d2519463c431fac56196c2a28505282a14e4a02946725ea0eac45b951708b102ce31280b32c560c7c1c881070c961974393850501ee0e34a4f95350eba6934a338427033a3cc2325c0f7071a0d647c340b38722041c18f838d0f2e0d64b158233071a1e5c32d8545084604a439380f70ee61a54a0a949f0a7214f40b287eb112e58bcbb183ab0b3a11840ce826904c602cc79881811e363c84a7d864b1c2a237c0f888032da91e5e07b819d1e4d0e4618f872701ee1c04bc29535209a527c4ba81650fd6225c3ae80ad252a2d7c1b4833504fe0e423aecc7328ca2d9218fc505071a1d7441d865b063e1e5c607835927ea50c241dc5051e1a303c6229a4d28ce28c420783ab187e3124302851912311e5e32e89b7063f151407b8fcd022623cc18f86e1110e1f8ca0a83ab25ea14e4c5584608ebb1c04bc2953512ea3c345a78369280a0cd413f94628c4b3c349b78c4f0dc21c9ca4f953519050a1603880251a92153434a862509fe46ec45a88b7109a4bd4999879714aa4bb43ac98ff0dce0da41a6816710fa1d749e0823f08560a123cbd5bb0c4b01c40128d490f2e18945514797949e0bfe3ac854d0d2a14149b786e705fd0cae1b4810c85ff0da4a028f593499009603880250f2e20ec17f832b1c2627f45d88beb15a90cae012879705fe0caa41dc0250f2e01c417f883b0656261407e897d222e251241dc83b065721fc98742ff804a1e5c03882ff283a2d544c2892906d20caa5aad41d0a2a295c5db85051e1a50c45aa8bc885ff1e5c01293d5283a1dcc038899912520bfc4c3432b865603dca1d479793261e5c4c891bb116e4bd4a1689848f2f26448dd88c110c622dc97a88b5109a0094380807113323e541ab876506d21e5c0b24f9592ea0da4c5d4f8f8e4e678a7b3c6d106213916a168a429c7f1514aa94e1f854a5c42709d41d27aa2f0c4fe91d912a92fae1b7975917d633f265bd64b17852f7e3058e4533e11e5e0778796954b1d8c5524a6b94d62a6c5188a9093ef26b44ad836719f925f644f897d2c9650b48a4894892fb266c8ec8946913f26b44de975912b520eebcd8489283a0e349ea9447070a4ca48bc835712ea0a0cc5d9899223e217c151820b196e084447697bd048e42323f2d42d1336513c4d647e18eca3d9a3b1da67163d1896a029a4d06d21d949b787e70fd64bd4426934d112e216c1a6862506950096012899283570da40d542858e3a203a0d5d3132682384c9724025932e0d94012876306d204bc874828503561f940b2894501de29923b1ce1f125106ae3ac87e70fe206aa1d8c65508c6117c1d894e887cb131c43d83e48da313ec96d99c086cb01c44cc42ff8a9a044c282871f11e61f8444f836d063e20ecc9c85c31f9a0bfc36887e30bda4d3454f8763269100960128365132e357c37097df13210d96012807106ca01c44fa8a031ebe26ea1b2c365178627c48dd88b5269a51dc4fe436586ca46ec45b9333116a4d344be92ed0dc250d43898369296d25f68dd88b726664bd445a884d21d626f21b2c36517be27da1b2c9f7136e0d94a278283227a246c4be81ad1c7d2f7e7c784ff17be455a7c7c9a517fe26da7a0cf4123764d6c45a93c712913d064db939512a52e4e4de91bd12b500967a08025071a0674038987f20220d746a48b9317ea3de68dd88b725ea50145284b93871a06740388f79172624dc9ad892297274044393838d01ee3cd41728b929ef30e340ce82f31ef2293c27f91bb116e4ccc97686f31f2a5f041b4955e9ef304a4808872705e603dc2828f35167e594c17282d70de61d341888f952e392e4e16b94172e21297679a8a2b81fa569a012c071004a2984501402580e23de40128a5d178500961c6819d20220d74119987f057a01c47c78a2b0de63e544b082851fd20974132824b04c63ebc81b8fd51d1a023c0128b929f2b08cc15e81d9035a400c7d781a5100a212c70f83429f1f1d64cde947706da4d349c489369ef326f41c6819d29c224fa539d9bd272a136c5394f77863a4cfa7b9c7270eca0da41c68f67af1a0a94c774f639ec651348ec8c4c9ec72c7457c8f5fae9a46ea5f5cb7b1785189631286d10a0a1e741c9871d17d51f961b48759272a4c4c9a087e51c27384cbc64e3fa5ea213c71f4f59a8ce1f9c97a87f1109a4d3442d8915069a52dc1ca98ff0eba08e438e8427101d3d0652a95bb17f1298687b91bb116a22dc9a692f5280a513c53c4a5d8eb229741b68a609c6b16943084e1f8eb250141b487e70fe243a40d5d34d122a06ac3cf4d4997f656ec52b4c83954a320ca328b7299431d3c946875299271bd4c8e932e977b4c2c94a4b3fac1a133206bc11901ad2a7e07e8a9e91e714149e940cd86da033450d47638ec623ca54fc315338529eeae092d494e7285450e8a1b17be2832533cf8f1f2a1a847b240cd81ee14140664a2ba6de28ac53c8a7b12264bb2530c4ff2cd64d6418f8aa894bb324cc7d8a9e94574e1444d91bb2c5e29d2332d2f5109e453232ac6650ca90e5e13f8396944f0404d20407180e22652509d00902520dfc397844d0ba2496c81f8188910f4f2498a97628d0b50b486981648c2f082c226c72f06fe5d721f6cf27200e131c80742aba5be194c9e84085805e663405b4071855602140384089887e113429f4085871a) (q (ReplayFast.packedGroup 6 0x13fcbe5425984b20c748b3425995762adc55c84970bb505c60598f41022902468de87f5336a278a004c36f0a9a4c4c3fd87590de6691412c891b123e4bd4999887d25f60594c7f80910c3a05c407d80f1048a10ac3238009082a236a08ac0cd016601c408a889f1abe1b844fb432b89fe2414986413b83324bfa08ac071004a02cc066851d022a1c0447b94471d32514c39086050bf24ca471f813b05ff150c9d58f6e827754fcbc2897528a60bfc09d98910fce4bd490d88b7237a313cd158c428277311c09d8b6885ff54fcbc2897528a62c7c5888afb157e3fac18e827f1632125c7114115819a01c401280b3022a280c5f68fd30a3a3ee44ad82ff0242357c37094490bb232ac077815500ca153c3af89e513b20c7e1d6838929b2224c44e88a10fe210940b342ff871a0e149948a030a9e2fb43af82ff137a46f43fa92f510fa059c4f28e9d084a25cc4f7831d0956458a17fcbed1fa654d437082ff063e059c3f387eb2436225c8de838918850c7e372874b13050bfe623877d0e962e7208ac0710166033417f811517f60e348dd88b725ea411a08ad329063e46ec45e83952b3e22d445b8c5524362134bc492f526661d7c9989917069a025c0b2877b022e0454b2080fb336d0c7e9948c99189e46f43fa9333109e4bd41c6836b08fe438c18e835d035a025217fc0cd00e202cc5948b1f237622dc999936b0dc2357c038875f237622dc999877b25ea059c45a884d09fe4ca457d93592abe438c18e8245156206b4564428583324d9209dd1bd25e20e5a066c025016601c41c680cd17e6065c09d828505fe0dbc18f944d0e4e4d441958a2d066a041c53180fd06523c9219aca2d0e4e4d4454587012f0a3a64826937b0e9a25d4549864d0bf209fc05683ad076a3f7c741901d253a0062195d53f2a6a13643cb8a62863f04ec17f836f050a0e345f98197070a21fc7fb871d2a7e17ba17fc285071a2fcc55284ff0c961d343128605153629ac54884972f0a5adc0568974850b699c09dc38d17e6065c09d8369310d04ee1c68bf3143a1e7c552831f0721033601280cd02765f9417f82850a2a2fb47e9871885ff009405980cd02765f94038888714c24d6c5398a74827703340389a6714ad033601280b300e20334393813b05fe0da419586e7140a0da450d87591452136c19a86e1237669b4d2388612782527c45c816503f607f426b83e5141d0cae0598a1b19260bcc01281d924ba0d0c50a42ff80e2009405980cd02761c9c17f832b0dcf14545f68fd329f21b9a195d5bb06690bfe07b8071004a02cc066813b0e4e0e34303925d14521b843a884e72e220a94add832b163904ee3938a1d280a14149b792f50dc222dca4f855f16221d8ca32925d157d033601280b300e204ec3cf82ff141a0334a22933885ff02cc09d80710f3e0bfc012479f943a3c3457d471d94c65d6453a46e78dce286c5088ddb141d1b9eb178897121e4bb45878abd34422c5a19ac38d032e285455d80f726de0cd479286e12ca6527c585915b00ce3892066c0cd272266f418e8a04868746ec45b9333116a4d3427f8a1b26b24f043ac92ed31fe1b9c37983430e3a1e7c30d88c88ed703dc0b0436586da0dbc57940b380e2009405983651332203ca0e811d0a3a155c3f2876b0e4e357c9a895390dc2559c4be91bb264222dc07e85ed13420e244cf497d934a27744e8896b01fa14041d6832905a636c41528f668fcb0e341b48d6f07061f94b0b89b7134a0c5489f47e5a37622d445b934d25ea1f92479c0ad13b9216e1238e7e901f266428e9453071a0e0cbc289751fd602ec1b48ef7015a26321b2c0b3004a0d94407846f823a063409f852d0302666c255963d0a160544aa1846e901f04740c6813f0a5a0604b1e851d14ca546402997252a6a0b948084365804a0d944c889970d2a46ec45b933325da1b9cc7f88b5269a1d6497a884d09fe15341b493c10f3e059c38e861b10fa0d3411f842b101d20ee27f855f116e4ccc5bd936a8e970a5486040b3804a01c4059851517da20eca2e979b0a8623cc42d872727aa1d2c3708925126228c4495492595125da452f485b92fa5e6c255893f125a24d41b4964b0eca24ac74e97852a7e216c4ba8397124925f628a854317da2a6c538964b1fc6297a479c025016620ecbcd85150a8623cc393962b0e97504c3a585f90d7a5542479c02528ba23cc786850520a226c2479cbed1e1a26ca41dc02501662fb4038883b14ae3f4c4438bed0a2a1c6639382f312020af43a786e1127a15343ac92ed121221349a68369228e15e4450879d2aca0d343cf80f13512024438c94552e01221e5f68fd3110e24f43ac88f290771454d0280250eba00949b786e117da20ea480c93d125624c43ac80fd2659058650c816091e724b47bb8924910f2fb4a9a86e1110e24f499c92ed14de244c44d8388910f2a6499c8a7090770094a9a8f0d136626c4d1089608ebb2fb47e940b3804a01c414280b30eba20ec8dd88b725ea22d442684ff0eca0da40b3834d2abe08dc722978512e921fe8dd88b725ea22d49a6887f0c4a1b84380932101fa513c52c487fa89e059ca168ecd2f0a296241dc0b3149d1e5e37080fd0eca50c40b284d12c361f9cc89934d321d1d760598a568c971b843808a2b261918962a294150ed22402059c0f72bba02ca1c8d62b0e4e) (ReplayFast.packedGroup 6 0x4b0414198bb218a626442f823f0d5902ae19c8547130d02462f780910ece02ac397985f132619d419c816b0bde0e34a6a87670a86136c004945d311212c4c1c86810cfa1e34370986b133e268c44c89a081570ce40b585ef071a535424485430ece0d9c00485030a9e136c06b8bc3134e1c5c19091bd063e04646c092eb0fea1fdc3fc82a910ea03ec97a85ed115e20fc44681670602170c028834313be624405589750f6e0d5c406993b0f261b8438282ab071213243a086750f7210a41de84708687478c25189d3078227a206bc33902d617bc1c694d50912150ca2e9889096261bc38983432ca225d406b89b521ae276a06bc0090a06035cc4880ad081e1f9c3f6921b110646f421b83ad1361035e2a789b301ae27321a1c0090a060ce42a784db1336267c4d180d7a37a0464b1c40918012140c19c816b0bde150c26d838d13fa26b4a2e9a6729aa276449f8489095612c428b89ef13ca103c1e08091177a0eb43ab80ef01ae51ec03283e3264e21e437288810bda25d41ab843481af153c0b580092c222e4c06b89bc86730ce44a285ef283a0d0c4944151a99a39740a8479781ee2ef226ad86b0c9a1e3219cc5ef13320ce41cad41d12890ce63cf84d50bde150c26d8009071a52540c98923219225343cb8339072a517c9fd8dba8f3f24a478689868f2f1d9c2a1949530be5354340867d0d661e34370936f30d6282a39fc5030dd62cfa2f7c9970bde5ea400445ef932e0024281873f0dd64c3407785470bde1e5c4c3899302421fcc1b3988d2aca2574484890f054a61b490d88af13164be4474479780121cfc2f785171332153cc4493b1131e41f44c6473f8f2e1cfc2f79423128917be2f789288e7f002439f89868f2f1e5c00484d50dd62b6c28b811d031a40ec808945b0e151e5e60385ef14ad1dee88e813e8ec71d7c451474b83be4a9a39ec36b34291c761c68a2e8cd3163c3344719848a3a3a379c72710391b9e0468ca487cb0b041f246aba0460022327c1ed3299192e1bd92ee8c4b22fc004425784ae43ca21ec01f0879009e219802682fb1c840be461d85ba5f3a2f7d01f0011176e010974a8a8f5e4c00445218b2a595226dd1c50011136601d88d489af230c00444d58e6a0022269cee9056911fe28d9a3288fb161ccef447b9bb2375a0e1c0a3038511ae27993b8882b1444a3f43e583d248ea1cbcf9b0f1d0e56282946687270dd426a4391891655d21b5c73534250da62dc854686cb1544a4398831f9d0d0e42a8008866b119c42b432b8dda1cf218fc119273a46f218ec18d260d0bfeb258c4a85a70d3465d877a84ff093c96b42599786269cb2589fc82e31c8c28a91c7309104ee5d58e2e822b1aac3e188eb0a424e4a06ec1651f964bd426994be819b0f2c90340b3a4a219aa02cc3ab00b10246aa280dd0fce6242038d34d296d0026004899480b3103422c40258a5a4e7a004c0250166033408a800900e22fb409d836f00b25d6467e8c930dc2357c87e945d136628c44d8405982762fb42a8851d01225e6c25581710e4e04846af8fb90dc232ac077815500b213ec2618fc3222105c6a2e8171046626844cf89a30eca03720b8c975133646f43fa99b51341024609d81710122266a0acc4ab02b105c68de87fd124251dc4d5413b97da251c09d945d02e2357c37094310a0225320d5c46b0f4105c6a2e964b15e228c4577413b928e02444a48bff12b1024692e9a2902e101c60048115019a02cc012807101225134048836f071a04ec67e86e11abe11f209dc38d08f6357c3708905223502461c680911abe1b8419580911abe1b843939351071a04ec12c81211c3e06aa12ccabb15661d941b480fd349104ee393851d0c0e63bc3a886d7305204ea048d329012209649ac8329063a2b7212ccae52c962bca0d5cae5161603f4194850105a505c628e8fb902421c9c82d409181222ad454f8ab281230e34a9c95350dc20664aa080ef26422b941b28af3062a625a004c115019a02cc0128071001209640b880910242357c3708cab01de547c92e851d0e4e04841c68fb9070e4f6a048c071004a02cc066811500120e3412c817117da3f4c1c2809103560bfc3a6956704fd0bfe2fc83b504ff26ec1b7831d312a45820d5c36f26261fec9a086e103f6078c3a68e552e6642ba048c071004a02cc0668115001209640b881ab12e2096428e8fb917da181c81787210eca26ec0488fb512ea19d414a864f0d8d06ae08a8071004a02cc066800904b206ac0b842598a3a3ee438082fe82e32fb47e9817124ba357ca2486e10bb225642a6875925da244c48a889b10c609641b49401072607ec4a7831f1299096655c8389156d05c61c68385265205c48b3831d129105c64ac8941205e54d438986e1263900260668115016601c40048f7300e202cc0668009022a0e341c3812115a6245c8dd4009819a0454059802500e20e341c2932902e209640048f630e025e1447b94471d3225d439086050bf238fc1da8335068609fc8c9918d098e624a1a1d44d169d0cd68de87f524364bd442c9891072e51345b24009822a009434a800884b305c40598115004a0764a9f8f63022a03340d5c12f0eb24e540d54171816601c4994838d070a033408a802502e23d8c38088f7288e3a6438987210c0a17e471f8335288e1814a9f8258866b2bcc5778af10eca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19d41d587e1160619dc57f9865325e479c250807b1d160a8ca64866f07cd1f0e119836100121f843e180bb0f4219bc77587e30c7e190463047e398d6190c62e47c384660d843f0818d023a14542a098830ad212243e147e184662fb405d87a11ddd1f0e00489c9138627143ac951320ed1e7e09f879f01211e8600487a08f3f16ec3cf47b9831a252a3cfc23300120d8460c870b0f3e403a3d0c0ad13811e7e004818d15be2c14bc88b068e8308cc1ac447d827e11f45fd470584660d7a23ec36f127e11f44d681912efa4ffc11987050cde08cc50186e513ca02ec389c6431e091c16a6384892efa521450186e513ca276437a86ed8c8610ea23ec47d135913260cf930e892745fc0c3447da7fe1c2c9ff847d04660d7c8c54393815a190caa6968c827f25d4376813f0726124c264870501560d545da470581ee4b92264c13f0992124a0b6d2e902d9124e5db813f07261bb45fd87052ba64dbc249847c8e0b548c5e446ed827e0e4c1b78009175203d41ba88e687270e4c09f8bfb099226922f7d4e526a90e4e09f839312ea17bc1aa93ff0dc7041c06498771f0d17be0b5836f0bde189439386e306ea1f82371d30f02d6064a312c009133a00248e28bd28bdf0dbc00484c923b23022264d77119dd11c664587d2872704fc1c985ef08e213240c885170da618942e789aa8c4b0644312932f0dea1344af644c9827e1324bca80ef26c51ab6385920f2315132635684c9238a1592356c34b272a3044afe87152bd913268ec8c1289571c542554471872613244ba8515020e1ab453480c901fa11c49da86f306ea1c3c7c586d7073632bcbbe826904d6547454c8e711f2610cc7c646ad8696290a264ca43069613222f7cbb7027e0e4c2f7851514ae064435686d382421c9caab9a291f8a5122356ca030dea26f4b9399b88d0b2804a408a028bdf03f423e91c5228e327a1c9c43506de0d0c1a5c6f527de50b209fc13f07260d2c4ba849386aa02ae09780aa88a30c9c56e434b886a04fc1c9834b07c50e564b18067137d0d2e0048b81069604bc07a8bc686970e54004834b161217bcae98b0486970e5407a84510666124cae9812f020e0ccc19781290a8603d40048b5d0eca141498686850dc23fb416187e7036209ac426878d069651a41b1831e8927002463785150e4e1414ae8445181ea04bc249439586de002441e8bb8872704fc1ca8451175e04fc1ca845117f204fc1ca845107262fea355c32f06322d3a228c451128e1144a8089588c4b1d64bbe899b134235c4a2789a7123629dc74e89a288a3063c09784508bdf1c549df45cfac9626ea2b2d64b18a10e5609f83950869135e28795cc872b00244e4836f07271d645f2434380122f5217fc6ed01ea553c47e87e329e904fe09f839505fe0e4c2e784d7158610dc1a144d786aa2b4c6e98dcf0a3a062c98484372a520ea41498125304e379cd00439380122a0c5318a3b06aa032217fc13f072a135c2e78ad303160bfc5cd989f07262e8c5c58ba1173e2e5c38a856487270de41aa83a105262de217fc2ff2c122ebc1c98bc086870d0c5d142ff992e0bfc61345cf827e0e541f144d7827e293c1cac975072a135a2ddc009283a2b3a2bcc7150a9a177423683c12ab1159607e85478de214362ee93de89b700245e844d7941202441aa8366827f04fc4ba44c9a38a2aaa255c50d0bba347a23ec6f50de2327a238ca792c9629a21d9c6f525d904fe1d9813f149e0f8c569818b06f22de414983a6886f0de42dd413f886e04fc21a88ef159510d60048ba8827f04fc4778ad906ca2b5cbca80ef0da50d960c88f43339d04fe0048acf00122f541b2836f027e10d21b2c18d06b6048428b855100121c9ca5592ff33c200c487f84c301ce0c447b3847d06ca082440880b72416689221ac00917a504fe0c6843506c64d7409f443794860244504818f26be14b42388a55031e482452986ed086e4bb2238c18f26be14b49048aaf2f222ab221bc913113650621d9c3b317822fecb258bae87c700245e743b387c610dc0c883c307162b6cb0e847109562bdc56e8d6f074e0e9413e825d076512ae1e1819115b611c4b0e838b2c962bac574977d1ade0e9c571914f052e35c457a4471ac3a5e9c57c964b15d510de52b96e5148910d637693dc87c700245eb8bb92c962ea21c9c31b29cd0dbe0048bd686cf063c808430180122b3a048ca4700130c040488008863f1cc454040ab820e03dc7c34091a8c2135a004c36f06ce0c7c048838d033224a4055830109ae22dc97a83e302ca03bcaa083931182218c0048975312262ec4c6945913250026004979913310f8e18f8091071a066405598b307270dbc004831f01220e340cc86e286df251418fc31f06025e6400443439722592c5c543398dd615e2190ce770132572410b431f8602135c45b8999063e0c84a4a899686434cccc468008863f18944c3430181222642154c75931c50a0e219918681af29bc1d68a708123024419c80d712ea0dbc3b283930d564bd44278167046e0d3206bc0ab0bde0d5c19c809106de1e640b5838d070e45e2055c4db1309024619c816b0bde0e344cc94d50ece024434a854309b602acc2f80d7130a0d5c8088dcf0f26064c2b297610ca6173c23a868c81af17bc4cc87670156617c33a833902d60e34a6a848906ce024434a8975053e) (ReplayFast.packedGroup 6 0x179c2db88108b8700bcbf690e72232461c25f84b708ca21e478b85c32c82460c363881b0d061eec40887e28b871a5410988d50d6e015c2e1918891ab00bcb9b48c9885a55f2460c57f03a5215e91f885722fa0084b4d85da891b12344ef45e9a30e460c2c791190d4a00e404c80b904a6439c30f88bf215a5dec8c486c72dfe16e425d88cf08ca17a245fc5bd0bce22b4cc148bdad0212fa451c039097e1a542ba97ed21cd227e843881d1ca5226634b96fc912b1a5436186bb230646241ee96fc8397421c729889522fa20747298fe5101222b4bfe85a50b5e460c8c581cb22bd22568438e5307b210b440e957c911b16b41309660910f5ddcb868f17215a0784d1887ff1189220692d8f1690ff07bc8af48798066014cb3f82130105218e102970a90c31714109947c90bf08cc21e47e1811e02343f090e690b7156425f918108622f622d9d181230e1b3421685b290b316aca84485787be0f648c185b38b6645f23f2c0a9230e09ec21987e490ab10c4219918107ea45f241fc1f722bd20760fa915e901f0a841ce9a0102491fee8be85db23011fe612d8f191de91fce04c8f168fcb48fc8be45c3a15a186c42b40518b8601440e447e3877a42b23f0d6d31e2d1f0e23c8cdc8f73010c06342ad855a4f0a141d17d05063bba3cfc513216d1dee08e877a8933563c63d849919111e766a590e68f37262c033895c8ee308ec77747058c8625d2369d15f210e68040fa970d1ca51ab600c8ff08ceb02b44f14635815a69fc4a783752f4d17be31a87708af31c543ac91be8a4747cc9f442d3a89e0dcc48d92f5109e4ccc169816880b35d8c02c85228ad303dcb1f8909122622843f7889b02d210a4bb145658a2e0c722a3d00d10b63e8a14fc233053d0d2e0179a90815704fc055834a8a1b00bca87413f8a1a04fc6bf84348a1b0d2c09780f50a1a04fc0cf901a827f1c1409f450d8e8204fa255c24120c511f6119846f9afe0d7a1d9c2df1f0d0e4eae09a6286cf160cd3b434b932211f409f834b06ce39249ff8107019203f40cf8f3486cf0d9c2378517032212acbbe86d3072626ac4d0899b0eb24ecc98d91c087270644a6384892efa03f411980bb076619bc1c9850d13c602b43208f048a1b08cc05d863f1f0a41b4782439393be0e4c4fd43b3846602ec53b963d1fb60ecc4f198952f710ece3ac932f0766140448489cd2a8a273a255c4ab0a1a08cc2a38695171219bc11980bb0e16268490780ad1e05151e4d589a70322145cb1e900b133e268c4d489a1015a0e42286c4ab0322145c2a093b1290e620c2b48489134e143460f8c250af230ba286c75931c624249a689a929e6268a255c4ab01fa08cc05d870b241e3c1c0569a7f0e7e278a255c1910a2e4ec4a4384ab0fc227ea255c1910a2e15042b484893106521c25589ff13da15e44eb44ab8322521c3ac863f31c63e1448987ef0956509cbca44ab8eb226e425589b088df11bc3cf851517da478c6ac95e70a1a24f43ac93950c7e638c4968911126a1c9c476867731a61d4a286cbed127111be2f78a4286cf11bc9ff83670a2a4c3cd27819f0192282a1b3c46f27fe14345058d7f06cd143623793ff0a1a041c07e85648a1b14349ff91e301fa24ec2a389308a1b4ffc08380fd0a1a15961199a89017639c2286d3ff0192067cb008a5088df08cc3cd850d08de159434a8b890cde19d43568ae3015a02ec78246758466159434a866f17121c2c3ce873d0cea2b8a3cec2330d2a19bc5c4835f11de4614afe8373016245da2b2c191046615943568ae715c658f40568ae101763f6c77d46ad8322531c11987b906be19bc36083a88acb08cc1af86ac88df143411980fd08de1a5433785650f3a1ee458b80ad0c823c147ad8f928f730644904852d04660474984952903020d7c7ad8e0b2f3e412a3cec56504661a5433780fd0e161e7439e8b17015a19047c88f5b1e051e7647785ce8acb08cc34a866f01fa064428b86f50c7e15943698f93236245c4b1082df1b4a42622b2c2330e160d7c8c2446f8a1a0644119879d0aca11bc5918b172c7a02b405d8b0f1fb657ba237c1910a2e1b4c2378cb68acb08cc38585650e7a2c5c05680bb1e0d15961af88ef0aca1bc48c5479d81fa14340c88759265e0ecc26885011212244c9a687ef0f3a0d8c6d787b92d1a2c4a3dcd63d129914360c885170a82620c2b484890a1a1ee44d5875931c624244a3934d03220474477951318191ee628681910a2e4ec4bbe8c9b185630b457393dd11de2e1a286c1910a2e15042b484893106521cbbe80fd0f721f8c3e1873d164e2c3c38a850c8f8703f40c894872efa23bc2b287c30a8f1c542a347e381fa4cbc1d988950a0224245868c7f023a544a3dcc1910a2e521c9d8977d0f721f8607e932f0e7e140464247c3ac9631023dccb2311de32da312c625154e190c54a479b8f361e7e11980bb35120d7c777479ba3c6240233ac0ad01763c0a312c63f0c822a622f7c70b020e133e07e8f970dea1bc45554361857e3b0a1a5c47d027e08cc1b0834b0c4a133cbcd930f02d600242568193133a00244df80fd2ed217bc3708d5f135d133e05d87a106b23bba1a5c009133a0d2c4e4436188fa04fc004879f01220d843dc930e86c308cc00483610f862b7c5838759265e1bd41d980fd09a21404484891315fa4d3444d879b099e)) (q (ReplayFast.packedGroup 6 0x680444f813d8b4e60c448a8615027a46048c483f921ce1a6446e917c9423680485688611ca61a0c44fc89f23051a0e004973d052e26221e6c3cd0d0520c639187ab14220a721e6c0330fc60ffc25e808312220f3225bd6612e7a16c43a641e99d4a3b6c0f48e0c894314ac93442a38a5653f20f0c4b70d8901fe418807f049a0a720efc5451da906960048b5a80ff20c48c390ad21ce187c151829d04be421c40781a512ba077c0f08e53230603543a28c7d00fe12820d2d0ad22f2097c1198f172566206c3dd9a01034a4f5a151c2a304be6804517c00912c520c641890ad0cd246248c3809d049a02ecae480b50846421c01d802f0b3645f472981df05fa460c361802d230120c641890ad04be48b48be96052306461c05d95c9084600049bb86c51ca612bccc64831945a0a5c8c390e7210e08f44184a2d80122622515c06120bd28a625e83cd097d28762d39264942b466c6d6462f942a1744b70972f03a60dec39780630f5614e43178b8e943300bcbe84a158b8a1a3c34584770c6253449324a11873a28340924a0fa1560ad2506ca0d1c824292506ca0d03be410483a4a0d9c6e07747264a058c3e660a4fbd4f134a51e6e3cd892893d30cdc38e832f150926d692d97c50afe06f20e7c1d1039e15fc00581bc92fb00cc40880572db23ee24a5d9370f5912a63a284a932e525062de85e4927305340a284fa8b9b17142e68752925b5d0c0dc81bd0e061d32490c555042e54ac0969266922f08cc11549158b4e498a473c0f91e4d235e960923291a317142d38612914f08642e898008a1b14341104863806634fa3bdc18d0ef520ae04180870a3a241a40ecdcd1b86131c68747b7a49e62c2327c59b24563f921e9d70d215a083c35d83d31e2e193c87387618c3e08fc93f464f84920a721e9c6bb08f24f84d1a82a106fa03520d2c2f922bd000600088871ca65c3447340018002421c12f858f034a394cb86820f215a48b48be829d0d2a1aec8c083d70dee0f4a0d2c001210e097c21181a5215a112c8c0864f22bd112e211844b0e374ddc8be464f808e16f432783df119e234446b925910d21f2cb828f091c560bdc8be8f8722960b6c9cd41a580ca174410181d3245a010c8be99671e120084b4d40018cd2439c30f8423047a1ba4729970d215a0784b8690ad0b7a19a4873823d0c3e163c93f8f1700a659d423c91810d46191c46d88df24b2200c469957b034a179400096e708151ba62c78423087a201c404886f0f823c24323917d0d46112c8c046cf87a21f24ca7407fa30e58143699605210e19a4873823d0b36171435c807f1e2e68c43ff8fe5118a394c8be821507f238d203fd605210e1ae48af86791ca608540178053308e01fc59582a10316049233cd6d50ffe4964023901100be45e417c81c48cd318cc94b457d8b72394c211844f08aa46048be99670d3a164cc6c8f0881bf037c40688612e1d037e3db84c701be462c910914a805b167c01681df008e0f6488996f6866b012c2cd861b2dee20342be917d066a112c34c91808afb16fc01688a72e2a1ba436782bd26da462a19ac44b0afa460419a8f168afb00ecaad42fd9ca60bf48be43dba5563c5c95c881b100620747f243d39cee3c5a027d1872306108c225804f07a608cc96e8fbe87a7163c88c86a50846218c85681e70b7a2404873836d84a64b72027d17d230e460c88c8dd123122454856891703ce16e430d858f0d4a0da433483db07a6236c46f87c124b222ac2be88d310562dd40e486790e361d842f2828906da013cab794d2922b00cc8c3911900ae081404183d1122a245e11992d11f7d24562f483689223014c04147e387fe1f8a0f1c1e322bd241687389018c3e0beeaf89982851705ecc2341db8d4e4934145925f2d710016843802d230e4464121859b1ba2235485681db2af655f43ff88090a02496440b87c1331246249e290e72e62014400282fb22bd235602b820d11a9167621184551e3245f40ec83d90b3a460c3548f092ee621bc46b85eb22be67e409996211f0d167601081d9040e457c856804700d61f143e3925910d20ebc2b8859d2e0a462c17982f72496452a2cbd9890cd216642cb918322fa462c02083f32a7923f6bcf8f1685fb659c78498dd11310bee30f85990ffe202492c88170f820714b98864905fa0bec04b875f11492206225917d0b32108ccc488db11be496440b923131623c2485691830b96081cba1825321ce590444048ef84ce02ea476d2ad1d2123ae3aa8f8691cf42b444fc1eb22bd22561f9923e910f08048af486183d2457a3f1c6b710c102e63f180b8839702ec12f9087049a439c11985591ca6072c8c0889f1fca1ffc40b888733423c5a443c0bb0466097c8438fe5101222b43ff881724b2166c12690e72d0e5ddc8be9189112a660425f90ad07a24aac44c918290f307ec8af483f8d522dda0d3d7010006069a3f9ce5322fa659c01085932f86597cb7f47e38d0620fc8c140b9805e5ffc873823d0b36187c341918301720f441fa917d110e23148c48809115a226205cc683230600bcbff90e7097e1aec8c485b901721d140418f1700ae49fc85640b9805e5ffc8738209052a42b405c927f0fe51a0e3618fc88bd307f48af45c3a23200bc8c396c522fa1664bf690e71f7e170c1e883ff0bd2460c78b86a52c821bdc40d90ad11a6) (q (ReplayFast.packedGroup 6 0x461c00181d90426394c1d183d3009e0d8c0588f1723124f848c086a700da0cfa09ec005000604f41908f16827b07641e94005945a461c0018293000a460c09e90e7066a1a5cb539188866b0a644c942fd8b1e4b7405d83f72312108c01d802f05f904f685685bd05260a640ec813d0d2e1a8c8c4918122be0fe4777823f0ec23c5cd1a93e1089a0df44bc9178827b163c149829903b22e0c11e823f210e3bbc107803907ca556c37b8f16800b28b40018293053242b48c381d9042208548438e5322be0014873813d1dde0d1447e40058b3608f400286791e2d04f68c392dd017604f48c4979f066a3c5a0bac00902ea394a205d18722321a940048fbf02e90fe600080ba87cb394ccb383df1c4246021eac4230fc90f4e88c8009230e439c7df861f2dc50f3691788c480db084c72981d90c12076c02391190012461c7df804f0512462441388250d6e1eec4589181039201b442b43b98b36090c004824886d300240ec8369210e084c729857521ce0a3c41387bb31620db48c443698012090c2cd8289104e209440187bb11625b54462921d1ca645f4b5c842307710d16cf388070f961f54123801f0dce009c8c04005847a001219fcac112a90cf617b899a851702c44a24253a4da62c20f1da3124ed076e04e82532b91021629f80a50d2101fe1d689be80db108cb5c4027811a654405783d1084612fa00ec25f2b910016d1887ff1fc9000e03f90ad000600148c1911903ce461c352896c800b01fc85680032232461c0f1801d1ca6001459b86a70d3646043f19188800b0074729918722320be400181e31656421c13d802723020ffc26c808522fa108c002402785f21a9c5b6802707a20fe4464917c804f1a9c5b08745092e076c78b401d800644640f1918705f20024145801d2302013c8c48a1d07a20fcc8be806d1dde16dcb4c802680db00748c0800905f2078c0279189143a0fcc8be80210b320f440238b2b1ba200e4129833d21ce462c30f96e31e2e11e425d8423075e219c437887124b2205c47087cd330601440e297310c9201b42e08113012e1dd426288a4803b011c0f182f900121a9c5b687b7052246244138a1d0f921b3c1e8806b00de007484f93428517461c88c82f903c60024843922f1fc9013e34d87b6800744648c3869500061cd414591830d9a1b1c2de858f03ce68b42f28f17119e496440b833f068a114c02790e701fe3bba19fc8651ca50a2e88c91870012181417c81e316560a2c729833f0d6e46041b48eef04ee10c40ed96eb1e2d0da68c09119230e1d1478b81db084616ca145c60503c60be434a87b723121adc8c08291104e200c9188fe50bb6421c91e917c80071a5488c91870006460c36686c70b7a079c1458345009e3bbc1228b2b04ee114c9268f16809f013c2e14345a232079c8c38009210e090c595827308a63c5c1a0d24f07790a2e34a800323061b3488c81e70516394c0238489230e163c6e8800906823bbc00d824512de25ac7a682910a120f54413855d0f761f2445a840b082a01a21a0d1192306079c8c3858f0b7a1b3434a834107a212bc2f390e1115a439c7df8a04868300e488c918303ce461c2c785bd06823c5caad88bd0466094c21189048683079c22588a2867b0b9c4058f8722be452c3e9813305ee0f9419e428b9ca6461c2c791190012421c1218249803e5032001d119230e002412482f90006394c19f85c50d6e65e48c0917d085a076c78b918722320be45958a2f07520e8c0e1828b04ed0cfe8c3911905f22cac34a80090d9246241ff99ab1e2e24443a2803304f5000e17c8b2b0d2a011c3db91890522209c41188030f92205c7f2908711a20f44367806b1dde000c129973121cd0be6119824504863bbcba190868493078c88c41df80665faa0bad24f10c904f60ef80ba81931d1c3a4948d105502d611980b480ff05d409e834100fe3bbc856918704fa032430786831ca600cc517812520e60e748af82f9165e21dc405830a819305d409e87350682002403f8eef215a461c843824733ce2cac402884b101e45e48af82f9068a0cfc09782bd019105d609e8341001201fc77791870b8e421c40f8963052e12da09ec34100fe0f340ba8eef215a461c30782330492439c30f86831ca604f401991830b7a49fc78b805301060f4442a836923120f4c8c086a3166d1a0e12490e7011e08cc13e804705420494839915f05f25cc492481c48c1f2cac91680ad12da259c31f82a3281225c22dbc047329d05d6856834100fe3bbc8c39087048e2cac13c99e70ffe4964403886f079a16dc72982a1101e04948bc915f255e0be48c493d71e2e114c02980a3230205d406784310612603ca778ddf16c916de59590870b3642b4023880f22f2457c95782f923121d2c20593d70b6e460c78b860f0f8616943fd43cda30e01fc77783410b8e421c4b7881f0d0600248af99f90b620f34b30481f8d2a3bbc85691871ca6006c40f91830b1e28bc14b922d32ce3d3240fceef0d86207c8c0804122fa118c88a481f8012169c1e681bc8b8f00241238b2b079b0a5c4b1434180fe42b444f8a113402461c77788611ca600cc39a800904fa457c25b81eb046609248c190e717560f3404782bd230210c480882a120e60be4b98881b103e21241a0812f301e065478b816b0b8d227e508807f1dde42b48c388611ca6) (ReplayFast.packedGroup 6 0x91cb6896cd08460f4442d4051849a0bf2025c1d900120a5417e8043170100760018001071e0004843918723120074028804b23061a5c59b82971656013e17e80428097000c00091871ba6373c95597672e7e3c5c729804b0256160494b83451ddd012e14b804b1656010e1238eee803b00240288b308003461c6e98dcf0006007434a8001008644643529183040e028a021c001003a1a548c38dd31b9e000c101804323125c3472980a32306221c4ae404384061a546e98dcf0d2e028c8c14001803a1a548738009230e000c843823d0002446413986a70d4a1a6c5c091812306462402181d907460f4c78b92c706f668d2021c87f16550006843801d0d2a461c001800103b2082c10491831ca61a5c35191892302010c14983f91dde0d1478b847932bd010e84380030002082472990e7230e08f410591830c3e00245c082790dd2072c5e74001a1ce461c843823d0006015c0288b2b04f2010c8c485d1009e074c8c180012171010e00e90e7230e010c0014051a10e01440014057803a1a541504043847a1a5c34c9183230223541ed8e52803b439c00491870006010c00e81d900ae080c10291191f7e394c1d483a307a63c5c0bd813d1dde023c00d8d4b0522462441287d1015e10c49f0918080af00740ec8043230e439c0048003210e08f42cd8061223209cc0318b9f034e462405c822100ae0e8c9e1907906f62b14a268ba48173002487381d9230e08f42cd80b92231069e14488271046200c40b81a680c7000c8c390e700860074843823d00c209cc88c859b00c6070c110805722be0ea41d193c3105e41e48a58195057e051c1748b7c838707640bac009017308341248e5280c744648c3859b047a076400486c7041a0a24729882710065b5a030c293053225fa00ed0e70012461c001801d22323efc03196e11e2e590403088172306208c2f4828880c700748c390e722323efc031861f0012462403091830b1e16e405c8b6d24c20a244138823104a234c46388ab1162179c3ad91d33312141ccd640b98bd24462030c00300c2018c6e98dcf0145018e00e8fbf223201848738009230e000c05c806304ee446436386c90b9623548af8e5324b607ec1e98f16817344648c3861f245a45f42cc80b92dc23c5cb2088dd10423bbc3e09a810c8d02e6916917d230e1b1cba188dd1ddd0076001918721ce010c030801d166e374c6e7915f0146460c1008e532e46031496a40a38b4e01b6095973e803b187c14b922d2b02028c00e917d2306394c77799250b3208fc219926e80c3461c8738003210e08f4030911904e62cac0f881f31ca63f048c140618086439c8439187047a000c0308051166d018614b8b2b00a3457c0fa81f700c1010e0048003008607640288203040e3efc5c083d304ee3c5c036977b0d9a2712036c6c709b50146021918721ce187c0048003210e08f45c0827904e6082c10482952306394c63186e90395010e8738009230e000c02191191f7e0144031d6e11e2e5c84b2040518172010c0048fbf170209dc873915f00124464001805116b607f40fd8061a3065c7c7294051a31200e488c918700061b1c36488d51ca607ec44085752d0a3c5a021c0b90006010c2e8970d03a60744031806122be394c0048dd31b9e05d45ad806d00a105d672980090d7205d2021c0b921ce00240218bd080a308048c14043a2be46248c380090006070c777823f00a225f4729804302eb0cd48c14043a5561b0cb8e8f172302010c0ba40518012457c6e98dcf000607148c186c500a2394c19ac201166107168c480090b964aac36185a70c263c5c8c0848508ce2f320e1c25f053502e68c390e70c3e00240019087047a2e0413c827301721744b8681d31ca61b4c0e240b98012439c8c39087047a2e0413982790b36187c00181c30c8e108c8af80b9054107163278423217102e60049187000642e4b8e91830d8a07dc05c81cb16b1070e8c49187047a236c46f881710064ae478b92ab0542460c36284a9087a394a0bac467330904f602e817b305504d60bd988a8257172cb8e80631455038600489c0818b00cc02b8863250e020a051c2032cc215fc96a405180ae218c0198051010501b62d3905e80a34b54b91812107fa4b6a00ec01d2d860044460404fac0a082c95585cb0d725c0cb97971d0256002c031862f2172013c397958306f61eaccf985a30a6a093c1fd9811332e0bc41c990ee809f11dc34791e924c9012e105971d000b002cd464003800607648c390ad001228b4002911900da04f477782450096460c35283411e2e070c0ba404ba30e44647778245001207640258f17014601441098e53009e1a448c44051a30e446477782450012421c13d99e729ae20048c488250d360a22025c245001237440ec804b011a0a1c413882310061eec3e487d933ce487402881c5018a421c2e081190426394c8af801b2e360bdc3d98135026603843ef413da15a04f40ed8218827b027488c918703b204f434d86a723124604319832106da446426c917d00120f348434321846608b209ed11903b20da478b81db210e0ee40e18e5280db001488c8009230e000c0ec90e71f7e187c0368eef011e5b02036c0051f7e439c88c8009215a461c00181d900da460c2de858f0d4a102c1a089011ca6433478b406d800a04f413980a9215a44647df8a2d0012)))) (q (q (ReplayFast.packedGroup 6 0xcfc143861104660fac22781759e8e05d44bb4099a232394c0f2800900020ef440992590f96208c14387f90466394c777897732a248b4cb340698002189c78b91191ca6168486d92890b8a01a4346862723d20f14240833529ed01a61e881e5001200041f9833f22fa1f143e387cb004249644348829243a0a1c2b88233075e108c9c0404ba15a394c00081d9009601a4b69829321ce02648c181a923120be477787e1306e264c0f183938d3a460217cc00104ab15f405d41e39ca6000405080ad32ce11244c641a99ca6012c03480992306000414981d9215a078c8c081a90493108c1ef8047000221949bb881322fa1f2c22a994f1ddd078ed1a93e108f265dcc50988481330004b6990e70526076485680471b9e08448af908703c64624b87817f10263bbc3e58099017653ac22a844f1f0e45f48c083d91c55078e2d08e011c3a1714664854532ee1d9cc4293f3310251d2034c04b03b2394c8568009000244642ff80692302086c8c481cf22320764023800900020a1c413882310061eec40b81c90ae215dcb6a9087241a439cbd196c11dde022c13695c8839f4464000823329ae544477a859d1d2101a602590ad1ca6087c88c81d9008e00240008051231262c440992590f96208c034844f050e08cc4764069897e0f441f9917d004201aa028c62708f2542a025ce530002073c149804b00a2460403481e32306085e1ef81a91322264c4c5849523d2263a0d4d1811ca6000470080bb0b563bbc8be84051e5501a68c08f172312119c4c88993131e1274242898a80a3012c0e78293215a394c0008051230601a4124806180c219ba034ce53215a073c149804b00a2460c0008249052638042d6821c80a3076402380010b4208448af9087003e078c8c480512e1e1124406881322fa20043e5859f035236e403441e38b4238042e298df3109012e0e78e53009646040f1918313ee53c41ef89d313a2465424a9205139d012e000804b22be073c14981d9215a394c0f19183043a1d34b108f870266085c02882498846112438d4217a306394c0008e0108461124bb9917c83c709f4000863b0bb2182c4c889930ab6262a0e7cf1703b242b47298009000244642ff81e32302086c8c48627107e460c2e2868d039e18348f483c50cda120411980a7050e392c87341cf8012394c85681d92232086c8c4883f230617140008627042e09540e7826d0b3a092210dc6a104a5078e78b90ad2232394c00085ff03b2002410d81e305f24624c58881324b21f2c411828704660cfcc2c83eb089e4af40e7433f87a20fccbe1802122f90be6244862719921714306868d23d253dc4ca899127d61e14284898706c635a414541e3a15a446410d8e5303b2002400085f50c16085c17c91893162496441182870466078c19f81ce83c718b40f142f983b200043138255039e0aae2278248843742b488c8e5303b200048c1821b01463bbc0e780a1205a1124cb342558c5a09540f1c2ab24e9073e00490e71d22078a06cc20324b617542c285ad04c206f400696e100ba036433586710d821c4406940d9840609840e7925b0ba616b40de80d9001a48b4955805d05f20a7436089b501a610140948b9b242e147c29986d086db189c2e8868b06f64a0a1b4c25525590d1631392c485fb15fc17e4341891a27c20eac5cb259e168430885190c4e626cb7a939703a90cfe22784be866b4bf47dd42fd8b0a19c217cd581288e38b2155c05725fa2d1a042c4c10eda02143d5424dad363c22124d7c92c2507de63a8c81191a122c64841cba0e2057a0e2d0dd1e9e131c87240858aaa1e9404240e981d20aca0e1cc710931069e00895d882eb09542bd40bf84aa1684303857a81033cec04040b98c0e181404140a3843e3c62031ce691dce131c7764061a10201442948539017d015e37c839680a319b43159080809f472c05d404b8b52570a00eccb11cfd000e33182aa8003000c8c380090002007491a91190096076410382052306394c352804f06da3bbc1228291104e20943e487d12dd63c5cb53801b2232461c122995132820f441ea404fa30e0074001804b040e460c000923522321a9436389928097000c000838f003a000400191872312012c91a91190d36264a025d187246a44648c4869b00121b1c36482f9051a209445885970846438444a8468803b000400e804b0c6640ca025c04f009607648439187003a4464121859b0006462434d805123061b1c02b9603015216e430d869b0486166c004828917ea209c41188251006234c45588b11fca231444c867b3312141c9934057803a000c84391870b364464121804b23121a6c02886c7170501460ec81752231013e8439187003a4464121800100122e0413d809d0d22007400491872232462434d8bd1230e007488c91890d36012c0ec90870486002400186c7041a394c9498fe48097421c8c3801d2232090c0008003009e2cac13d804b22320e3c8c4869b166d012e8c391190b36090c1c791890d360024025404fa10e21fc88c404b8d8e1b2426c8cf522f9007684380010006007402785d100960a4c14c88d725b1012e8c38001009e19a477780030412394c105918303b2012cb7583451e2d013e001820b23060764000918723121a5c02880610526013a028c0030416460c8c391890d2e186c0ec80010012012c63180511dde) (q (ReplayFast.packedGroup 6 0x2754033893a803f140c2bc401b945a00067298001005a006c00f86b50d820a6435f8297231246048c183df00762cac01396d301b2439c843823b008d009e8c48f1708ce009a01dc01b0002007c35f9183110e394a013c965280e25a200fc0271ca6007c4439182803f007c0168dd31b9e00042d0806c804f257400fc01b0002007cb6990e7005a080c843820b23060a4c0ec802723120be4777823b12e9009e00f802d0036457c10591830526394c0008627271a4a0c1a2918127d60f7c70d866b0e9a67e42d5840513a9007e729802d0036080c843801f0416460c14981d9004e462401d8e531e2e01140008061084611248be9967049900ee1c98992804f3c5c00d802d0416460c10190870b2a0a4c0ec8e5300020d1446b90e7004e085c8c04027803e00040d48eef04765b2c40387d50f96009a00dc02d1ca60024000911900761a5400d804b03e207fc84391831e32172c35886bd1dde46248c080511e2e0da48738e910c425c84b4940519e3216b434a8009008a023423380c70fba1f644488823051a3a4405680bf093e0f44309404b92ba006e00d91890096076401d869500d5006e02581d900761a5488c802d1ca6002400086b30d6246048c195a307be457c11083a906d204f48738eef1d22006c0478291104e209446992310f921f442f58ff900de02bccfc917d0266108c475404b83b200ec34a9119005a394c00480011e2e012c8c1805123121b2c3f98449051e209c40187c900aa421c00f85212f863bbc1e8885880ab1124a8e40519e2e4464025918300021acc8c083df03b21a54004828f104e234c3e485eb32a25f0c037851101e6058c4c8404b83b200043588051231100ee88c802d1ca600ec8c181ff00aa012cb7080688097015488c8e530076460c0ff802d1e2e012c034d1890d3e25b2025d119008a07fc00485d1071e439c049804b2232002400085ad1e32618c03484650115015601680550076460c88c80010132462434f899281330db41d14055a232394c01d918303fe002478b8055231216e434f87f3051e209c41188d3115602648c083df08ce15ccb7f4099a23207fc004869f051e209c40180010b56112404c862d205a19b442f90868133446400490e701265bcc11980bb1d21015688c8e531e2e00ec8c1802d00aa4604354899280ab17440008627223201148c181ff00121a34345846500aa096c46b8eef04660234045cf39050d015688c80090002439c04980c70fb2208c1438e9105563bd2025cef5210e48bc21e403ba232394c43c802d2232394c01d918900964604350805500d74464016800107520e8c09e8eef241a1e7202ad1192312460435080010b42172c78b846700a22dac2428610809700ec8c485cb00963c5c92d805d2232002410383a9074605ec09a80cf21ce3bd404596f2809700ec8c480010b42172c88c800900a2184419f87cb10520a1c1198069089e3c64336862d0095014688c80090002081c843915f0746012c12d92911dde25dc8a58287057e5c5a025d1190012439c77a96ee8077172c88c80091ba6373c00086270076081c1d18cc90d1a0db41bd84651e2e0ab40eb90e71dea024c1438f0b0f7100ee2d0812b03a900b67298001215a00b401d82990d7e460c0f6895c807700b434a90ad1ca6002488c81e50076094c8c4404784aa3bba01dd0ad1ca600b488c803b230616f40f28695008e00240008b771e2e0264051403b83ca002400086b10d7a462410d9180805b42b4729800100960144016918303da00ec8c480551e2e5b4c873806b1dde099c12a406b83da00043f0817f306e421c11980ad245a1c6a02ac1ed008e5bec0e4881323021f2c1ef806a8077394c0f6803b00aa46040f68249166e126c59a4055800211e4bbb829d097a108c224823304c20f448be957d210d00ee72981ed008e3c5c01d918107be01ac43687c4807700040d48eef0fc2394c0f6804700022194050881307a2659c3ed8449018e119425a402d80a2012c72990ad008e00042d081752da6439c02a9189039e46040168eef0fc2006c0bf908704c206f4916803d22fa037c7c3402d80023c64133955b0176421c01d8423005a45f20e7c0012da6439c0d48eef02fe421c130829c80ab00042d090db1992015473d417580021684028804b215a394c78b81752312073c8c0886108ce011c000970f10261f2c3ed806b018e0f6404987e122fa439cccc8eee839f21840e4c00103523bbc3f080472e1e204c3e587db32a2031c1e88465097905d678b80010b42014402590ad1ca6189c86d92890b8a21840ba81c923d20f142408e010a7209844188b8c83931714c42417580024a241e885a107e606a48be8eef0042011c0ba99508353113c477417580021f143e3925910d207242b883af08463804bad82333462439a028c04b215a394c00480012232079402891890b7e62c410d8815230222b40d491830d3e1edc0ba858d0b56659cb7f41a9a23207940238009000216840518175800208cca48806982ea0002028d0ad009601a47299119000201448c185bd013207940238009014749e40e440998466535c77a80a31d21014688c81e5008e002400085a100a24a248c083d1039e6334035c001329e01ac777801f1e32421a034ce532232079400480011e2e02648c185a100d24624c58821b102649648c087cb1046) (ReplayFast.packedGroup 6 0x25d4056812b0cde02ec38989d6825729dc4eb89cf0eb2190c21c40df80aa01a4036804b00b20d44079802d0a2a06441cd80bb12ea02b409598910fce486c8dc80df126268144d8412b929a1dac49140f38ab204fc09580f301c201a402a806d06a232b452599cf13c61d644ef897b13665f84c71412b805a01b456840f380da038402a806913c61d64016894f009627342a68cad06ea14044998191121a29dc4d989db0e3e04641e084dd10ea22943fe891d035605ca046cef90119038602a84c900d1037e1d683751de1012e03480550a2a01b42ac812b00960384a63930f01560d4406f817481c3012c095805500da15640c8819f01e605d206fda4305ca1d343a783ff2a35012e2a680e100961d642b481308097012c034930f01bd012e02a819f01c2156409880df009602ac07b891306a21fbcb46897481bf00b406f4131805a04ac09e40e1805a01b4656894e805b00b44cc409980da2fba016c559027e038402a818f00d269442448515349e01b41a88099026200b44c5813702e900b6034805501c201b41a88099005a24a209bda2305ca4c22098c06d00d2015407083510132063c904852d26be1454d2789e3126625ec016813081331454d2780f7026e263404c898b252a227444b87f1121e5a34025897e826319bc098413793c6625409c897481c3156409f8055031e58f403492090a5a4d7c28a9a4f00da0d4405d866f12ea0384c47813193be26cc31f837301624642070c055031e0d444ba80690a2a693c03680bb241214b49af89bb0cea0dcc0588e80815f18947824099831e1454904852d34a202c40c14059aace47443a640558012272c02a80af026e00244ce8a3101310156034805501c202bc09b800900da4f541ab9447070a016405d8b8123a21e8477883ad0131038602a8559015e04fca0e800900da0d5c5c080e1125e063404c40af80aa04c42a19869001201b41ab8b8101c2153400489c3081e1d94aea989080ab0dbc2ac813f00d20544057817f00aa01b43ae80e106020d0c3ac854d001206a438f811906ee46e404c87f50fee140474e887d10ea270c20683bf02b106a600489ae82ff0e0ca4c40af815e054402ac06d0012272402a84da826f002403689c0815f05440048069025624bcb15806d2a6a00241ca80f7015e026409b8963064626ba057c0f7001202bc9be415180d2145439387530e9e0b641728151024251ec188820d14f505460348515340a0242095c75d00d100b63bd8565005a014c17295352e49023605686ec80d328b42ac812b00d227fc0348a010eb201b44f08a2d0ab202ac1a898a5130101a60048559015601a41a989cb0ab202ac034871506ae25d41a9800900da270405d87a10eca05fc04c83ad031a3bec4978e5d02a2533428b830128f602320c6c3ad027105fe2a1945d30d2136c44289c2827303dc713976280d31564055806d145a0d440348a0313063e744f2406980da15640558a2d02720d4405d89970eb21cfc375985301de03dc9ee89130fde226c1c480690cde05d428b831d0e0a25d431a8f0482eb19bc05d89270c4a6a24782406982ea145c0c89795063a58f40344175b122249a09cc9e302724f9c49941639e6a40d481d41398dd64f7439f836301de36bcbca961c80db01b47ec8a2c822b1c9c07ac121062101b6494854100da14542b580f5073656542ac80ab23c62fb42a085150ad6063c0cf81390ace12249a3835102c60454d029727323104564ad895112b2250c33b8759078218fc26b811526ea25220b1c9fd027b32b44aa413993b232b44a640f580da03d400495cb148d03d607a81318ab204fa07ac09101ea01b49ea8515268e478c00481310132270c4e59645135e143c33b83c10eca21ca098cbed09b503d6048806d0a2a4d1c5f691e300120d0c04c89c31396136c3ac84d7340a26ba036c54123c61564516806d09464d1c2b684e309ca063c90380f50736105c3d597c5049e0d4475e40f5827e4d1c27192070a82128c2b6818f082e478c1a897c51d7901b6036892881171c2c53497dd011603f47be406d932a1444516806d2a0603dc07a93eb0f0a0d8c6bf991906661bc441b894881eb28b4036950323c64f9c28889ed13ae25642a583c126de018408894050e6e58a2067caeb306a0182036ca2d0a82478c0678131033e58042b694571afe12242738a0113aa01b441e89b906f2061c06089eb140227e407a83c10cee11ccaa788888263033c09889ea826b04440374131819e28b42a08559140227fc036818f2c0215b42b589f90912139ca8980ab12120d44c728980819f28b42ac80cf02570d4c09f40cf819e4f9c4f640f386a204fa067d1e3145a03641e0854b0a22150407b80f32c0215b424486850e2a1cfc4fd85dd019d03ce0c780f327ce280a079c0f70e7e037e656895881b34f9c4eb40cf88da22bc43d8743026221d2063d0091e7a657c22640bf8eca0d32057cc3506462d5a051cba712e9028622c826f08b5026600489be811760d40454093820e2f2a046d1d9135d022e534831b14f101be28280f702720592036ca01195a255a035c63d30150166b94805880d35c9c4a6406182221fa202cc37315d9011e023940480ab272c4e08d71135d014616b830e809718f4c7f402d831a00b2023c7eb0fe2225c02c404581ee148a01dd7a7139100b628b9518804f))) (q (ReplayFast.packedGroup 6 0x4ae00c80ae81e700b45e740d9932e03644ca40dfa646639206cd5bd00d5033e1be83a681831bac98140afb1d2230a051c019206d024e1b89166811b63945fa408b805a022c49e89372b7a24ea045c99500db4f9c4cb406b805a2642025cee3221e09148b84045b2224d0a016c02d145a011428a804b033e4bca025ca2d005a01143918515009601b42a890890116093c6d3980d2a4a0e6c1cc9209298e5e743a9882d0a4e122437098330bb24c1438785890d1a129c23a926509f601ac046814f00ca2eac04995f313ae274c31e898501fa5fe2049ccaf1759023608d980d028635ac490406b808a1454516802d0116369c1cd8723298e093ca92804b0ea64c14bce882d0e1e162434684a70dc20e64c06835f00da4224a818107011a028c0358959137626aca91893c80d7024c4aa806b1245028e0d39a5917566142049d5cb19ee290a046d5cb1249022e022806d0a2a012c0169089145a0d44a1782e3011665c40c8852b108a02eca9283992d4e028a045c0450a2a00b4a1786fb105a01b4025908901164824a63808d0a5612e4abc9524811b01140168a2d241214aca928845073201b41a880bb0a2a50bc1719109009602342f9897519ba2e9a045ca2d008a16d40164069951e56dc6204045805a28b40368551008a150c3b38355033e346c079856b0826137cb549a78808b28b402280690e160644907903a80ff26ac78789ba80d301b451683510176012c3378045032225d40349a7f13c23a2432189fe80d328b41a8804b00da25d405d866f00d202b478286430c8227ea034ca2d008a06441a8806d12ea00b45bf950313c6253c4d986eb0ef901160168a2d2a060114127870b020e6034034807f099e290a03fc093019d01a6083870b0e7a248c0348b2715d256d457b4045945a0d44045807f015e030402240af80da012c05d80ae811b01b45168351017600b4a81879f073e0e6c04640c18f2e03dc0b680c123ca2f8c9f38be080ff28b4016950300fe248c022c02d145a540c045835112ea02b44ac804512ad01fe045804b00da28b41a8866f00fe037c4ba80d9015a04f206fc06d009612e405d94050fd6225c77f976280ff022c0368a2d06a202ec025866f00fe02be3378975015a02ba03fc51300da28b41a880bb009600b4c8c80f7026a50141b180650fce1fac44b97630756037c3d587ad09d613d43968403080e01fc2b183a712ea3314b5382d480ff28b41a885512bfe5aa41cf8975174e02b4170807e81bf153c3ab88a1084e10a4782408b945a01b41a8808b152e2a6451c9a890671022ea0287eb112e27849fc89e280ab08cc1ae404b805a01b4c44804b01be28b4a8180f30256022c0c8963d02622b5c2a7813713fe26a437a89eb13aa103c02a8388826f308464788fb18ed04c60458a2d032258f401680df049e603402580f3311201b409b8139238a26ac37589a3133604c44cf4139a38a2eb209bca2d005a037c127980d2a06251c78789488117037c516808b025600b4127980d009603cca818ad7019e24ea095ca2d01be00b428a87231b4e04ac821408b805a037c516804b01e6093cc0695030a061cd408381370126022ca41892a8127510404941378e6a1c2c083836b141201a639a80f700d211447be40df809633045164055aae6224a025c04b046604e4056805506bd033e030936f2c9a0c645d94093a7ce033a02ac02d00960154119806d27fe067c7cc8d7f1a36104c35980bb020e5a9c07e807f9b0e3982034c12f0e16024a02ac741009704dc03f806900960d4c09c80ad005a622402a813d0a2e06442b7848913fe190c06f8bf0827b2a745558a8d0ebe190c245843880ff01a40258353027200b4c4480f700fe4dbc3cb968d0dc21f9cbce8055190e628c63f407f826e01a4025802d2a0604e402a818d161901a60258353027202b4016988900aa01a403f8517032215bc24496ad0c861bac21d80df17b501fe056988900fd0366056807f927a24d41c8893080d31e5c06c405580d258f2025c06d04660d74016945d027a04e40569889001205440b580550a2e18a405d84890096059c3f387ed2436220c0ac807f23d50566a8a8c3682a300242dd8a46827b04e4119800906ba51740c689be827301b44c6413790ba00b2098c71702323fba095c39b298e1adc3a940f386aa25d2025c357005a1d9c39792c10096617a070cddd31ad0266b53894a811b144cc3491e52aaa0f1425386870a565f14bcf89e70f5625d4c0793d103662e9a034d3cf0a5600b42598513073e0e6c3d58d1109ea17ec714404b86ae25d401687670a8660e435d804b0f1901668108433206d01563b38543287e139496f986f0d0219f49bd84d480970b8c5d3402d8ab204fc02a835100d2026401694c70912012c07080590f2e280c4c1808d127d02662ac8099027d037e3af8438813300b402a835112ea01a403694c70912012c07086e500b2280c4ec86430f3e1d7c21c89ee805b156409f802d00aa0644025806d06a225d4372805902c203dc49f402d80aa064402580e1005a280c49f9501135900b602c80550736064402580e1005a01a428a806d06a202ec4ba86e5013219bc4ad98910fce486c06f8641127e3bccd02972681bf2aa4d029515178502663ae89d880b30264025c559027e03cc02580e100d20154036835100b2037cb1d94c70912) (q (ReplayFast.packedGroup 6 0x2fc0b480a9047e118c5cc40c7a89e246c99998ff109e4bd41b983512e9e02fc51e823f02cd01165b78351018e03740228a4481bb0d44add8a36818f513c48d933331ca5d3c4934067800e031c0338b2501b356445e1406786a213fc03380df2b222b22063c007018e56ec36f8aa8818f2dbc1a88007014356ec06f8a40812f001c04b40999ebe2f0a04bc9cb011b3d7c4d74067972a05b457d403b8ebe00ec06089b88077001c01d806713fa238c4fc406786a2011ca27891b26664bb4c7286eb1301011e3af80c1140100ee003804706e600ec4e34047ab7a31ba003c00900d6036402388ff008e001c1a880d92ef25d541728067073e686c14e4067808e001c06c975505c60b94b8c99572ef239ec1a8836307364d940878139170a2b640b787f525ea059c0549817257a35e2028c75f0a9203742af990d116a22dc90d884d10fa03ec078816f069a672c04b9987022e20d2003c007008e23fc0ba4007805a2f3c5ea8175008e019c00381210e5e023402882e106c604e2046c121005a0a12045cf612242131c89a40679392001c033802d033202541c082a12eea658c7ee4067800e0e04033406fb03e111a033c04703b2001c0978137005a0af41ae8199046606b4bba8ff71f4a0d1c42388012dbe2314c608e81202649ac80a4007800e11340c68047000e53fc16c837f023a1cbc0288137005a61b48308c5918ca31b463490090a0e127453e92d71e7a031c8338c5f08f25adc31d80a90941001e0168bcf008e05d4391855500ce022c5ea82a106c613fc1ae811d0132023400382e10271001e24482a100de5cfc2a4835d2a3e4d948e483f11272149c29980a10abe130c26082bb116a22dcab992f502ce001c2128d671869026627f806f0ebe0d8c08e802d235a1584b5b88b5116e02a442692f5069a0594833822301de18ec13a951f26ca06d450e817b1056020c0038a291b21022e5ea8067008e05d408e835d054222a40238723011613fc037851d2a3e0fc445d87aa811b13fc03785490ac25adc45a88b7015255cc97a816520ce03bc31d842b2a3e0ffc8e484631381022e39184ff00de1d7c2a491ad0ac25adc45a88b7117202a4426957325ea21ec0b2906701de18ec215951f2f2e01948e4990d01de176437084c705de0fa450e8c5705461ec2033c04702ea04740338bd506c60d740d684ff0e46011c037860b235a419c04582152a3e0b94a1a408b8c761d7c1ae8561116a213467596b680cf2f540238723023a13fc1ae806f0c1646b42b088b725ea019c0b282151fa101be28e875100d31b84c8640678ebe147408e8a27035a13fc6a791ad0ac25adc45a88b70152213497a816501de551c833863b04ea5e5c07695c711c9011e04680f30116011c03382b106f60b64070406781e6022c0238069011a00b404c8a4f0132022c3919351005a01bc5b880671639026604c808b005a1c8c9a8961b294a51e41b184e31412636c52481191ed2124424b8a4d2b42292a04cc08b0e464d4403781ab00ce0722037d4a506c64dbc07b86e1021a1d341529353260101a61be94a480c318fcc7491ba808f03cc0458351011a00b4023806106f605fcc6b8a131c3a171496080e105ae0b6443b92d512ea01a400c980b149d01a6016819480c3011c079808d00d200b4527802d00de31345b88061163901be0168bf5005a02541a8806f0c7e0a04b158351011601bca17874d0a32044470e8a1d053a0262088c5d901160d44cd4952520de05443b79386813300b48859065064607d409a8af280df00b451d8161172101a602380f301161c8c1a8808d005a591c1be876f013201bc1cf897500d2044416c82e32996450c596822f05ea2f02088c39f06fa66a439196470a7a14e4295942f0e9a505c28c8e1d24ca28740c48ba70b4a11e40d4404781e6022c1a8808d008e0dec0bf98d7301a171429c876f01c21a3416c942f10ee138cb708481091225d408884ff28c21572023c04701e60d44add8a5509fe05cc519404781e60d444ba80470223294406f8a54808f03cc045835112ea01a41be99a90e46591c29e87570a564dbc370942f282e14640c48479335215249b794050dc24bd43a688b71c3a52cc0238be880df0df414e83a680d30df4cd483510e46591cc9b876f0a7a1a342e298a10e9a1d4c17184e72c9206241cf8d0b174d019e088806900ce01ba0e4d5b716a506ae0168af92206044c19195e28353116405d418da0125b8479e4183ad4e41ba030c32300c10236046872f01e6022c1bd87ab0eda1dbca90817f86f61cbc3a6875305b26042079c13d01e505d609b8bd282a300b452783510736050c719801905c260120a1c39b0732380a046c02d028605440458bf9011a1b84016936b1226226cb178a4e82b303dc527408d86a254d43a685f50c0205640168a4f005a2f04016816102ea24240464175a43654545694161805a56dc5614151805a2f3c0a1c1430dc20544bef931f1436564453c415182a2022c0a186e10e46591c0b0931f14a905863ab93248287054404584ff028654d43a685f50c0205640b095bb14aa05ce504816d8abe22d445b921b26665454c728bc282c313fc2af88b5116e486c97a9405146e545450341598e464e2cb23415186ba050e1a8813dab76291a09cd1bb0cca22da09bc73501b104c63af951506e23edc3fa822320ad) (ReplayFast.packedGroup 6 0x350437087872c1e63d42f68be911e100961478091006a0a34080812b04b201c40c5811d0aae02fc02983992e46009403d851b02a6306c061808303be22343c740838122062c44540258c2a08bc041916d216a06040ee802503be4252029c28f0122062c08e8123030e4b84029812700f6005a093c28f0122062c08e8187051a00d4080812b024e020e0298615010600cc44540c381865a2c23f428f817e1564038829d06aa0002117d7c7341904ae4af89612c9625ca05fc091031635ca03fc697225101c603f8091006a0404146818b023a0a449bf812b344e01c40be83a922be452c10a820f04121864117407180fe02440958073023a062cd13828d006a040414880311836155c0a5937f01de0a4cb3c8071042608bc67880be845f266c4d389a9133e17748a84071843255ac6a089ab133601c44d6412b80fe02440c5803502020a341178b330aae0a440a5817d051e00c460d814b04d609a492b81bf0afe160c399812b120e5c941f7915d08c627944d9964b13410a3e08e818b051e3dac1cc80468523483c3858f9701fa26ac4cd89ad13520dcc9ee407f82020a3403f428f8aae5cb429b9826845f257c4b0896f121625c203fc0350122062c08e815723ee053c27e80ef241e1c2c72d84cd112617b49a688b7045e157403f961127be0f7c678899e851b02440c5806b16650a1e2c38ded042d04065b78090817f173c50140718ebe0b4a01ad78f0122062c1bc803500e22de40c58379017d01764d495bd135500d64c28559012204740c58285006a0172038c18b00e100d60c5811d06f24b840c3935f00d60794080803480bb062c9af811d06f24b840c381230196017201ac53b02a655040a784e30a360c4cbe980532e1a082402e8083053a51b401a8d74850b0de40c3812300e20e9c1d28f232a7605f4149925a850326b4030899a84df54d43038299300216c40e08e0b0016075cbb7426780c23042130da891ddd0956035901084a71d9ca93879127061d320dbc06b0b0206dc126c6592cad0926cfc915e845f08bc50041ab8dc20a940d5422fa89e26e20e5c09b0395088e0ec89e8843700e4496411789d6045a087c245021d085e03590aa841b01ac951420b80d65eaa0fbc06b2849070e0e181f683ff01ac23e413f80d604fa0f8c06b305907b601690c683cb01ac83d41e380d63cb20eac02d3025073e1048a18839301ac81241b5805a4f920d5c06b05d906a603582f0831b01ac175417f80d60ba20bec06b06bd05ee035835882eb01ac1ad41738ed205f20b7c06b162905b603594b882d301accf44167805a64ea0b2c06b1ba5058e03590bc82c308cc7584151857a41aa09ec2bd1ea904e613e8e9e826f01aca83413580d63ec2098c4c3088d04be0f68f4c825700c4733411985b2384208bc4df0ea504462788be6821f42ec38c40fb8e4a50ca003c0072b4903ce035985481e3001c90840e1800e5e1a06ec353218502e61a98f1c812b10cc435408d80d641e2038d94b00d7002400383531311001e003899680c35304a274047823a124ca56403b801230e2003c06b0012001c01d8bd7001200ec02395bd138d011e023803b10760232023c009027a00ee660823306ba001c030804701720e7c0488233007614740388fb901ba341428e8fb903160e7c016809501bf07447b540dd85c60b843a694172e7a547a05cc061000e037405c80de818308a416a40b980c20244119875f0076001c08e8b1b1ae60e640c380b90256301205cd5292612030402981010171037e4ad81311379037603080910076001c7a1804681a71bac60240c7ad6637bc6c58dea81835b6c3a682e52a810186030944d128902fe14c83a6815f335c6a990d480c3024408e818b237622dc999806131fd028608e8cf929d6053a02ec0d300ba028204bcec1048e4162030c23300c10246add8928807700b401d8bf90122001c016803b17f5024601d8091012d02660048b008123024401d802d13e102461a88091007600b44ba98e512125dc45694091805a00ec5fa80910076025e01683e28123024401d83510132025a050d9d30625025e3ac802d012e6394c298ba0812f2424487934d115e025c5fb989f0e2a23a45ee4099812200ec98480ef086e00b49d48097a89e2f02048c02d00760f8c01d802d17ea0d444ba803b005a0aa448987ef280a24da01dc03b132d019e09181870576429a030cb1b003100ee03084db01220184033803b012e02843ac944d01822c8204bc071012d02460308f7880e30e6c6af82d91f1d018601d806100ce02446af86e105b24bb4c868f8f121213441b18070812f4bfc1728d5e812302441a884ff01be4afc97b4091ab760242030c00900ce00ec04b809906a21d64a2680a10182018456340a186a204841bc818b030e5e7cb5882d705b2053c0b18053006a23e204cc0670eb203045e9409780ce04f41a895bb0eb2294c057863f1465019e033803b000e025cadd883b1551025e00380672b7a3272033c009012e019c28e803b0e4e1d3c37097de80cf001c03383510141019e0038066812f001c0234067ab762a1a01dc009007501160ce8fe8807700ec04b8067013201141a880bf289a2b3205fd44f12364cccc72944d128501161a880451786513c1b9891b123e4bd442785ed26664e14c7f80c7261203bc27f8561099612241d5842d0c76))))) (q (q (q (ReplayFast.packedGroup 6 0x8bc850805d00a209344f989f50676019c0358ff4849b01441bd8a4f045f00b41d241ed864a294a09ec0870f36185472740cf94ae4e545044069827a01a409280cf00a207b412640cf80d20494067825880d308bc034424d827e0e82117c05100a655b452740c5827e4042034c051136d014e0298069024a0954062843700ba4bfc077805116e22aec9728b72818b01a402980c500d6372c984995701de01445a78b7310722d120f6c0b104b10316117806980a603ec1b2806880eb01445fc4069a022014409f901100d6014c28e942f1bd25de403483991c79014e02980752f2a03bc06281ed06f20dec6018c0525ca2b5a062c05300ea5e54813899680eb094c0298121050a01d205fc051027d01d6029807500a22fe41bd83632f4e2fea03ac07500a23ab409f900480eb01d4029406780ce0cc44d240758e5e37842aa805100ea686426f80bf01de52045fc40bf8242053c96a80c5010637b40d48f2280eb378403a851b2e122ce405f405380a600b41178053049a099c1e18ad684cf014c1e1824d2ac22522029c24d00a6440c0928d7280a709340288267189a2bcc625805306c60df4bd38c4e80a70474091804709fa5204a4180ef181e053c029820a84cf01445fb83250e2e01441868bf884b30144886424d827a093212ac02d07510936126825380a22fda126c24d00a209f40b5817332fd0936028977f32b62f02117c12507510776a3989032969061e2c081b10499049e09389f282e72f041b88ad282af014459a414b85fe312a0a2c071015504f6016901080cf26944f8806713e504ae6148bf6824f27d44d2895327b226da07dc051132103765f4899081b3014405540d5878e0f2c25c40d39cb6395c2638e188197478c258865f0a821a4a061cc27262e325205fc1210aaa1cbc3688de081730adcb0a40a18bc62d2461585e11839024695a922302aa020e0098b4c80c34ad46af405d86f637a2028c05d00c2014405f93eb0f0a0d8cbc7959f13350146030805d00a2020c127980d02ad020ea26978f010630c2030c0a100bb032c02e80d50f0a0d8c9f5959f130d017602e80cb00a201844cb91bb116a486ca8a806b0aaa1564bef95bd115200046e790110dc226e40a2814d0352378496d881080c3032c028944d0122034c501405d8ab201c40ca825480a313fc028805d00c25d5437094311309018602880bf00c10176028806100ba093cc068da706c6052a02ec051020e01840388559032a513452e405180c2017402880dd11fe02e4b93944d2b3e26f205ccd5f0dc20246a2697df1405014615e806100ba01c42ac80b9012252941b184ff2b3e0142048c55900e2017405c809080c30184050406985ce077c0a7406180c204f4061406189fe01c4034806112b501a627f80710e4e030c47b8d5f00d2256205cc1950171017606a80d9024e46ec45a978f2436545484b80d501b203ec093978f237622d490d9515025601720abd1bb116a486ca8a978f2bfa5f7c609412b9ffe266a093c0d901aa049c095807102ae05cc7878ad682e74fac566415780e22b2a095c07112b213fc0389483128d049e06a80d90516369a07dc0d901aa01c40ab80fb237622d4bc7921b024e4fac67993a319f5049ebc785592b7632f453440fb820e01c407d812702564fac0b980f72faa11447bf41739442282a0abc24f1b4e60341b180c302974e8cacf978f14b104ae0388a1b2b722baa093c4ff00e256eca418a0a81b30354093812b01b2052c8dd88b5243654545e193eb13f656f44fc414b80e2255206ccfff01b204f2095c06b237622d490d814b2a2a2f0c1bd80710ab204aa0a5c0712b76285a093c0d5019646ec45a921b2a2a5ad406591bb116a486ca8a8127029626ecade89b8829703540a591bb116e4bd445a884d2666192c152834f132d052e09380d5018646ec45a921b2a2a5ad4add893b2b7a24f2093c0d5024e5d54bab8fff0dc204f48dd97df116a486ca8a89ba827b5d543708fff2ef25c64bab806b00e215644ac89491cf60d8c000915f2aca3f04466412780d60af427f80710ab2049c06191bb116a486ca8a8051025706541d2405186c60dec9d1805114f1049e391806b2a4e511c38094510b8a571412985190c220654c1f4101859a3c6a07dc0712f1e2ba206ac0cb289a2662030c0611291032e0388944818746ec45b92f500e2501450440bfa89a5e3c4d640a180e25e3c565405780ae134a048c071012224f44ac8a0306ea4e8a048c0712b76248ca25893e80f706b44534071804a28b2033c5df065500960488025051a5e3c9c740538066014a01ad6af1fe50096048818b004a400c146803500ce14240388281063626f2038c8e3269e0d8c5c383a706625f5a033c091006a0094146807b00ce062c0388c3118a60a9c8088ff3027a0d543394071812200d4012828d00f6019c03884ff04cd019e0c58d3d023a155c28e95291d0e35bc0b980fb1c162c6c67c826f00ce5f3480883991ce5020eade8c3280f70244012818b1ae60a5c0be901080e3592c5e24053830e032c06a402581620244012818b023a048c9708053008e052c6b04053812200940c5811d25c200d4038828d020256bc14980a102460acc184852d344e055c0a784fd01de042c005803f007a014c03d821d130a58542d1962280f7075c2bf85870e1a3002029c55908de) (ReplayFast.packedGroup 6 0xc337963700d60bcc15a8d7f054e067c7f9424d8682123c126849513b9093624789da846300b49bc422fa17e3ada0ffc72310a507c632e897483db3f547d7823b1d190796360816a83bb155c29f41d584e6413c4ba41cd800605f20dbc57f184506ae88790d9047245c20d0c0032579031e1ce801c80cf000c4ba80c7073e019a063c003018e25d20cac39f05a9062e28e92bb2db5061e742827712e905ce22786ee82d709e451a4163b2d63eba09bc27d026e04f20acc1eb1281055e0048c5a829730541988b588287051c808407f80fe44948968699225d01fe03f86a30d3a44ca03fc07f224d04f68ce86a10d4e469a09bc69f0d52468a093c1cd3039033e0ff8127026e00647018fab202a0a640674137824e000c94d8d790532398a093c003073236540a1411380061f3a080c1011e49043613e839d32fd03867d7997f046a3f52067c1a12df1032e166903a80f735e403d8e02818708fc86240938d1e18e203dc09d29d5010e8c38043210d019e7d79037048e3a32029c1211c620c2a026c8dd22d1000e07d804d0006014c9ea855900f5014e03380fb031e013400183552b3a0e2c1d18293010214549ff99d700a502066d5899880a711ec8b380cf020e206419e914e80072654026800301f6019c0c793eb0ab2014c4a2407ba7d602aa03ad4692cf900969db82168007000c0128067031e2512012c06700ea00940ca4003930e26540b5807500060e2c03d8327012501ee8ec8a56800701d4033804d06aa1e143b38363073a56142a181672fc61b8433186531082608452186fd0b16140c001930503ba01ec50f4075809a01449ff899080cf41540264053933226449ff93fd125101360298293009a04f403580cb00ce01d408980c32bae1b8452a8ec715b1019e065813d00a60a4c033807504aa063c76e838b035a02041059653026d032e09e8053052601d408680671dba0dec0a5806b030e06b409380cb01c260240ab414b80a6043409e806b1dba019c03a81ad0526052c093410d827a043403a413d809a2ed403a8053052609540c7804d15b2014c1498075005a04f41d18363326904f6033804d14a9019e0338075809a01d208fc5870bea1c94cee40c3805a063c83d404d823e013401680530526030c0d6813d03aa4284bed925d0322049cc0481b7019603840abd6950462195a09ec0530526013408f80c302ae06b4016977f074606441bd81270296145404693710df604f40bf969532ba056431686550cad05660c88053035a00b42a88293177e09cc8d291b30bde029ca82413d80a60a4c026802d023e030c0d6977f03220e8c093814b0df6055c1bd8515011a4dc4d35855103b208cc1c68303055e5eec0d3815f308604f45df82732cb21a442f780a70a8214fc6fb8dfb1a02365c6bb869b335504f6316813c8297014c149977f032206b4c048f8901e65fecb2991e30295055e0c781e48297537cc0d41278352063468c8307060a0c0c0189214823f014c06181ad009a00b4149977f074606440c7811f024e594c1c5813785261c8ca958f3b29bd049e149977f031e064401683a3035a082c1c58081801e004c1498723010254aa08fc04d0186043602981ad050e0a4cbbf8191300204dcb29952b29be00c430491e30219044e0c88254821b014c0d6829302c65fccbfd8216819f0ad4c1986db0e9d030e029804d052600b41d481910dc502362fa990280e754dc3a94067805a014c149819107510176039811e809b0134061805305260174033808d01b101760678051009a030c029819500ba3ab406c81ad0295033e028804d0186014c21b8fff1d5a03640d6810d01de044a061c053009a01440618127019e019c0d680c502970564086412780a6030c0d6805102e6049c077810c80cf0df403340c38186014402680530296019c055414b80a20df405540c380a22f04569933d130901360268053035a3b741b1810d01de030a086c10d228e0a94370818c818705fc06181a8827b09c432a9658824f05cc0d6811383e205fc061c6e1054a5592026c0d91b8a0364028804d0b22049cbc88aa102260c640614127829629d2026c051009a4e3c07e81272902312a093cf0f17ed01360288127181e2b940268c26824f5e4452d40cf8526062cbbf40698352039c0c640679dba369a029c95d00a6019c016806b073e0e6c034805101b23714127967b0f561cb406f8251175e1aac8b396c7228901a60298067073601ac0348da701b101a60338053005a01a4035802d00a204fc6e2812680cf033c02980fb031e06442ac813d02ae019c7d695d312ad019e02980fb0ab206440c7813d02ae033cae985590322063c0ab80671331055e49f8923127a4b94bb880ef121202acce881ab26d504f6067805301f606441bd915f2b2a24a419d8994824b064449440cf80a603ec0c78191024a0a5c1ce813d019e680c5e4961d22f104f6092839d2b2a064409e81571f5a2f120abc191340604f2092c18f0322055c28a8125285e1b8449481ed1d8e2b320f6c113064650f20abc1911252055c8af4125824a265a09eca4514aa07b45298a510bbe04f48b691e3302a528c525415786760c8c4dc4125930e25149ca8998819f29540678a44804b00944c840c597f60dcc5e04069804a062c527405380a6049412a815680cf4ff44ca405380a20314029806906f6)) (q (ReplayFast.packedGroup 6 0x25d20d6c1ad12e906f611981bc837708cc14d41b984660a720d8c2330451061614a897482fb08cc337417b846619c2091c27b12e9044e13a8974820706c44ba410184e225d2067c2330cd50316119817c818308cc0bd40bf8cce25d203ac07512e902c66be8d89046a353203dc0ad12cd015e00180570b625cec02480010006012402b85b12d863bbc024800300ae58842d8973b016202fc9ff89751ca6457c8738f87047e04cc14e807b230d02fe00180570b6206f400680490182150c05f40c18092000c02b85b12e76000205fc8331d9d02c6024800300ae16c40de800d2d8625d405888331e8d02c6024800300ae16c4b6180be80af015c001922d018216b40de803d001a3c6402489751066022a02bc003018216b40de922d007a02c40fb973b1e3201241f68057018a14ac067819102024f3c0da86bf0205009e013896e8207000c4ba806334fe67e43cd8e4c8203000c14e40cf800603042d6973b00920002062c049018216b4001973b0462000202bc39d0006078ca238fa900ad0306024878e817f5d140c340b18092000c716408b9d2e3d7403182371e9e131c86e407b8cb66a22024c06b033e019c04580b100ce01240cf806b000625d4060807b1a4634847cf80bf1af24244c0b40bf833e3484691800312ea35fc05d81cb017e072478d99950f0e1e04c118e028183000c4ba8531056641c4c0b407b80ce067c6bf80c11fae0b1c1628fe71e421e1c03d40c1800625d46bf80670092067c120996b033e000c4ba807b0f061e2c05f9817199a332c8eb40bf833e01ec3c1800312ea02ec0e5816d04b6349c952407b800601ec4ba40b180d6371405f408b800625d4b488ed32032330a033c0c1011602c46bf80671a810306045819f1afe01ac06086d7018a4dfc08040c581821b5c2c48587011602c41cc819f000600b402880cf1c8608ac062999128d627ca067c0c10dae162404580b1033e000c6bf806b020232fc11682a28183022c058819f000625d46bf806b057260a400a81010f0e0302045c0b100d6000c0dd81b93196022a062c00305ad02c603580031da6067c6bf9071016200dc080922302c502c6001829d000601ac7698d1b0092067c4ba8113019e044c035800320e2001471d8399033e25d415986ac8093067c024800300d602c41cc81031da6048c6bf40b18006012405d819f050201ac769997712ea00b40c280b1020603143c38455054d03160628b2c8177000c05d4185833e01ac1bc8b788247048c0b14049833e000c0248399030a01240cf806b0732048c0458d7f04aa01240cf806b0732048c001897505aa022e00189751afe01ac39d82532d2262dc6fc826f047e0962024c00312ea35fc0358049245a5a440dd81b9316e43b480c8583001e0ae4117808b050a09cc7a882c9046e3662024c19f052e000c4ba80491af10a5e0cf829685db01c44b540c580e20312081d071006e53acaad81030136685a091c12316f20aca175cf5d00c609147c1917b098e4612133c00304ce25d2174c6330b15099e1338f44812f4274c79823d012d019e3c3806681c30d8c07042ab80065d120c0c18107150a9e15582a6852f000c14b42e580063acc4ba42e3862e0cc461d42e1857a02aa16cca23062e0ca41978a6c85af0b544ba42d181ba45aa080c10105a20b2c73c42d1a0020b447d0410182023cca169c1cd02e90aee8da8d40856f0cdc38e8b5c855f0abc6e042b18332400c0cc8034855f35941668dfe8197400c0658fae825701ac016812a855b363ca448d088557000c4ba9045046a426c84784c71e890aa682282a7046e3c1ca378efa854f43ec6ae8f56854b35f46cb823719cd0a8e1cf800303da25d214bd81712e90a4ea1a81068523097c10196c2851f6284335862721e1031e1cc8003018e25d2146c771210d08be1468d99045e131c6f8428d847208fc76542538006375205ec0bd000601ac6ea8279000625d400c8252821f0a3414782c1021e3d22147cdfd1d5d0a366c38239047e0b04761428b9b520a14160827284df09bc1459141059245ba145c26f059e0b048a94285a2023b5c11b90ca84a709e4129903684f3067c0e642739b0e3d4a137cf911eda0b0c7bd42579d2644041208ed6817b02f40cac0031afe05f205ec257032a01ac00180bd24463d6c7fd4267acca397a12bc25300cd0656129800312ea095c1338195174d099e03580031eb632ba12bc2730006489c137828512ea094c13c979f2d4e095c145839f04ce00b4114822b014a05f43c4853f09d26594840824d1a650a2e27984f1061e0a2a12bc2571ee10a2e129800312ea5bc427742858006489c016979f2d4e0a12143cd551aae14fa142c48321020934849428180064a6a137c2670006094c4ba839902fa1e243c08279050209bc94d800312ea09de74982771e8909be0018975073209e4913825719a209bc78f42818006489c6a18d451e3d09e613c825705020a1412383611d890a1688082bf22150a061208d8284f337cc6a84277858240aa139c003326d09be6a19085199d099e5dd800300d643fc1144139994604e471c84ab1dc20b1c74a4253800619bc6bf87872c6e01ac12982b93052003cbf78ffa84a7094c00189750cde35fc3c380ad1a8201acb09868904b303f473242558f0e3502129c0030cde1e0c016825300a23114c06813e84a7) (q (ReplayFast.packedGroup 6 0x54742d3818700f6158c1bb828b30120bacb4a81b080f7000c11286c8803f01b40019a7503221cd4016829900f61afc13d878f04c2007cbd791d101e2169c0de8335007a018c11f81c481e31cd4bd7802d02d60c84b4a80f1021e261203dc299000601ec140807b066201b40019a7503221cd401680430c5a0bd40bd96950b9203cc4c240878b62602419a407b86620e7414c806d000669d40c781910e6a00b4124801f010e01ec2d8861d0e0e34446f68351304a3b94b0e8dbd03a21b940f44331853201b40018191005a517402b807a851b0a34760407b810e69d40fc807b1ddd0c9e2a18003005a0cc213dc29900da000cd3a802d0d7e09ec2a180570f260a9c0b5427b85321cd400f8e5884c3092435f9186803f01b439a8003005a007c1a886bf2fce092200fc4b3000601b4d3a802d04c2007c8c342618006061c09186c90d9a18cc30485fb0669007e001806d34ea00b414c801f1db608fc12390d1050241d200fc00300da69d40c8802d04c20a641ce84b3279e14ac001806d34ea063c0c8802d06760c9c00f8ee52df26034597401f8676007c13d86b9001a662c8fe99f8803f1b1419f85d91676190c00f8b68870f05f4d3a9a890c4a3baa1c2c25f054e4b0c0d8437d8b5264221bdc2a70f250a2e2c2858905150dc63b7837086b316041ac412f857a17c2010c021025d086e10d8002841b083405f4377922e000a1bacba702250dce190800286df1b5c2c5436d84722402174c1e7117d037e0ec80de810b1ca404241019e8e0402145c64d044751a43c9412387ce048a0eacd7d1b1208e46e441b5830e0c340ea406d80da2fb44ca406d844606d40364223a762145c494410f805a1c2c79f40c584461aba025c0c500960bbc006806b063a0654134878704ba6514145404b85d218ec025806b063a065413485b104ba043a199c07118c90ba6177800d07c2012c035831d04d20654199824505d10cce13a819485d33b641608e7082c33b0411c8f04809701ac18e816100950b7e66a8d851b6d0586035878705de16c4c84800d032a0bd40b042b78b8a0ba2157c32d0636092e0388c3884470af411182b6835f00b4157411fa8220cca07ad5b90329026600180f50dc2065401680fd023e13fc04c95bf0075047ea18819481eb017400181750df20da4a24872700d64bfcc148e472e3a03d2071c2e703be055202ec06b06d2038c02e836f06da512464582df34710346035944930650176001805d06d201ac0ca835726d2092c1c3810701fa3ca202ec369032a06bc08d936501ce00d40d7836902364d9407291db344e005428e805d030a1a5407180bf00d616c4102837301a20dd4c82811f0daa04c469b8d251a565afc67643758f1254e408886c686e702fc1ab8e6b0cfe1b1a0d7c3690a3a01740c280e300d606bc110807906e506be1b4851d00ba01ac0d78373802e43fcaa1436d81c60da405f836d045e16c41b988f506ea3f844c9437580d6000c0ba87891c2e0444b6d43738dc20dac0ca80fd1e5e3cc479086a526de29421b6c369006a0652071c36901c622cc1b640e386de0da4035819501c60654035814f175632ba071c0e3006b00d480140e3835e2eac08580e323b50dbe035810706dd0dc62aa91fb2a490dbe1b4836d832a03f479a4369805a000c0cc42af828e0672149c9bf075a27020f8cd41032902fe00180bf03e205d2128ccaf0329058e016819902c5092e0049712817f02fc1694231a71614fa05fc24b0462000c05f825106da06543c38ffb00d63504c14858726fe1cac149836f02420edc07382af21fe042c0188e5106d2524c3bc842125be2d0c0a2995c86d361641b4436f9ff60524065436d832a1e1c7fd836b80d6041a1b4c221145d0d9e016836580122d620b1c16303290d861148301003106560ca806b08690d7e39785550242647c28e8e752a5a19f46af93510c4602447b3435da7a21eaa1adc5ad019d04f62d68232826f166494c407f80fe04dc352813c86b3161420c91ce86af000c0ba435580e22f3a097c59307ba04ba1a9cf65220a0b2489d406180c24dfa119c23325090d461198366851f08cc147434f84663b4a1a6c2332c610d2e1d88974868f66bc4ba4003800625d217ec23305f9060e1198182868b08cc1a54343846662821a0c233283d0cfe119894a800b08cc002404f8466013a19ec2332e75072e11981ca867308ccc80421b8466086a19bc23329d502ce11980b2866b08cc764433384663d6a198c2331d7d0cae11999fa864708ccb5e431d84663cda186c2332b910c261198dd4860f35d44ba4305846641c2180c23325350bfe11985fc85f308cc46542f5846620ca0e4c23303910bce11984f685e308cc98842ef846669c216bc2332a210836119820c85ab08cc9cd4135846604d2163c23333e90b161199866856708cc30142a7846664da151c2332c3d0a7611997ee853708ccc17429784664af214ac2332e790a161199742850308ccba2427b8466487a13ac2332d7509ce119955a84e308ccb51426d84665a42135c2332f3d09a6119962084cb08cca584263846648b212fc233244d0976119922084ab08cc92542518ca625d2125c26b12e908d61368974835f06bc4ba41c184660702118c26512e908be12e8974845b09a44ba422b84be25d2114c26312e9089e128897483ef092c4ba41e3844e) (ReplayFast.packedGroup 6 0x28542938003336614cc005923d08c2370c219800914fd01decd984eb09da0c44005923d00ee01ac0ca82c7015a36c466a8cb51a1a36d421983dd01f22a22056c0ad0632036c06b8cd281b70b0417b8d0681af002c91e8d9d1966368421983dd151102b6005923d015a036c07c82c101ae367206dc00b247a344c68a8ca708660f7461e40ad801648f466f8cc701f2035a03bd9b309d613b41888d6d1b3636b417b8a15001648f453880d7015a337a020c22b2c0a002c91e84eb09be01040b682690ea237dc6d68dc31b8e373439c8077021e32e41ee80db16c6080c6b6410f82da043a03bc20103d632e40e78d6c808308ac01c800b247a01dc3eb82ef008101de020802d02d20d84cd98075873e0672020d605001648f427584ed1b5a20746e18d9b1b8e16c4c228291336632e450a83111ada0f7417b8a6e803710bc005c00b0036068492b401b8016547427484df008208441078409095a006c03582d5045d0106020800b2a3a373c03582d5045a02fc03a87bd043d01d629984c30a4e0fd403b834708bd0106005951d09d2137c1018207040a630c20484490082000c16a806b00e901060058205008204d4cd981a1183504d6005951d09d2137c1038205081212b4101819d0016547427484df081212bc2248041098604146948d2d195234d46818d3902661a94528410fa3ba34ba081c00309d613b41888dc31b5a366c66c8d6d08660bdc0048c3481e313ac26f87511b8637346d68dc719b235b4219873903d62d9a04ec5a7026901d666c84a51b11002e0d080f1020662fc005803300ea0a8c14e8095032a0baa04ac2df03ce062c66382cf19c901d6078800b175601d41138d7d31e262fc1e8809480eb002c5d584c109d6137c13685b131d9002e03a8003001501d626f84e9080e027411a8150801762fc087817d00ea0654c5f810f2f66137c27484070b4e1304386860b037e002c14582d904e10a2eb8e911080eb137c27484070b4e1304293807504db62fc40e415189be13a420385a7317e1304178860b0e1a207203ad9310e1a17cc03a410f9b9e137c2748407317e027411a800304d9025605f8003032a1304261817505721dcc087815102f6187c04a426d805a09b2138c0fd1a1909b627691f9033908d61788609017a03020f3c2df1a2e0b3c6fa418b8c76091416f8d09059e364a0bdccc719ca0b2466941519a2e37d41648da2821f378c68982c91b39040e26198c509d2137c081840708061b0c163821100060a82081c169098605444c240f189d2137c0789605045609c420340f1813a02ec27484df01e2101c2d382b3021d03c6b09809d07a214d42938bab266e69d4116817b020608140788793326103c629a84eb0a4e137c3ca8dc71b121d449078de31bea1664078417b9756027401c9a75045a4cdc1e881bf0afe362496a9613045a613c6e38039037e163429a85270f2a03c427584df0ea605ea078cdf50d4a03c467f417b80123062078cd6d1b8e079c37b409d898613a426f817b034203c401c9613063a0d3c15985a7080e0f24138807d002e042404e8d7d0fae08e415640f1834205ec07884af0a661304274852709be118414e826d0066101c16385f70ca2062a0d0c06b1b9d062e93a82a482fb34c469d84c71a0505ee2998527021e118405f8dce821f08b46e740f18a6613a429384df08b2116c2018401052a08d2031c2110ea500866e7819502de05b47fd40018516018c1cf81a1017600040108003015a0a2c031839d031e06444a79a89021e41b40789a7f2b2a573c37240f180060a2c0108191351202b40c7894f01e2018a087c0210516000c0c89a89015a063c4a780632ba669fc078c01f021e32b437240018006000444690de80c7008400180f1005a0144479402183420a2c05d800305ae05f401086b50c4e05ec0cf8f4680430a2c13c80f1000602ec0d0828d02fa0a2c1cf839d05320b5cb448057037a002c010835104c6074413680070c3a018a010c2fd03a61afc131888d0d8210140e8826d0d2a56a40c582dd06160bfc17a8ebb1c0e008475b42ff9d463a9c7548e05040236f217ac79b1c1e0d24704417d800602f40d0828b017605f41ce8f4682fb000c0be828b01761e1417a818f01023bda17ac00302fa1e1405d8ef7132201c4040428d83420a2c05d8003051a02ec0d080af00050b5e2d681a10176000c05780030b5a068414580bb051b0e7c14642bd83d201a40738c008517068400180bb0e123a3213dc7a731f109860e592a481430984c54949b0352101405041e9835207a2130c2bd2c2a4a8479f41e99e7e261200ec01d000507961a18627310a105c17f40198032602a0e8c5ad007a06f2087c00302fa1e141ce810f0825048e86f8002821f05f416b85a902ce11da043c02d0a860dea00fc01f005a0ea4036800334ea021c087946b0d7e151a087c087003e00b41d4810f0d7e51aa087c01f005a0ea4043806d000669d4b1e82990e6a51acbd785a7066a54c2043c01f005a0ea4036800334ea0a6439a810f00ae021c0919530821f007c016806d000669d439a810f0246010a0e2c9d70c862732091c3512fcd043e0368003005a3e64d3a832703ca040203dc62d0b5a05ea00fc735003e01ec016806d01e3000cd3a82971e8d01ee016806d000669d40c3807b044a1b1a03dc19100da000cd3a802d0246)))) (q (q (ReplayFast.packedGroup 6 0x13ac0358073272e51a4971413f85b6631a097c12f04dd04d69d788de81eb0d9c00480f5144904be1a982391bf104ae035884282474f0c1bf812911c9043e02482d2814f00b40ca8003021e029c95a82b1005a01ac0ca8003021e029c95a811780120514038833329fe00ec15796ce814f000c0ca806b005a029c0a28116814f043c0ca8d4100d660a436e937f000600b496b8116810b4b7c15b80a70109045e0cc80ca821f06547fd810d84a2168c03595ac820b00e42d381c081d3054c09080e8803b002400e409da36e0272081d1f902a60fc4b748938813b02740894101801200b41aa40d781ae354207cc06b028a0dfca5482d2811b00240ca802d0119036e0ca802d03322cf2058c06b21fe0cdc114402184fa37bc01081611dde01ac0ca804b1e0e036c0e08583328e02c2010c27d048a08dc8c390f9032a012c8d880f9007a58b401040f9848a461c035827d009646c40ca823721f207042c1994722aa0b0c8b840db832a00f4b16825881af09dc12082431dbe0afc12b40b980a204aa058cee305863b6200cc7bf0162091c00c40b19d363bf411e8eb880ff01fc4c940a18aa2066a04ec0a524250236bc78c64811701ac13240778a3a0232031c2bd0172261202fc05f06520cb418a8b5080bf0b8c5ae831b1695008e0cc807116b100868aa82c91f25007601189ca8033414c11f8e9a800f000c020802d003a1394394872d0e5e00640008173052e008409185a904aa09a48e580070e1d008600c8003003a139400093470e5a01b4c3182970a8215ac37784491fb205cc397872909d6540c016855502ce018c2d680b32d120e74045969532b9006600c801d09ca1cbc39684f509d613e4a818003008200b42aa802134ea00140e58fd900da15048f186ef03ae0d148e6843f111e1b641d185b1043a06e2010c04100060074394801900ee00b401040198032007439787290141006600e84e5003215042b584eb000600b42aa838500be0e743d18187236e06d202fc019003a01b43968041005a0e8c662805e803300740019a7502ce1ca4020802d0032064405883a3030e06c418488d9013902c600e872d008200b4058801f198a0922058c0411329006600e84e500061cbc39484f52a06010401683a9074a15ac2b7951d04f614a405882990422083c203951b0972121cbe2826b3102041400c40b1800669d401682812a6102860168063842e04bc4c24021b0121c1c48b85b102d5007601680630b020ddc020801d004216c42d3805e8043000c01694ec8033000c0168018803b000c14b80630b5200048f1806d1fb216842d685ab00060104016801d020228fc0028305089e1434050401d80c616b400085410cc23f64a818041003a00040018555060a111401081cb315214fc079824e803b00042a0806d00c619842d685810afe000c00e839d0f5e1a3425181e4803b00b400e406380c60104056c01f1329018e03193cd06c604340318543008200b4bf1800123c64fec96f8003052e4fac9ff87672a06155405680b1061a3d1a058c34d01620982056c0030022069c9e1821f00ae02c41958100813b5a5400340638006018c4c98997005a6382031c0cf04661dbc3d4405f8492265200cc14f00320e1a020c02d0a2a1c8c020809d00be000cace81b90306018c4169595051e0e740b5977d34e9017e3918515013a0104150805f268e1d4c305980701ae01dc01680da80bf02740208515005a0a8402f854327c5017e0208515013a0a8408b95250ef206dca07829f2f3a1c8c0168555026a017c081877b01f205e408785270a8202b427d85cd0e1e494c66e81ad217205aa081c2a102060e040c9947b28920484c838fbc826b14542b795872079045e391876d0ede54843a940f98a2a027407c979d00821c8c0168555281e54940bc8177036e1de4c7b800b022e639cc9882b7313605fc8d2816a821f027402082a10e461454ac34103842a1d4a07cc7230c2e1d4a06dc00901b62722078cbab0ea5036e00484db13820a4c31e917a81ab03542eb409d813a28b203bc02d00ed035e28a8723238e5e74020934721121be4bf840ad808214ac0b89524813b010439185150006567404e91c7051d027600185150306540cbce8723005a1554172818703aa06d42d8821b34ea072c04f87530bea150411840778a865f8a020c06d005a21746d38041000600040c19a75030e0e74c95404190ba261403687230a2a00b4020980700ee4954494810701f23e04004829280ef21746d3838106be261401689290326041c47340418e464d42011ca2d00a21e6409f401b8046337c671842d19c1002e6e7800b008205bc00d404180161a246e7400b8986010403b800b247a0274293881d0a6a01043c9845c813b010403583b680ef00f416d810a808337dc0208077040648d46be8dcf032a08bc179873b047e05ea03bc4c300ee00f404e806b02150276020809d001648f4299852708c2040a04ec0ad00ee13ac27683110a66149c005923d008211846b68d9b1b5a09a417b8cd91b86373465c8433058630f460583dd013a371a056c0770a66149c005923d008211840b4820f05ce02b414a80f0815b05a4005923d020501de2998527001648f4020846100ee05a4107801b0b620cf408140778a66149c005923d0082118403b822f19b201042998527001648f42308077045e) (q (ReplayFast.packedGroup 6 0x12c00d822700ee0104035805f0d2243fc319802300e209fc039807480ef006c038822703ee39f2025c01b05a6017c34887670aaa012c00b8227017e07dc035878931d6027203ac04b002e006c0018195001247145ae40738036089c0fb800304320c0c0b140718096005c00d8227014d017e169876730be006c3d4872d0096005c11380bf03ee000c05380df0d8e00ecc0081a48097006c1698003032a01ac016805f00e21d9c13f804b00e6549408b40738036017c035807104fe012c11381950d2232fc657407180be01ac0a2405f80d6041c016801b0006065c113805ba6ae0652025c01b044e01acc198040807700ec8d591a90d3644c200dc2970036097c112826b0182012c48b81b106020a9c052805b0532043a02dc39f017a072420d845f09c257d402d85850b0201ac1f9966f00e61d4a025c08b00d6094c0f8401b81820a5c00d402380d6093c1ae401b80360c0402f804b032a008c07e826680370c0402f801700d6065412f82d3021e149400d95350e9a041c05e86010bea02548e7405f85a601ac48b8265054e0c24b37805e80c3000c03581050e99017e0ca8bbb00d6047c09c4041832a01ac6a0937f1ff500ee8d791370d2e1a9489c4019807600b4020801705b2006407c80f5032e3fa49ab81fd03f604ec81840418076065407e8195005a00240468bfd029500ee004915f007603144c2804100be462c1678f870346460c1248b5d0402050c729405f85ce48643e940418076457c4c290870596017c7c3403b930a00ec2ac807110a2457c0208061231650d416182cf0e42452c8da8f8680c3018484397eb05ce003c2384061857e0b2c1d9914a808300ec2ac807110a214748af8d5f0242038c84382bf0596452c0308f868077373c6e9915f001202ac0208723182a0d9418b832f00762a0c6af81210a3a038c3689a0080bf421c6e78dd322be002406280750156017c397812100ee462c1668b41182a680428b86d080bf017c6048b41064a305a03bd15f018a373c6e981210e5e4ad47b3914b0a2e0afc0a58c2680eb03140049011028e394c0fa95f716b901262d4804880df00b42a18222809318b40674047800e036201fc5150de500c60ca92b526ad006600b81950032043c060822f26ae008e00b836a803300b403a401785a6005c024807705a601ac00b80190046047428e804900621c9ca2486d730520edc0818090806301acc1940238062011c28e80231f72005c035802d021e01dc6ad8e4703a6045401f4031802e043c00c8077006201ac0ef8250808f008c00c936905a5008e03780170542005c016851d008e356c00c82e700ee54640168e510012008a03bc01901820262023c019002e065403581df00ee000c04c8caf006304742ab801900d6005c28e81470062306c02380c903fe1d4a03bc017032a01bc0dd82f904e901be00b810e80bb3c143528f00807f0654016800900e2092cb258c66803714b475a4019802e357c28e806b032a50d43a694170e4200640d182ba80330654035815517560ad45dd40178a3a065400c80170e9a505c0aa82131ff5005e1698019003600fc060805d0aae02fc03c807d2a8e01dc28e806b0f124bf43c086ff0df201bc076801702ba107c0f1863904a20444078406f8a3a01ac15a82b902321c9c20e8130807f00fc00c851d032a01aca8f947b023a046c02e8c8b009632ba01fc01b003200fca8f811d0182017201fc21502d200640ca80d1195d006e00c801b073e686c47a401b8006006428e819500d6012c16987870f02067c0749365029e5eb406b84f300f20cac05a401980360064169401b80de06540358d5f286a1d34390821105750066037806b005a1e243c386ff1c8e02c400c853b01ca03ac945810b08c200f40188bdf003654e4b6d80bd00fe61d401f407f8f121e1c00c853b00de02c403580e525161184723810b007a00c400d953917be00b406e403f8a3a036ca8c81771cf6007200dc0770e4e1d1cba4401980de1e243c080b10f0e01dc03592fd0032106423098bd007e67c460d9782803301bc3c48781016201ac72386ff0f0e01dc97e86e101de0654016875517be01fc10886070e8e02f400d83cf096a070c0428019050e0dc4a4b8d9f057e36ca00dc553083a14fcc3a801b02ae037487a408597be01bc03b802d079e12d40e180192a9207dc04940198a3a01ac299852f0c6e13ec00c811d00b901fe5ef806f0f1214743c080b10dfe1e1c03b806b25fa00b4a2487532a5a13e427584f1022214fc31b841d00fe02f425a81c3003201741c1850b0311006619c801880ff00b40f0406f80de0b4c391807f2a36067c00e407f85a601bc390806b0e4e46d403b819500fa01e404284f109d601ac01687470f124bf43c3810b01ca47ec1ac86c7097e01fa042c74d04263502037c2d333e214743a798bd2a7201dc035878925fa1e1c3c090ff00de5a3c0b6803708d6039404291db033e5ba41ac91b2810b59640a393f3083240f422c406f8a3a1d3c3c0878700ee01ac97e878933e262f4a9c802d00de01e4078987531ea306c0858375017a037407280e70c6e077406d406f80d667c428e874f0f0201dc97e87892db618040a8819f018202642ab8085007a62fc085815b00dd021628e874f0f0e1e24b6d8375010a00720a8c06b1c8e1474a55951900ba012ca95407389e2) (ReplayFast.packedGroup 6 0xac01f9734805b011c00180bb00da264c016802733ae14544b88173005100b600891e300da1cd430a97c7230500ae0088065005225c40fc93bb141900a600898e0804f02ec7ec91e3004d008e0088fbe804300443c7401d8022404200bc0170e99006e00894ec802f00443038017050a07a401b801b003a004415e81e900c63f1c084401d8022063400e94350e42283a00ec011057a62a40f4401b802207a415e8d5f315100660088e52802f005c0088042802f00542fc8607037a00340d8401580223dd2009d98b068100460088279002200b4080819880230044009819500d60b4c5168003014607b43c3829b200640ec1678f348027004c008802d0032005c00a80c105a608a405f87731faa38bc7d78fe930f640dc7f2859b0ffe202440b87c12c824754b338f110d4a1a6c3538423206240e4b2d9028802f03041164015803608a400c802d0332005400b8013014e394411082ec8037030400cc27900060c14035968f00350056035801500060c1494f801b00d600540018305253e0e7c0cf8019063a584c03080b9004500660ca806b00323fec1be8cae8037000c008819500d6028cb099356802b0044035802d033a0dac02d822d2c26028a009c01d002a004c0d7801b005e0654035810b01ce00d2009c013003a0082009c195003632bc7fd8031017e0054114801100d600ac86c8dbf20fe443c8b8861f24460b4c0098781005207640f9949b007645b2015c031017e006c0ca802b21320b2c7c9402b803a00cc0ba801b1e8a0054018822920d2358c0089059032a3fec65780eb017e00bc3b987890f02046404e80b708460224221916b211e00ac2cc813711b6237c40b92312c820ebc78983d107ae53ec84a803b802e0432019c01b032a3fec00a8031045200441658f651eae34740f7861f05a61e04014c59b032a006c6578ffb006202fc00a8229005e1dcc3c48119013a02dc21184430c9200a409a4031803a0302010c55719b6028200dc015002201ac11681692c2606ac00a822d00d6584c0b4831d004606541678031003601ac00a961302d208b418e801d032a3d9401082748063065400a822d00d6584c0b4831d00460b3c161801d1f264554010c05501ce69cc08f401b832a0054116806b2c2605a418e8023059e0b0c00882391eae04fc8674015803a0054008819500d633a47608ee3006205a40198bab1da2006c78080bf1e0a017401d8eab040a5fac783874d004203140a38e8c8077163c30f81fd0b7a0134cc1836d2e621f0445684110c8a1d8c0ac4031802a3b8c0ca806b1d420b2c15f8e711db2039c8458e8c803b0054008806b032a000c00e8ee300623a8416682cb057e3c1c73892251a8d00c600e800302d200cc00d401d800600440ca806b003a0c740b496130566160c186830521fe0ae40974023802243ec8d882392275007600e8011000600641cf80a2803b00740ca8ffb0256350200ec787039900660088e6d003a39ba00ac023000600640ca8015195e06bc01a4015807600440548023017e00640898003008201ac016803106d2155c0ce8017029a01143c487812446046400a804b0106014cb3782a1283624642104053807601ac0118045306600c4001802d033a053436b81af06d2155c08e83b72446012c04194a10f121e0408c80bf0082006405481950b5e0fd41b7916b069618c420e86c50499012e035803b00460114911800f0f12000c0168031033a06bc00880a9017e0064089818500fa54f405f8195005a0c1cc3a82d0808b008c1ab403180760064018403b8046000c00c81951ff606bc0654023803200440548097032a00ec10680231ff608ec0d78fae807702a400c8011015e025c01d8209032a01ac063839f039a1e1c7fd8d4126fe039c029908280830064054801100be02bc10a803b8376019c0e64023802241640ca90fb059a436200cc033015205a400d8357008205a40548033003602fc035803b24ae06fc2c68019206e187c0018045011e1dcc3da8648803300ec05481690066006c001819500d606bc00c8022808b0024016835503320162020c01100d600cc01d97eb21f605a4054801b000606547ea81af1eae0b3c011403b815205a4019801b000600440ca802300763f540d78f57059e0b0487d90cf000600b40ce8017243100ee0b480a9004608140ec8033003602fc0358bab00e200ec89890a3226e16f430f80410b1e012c17d401b80d60a7400d403b8d2a08140b48071214601ac5d591310b7a07640168003017e44dc01d87610d463c548958479097a01f40224071846e017e0018a2c809b206c40b87bb1046071c18a82888097187c11f8423086248fcb6283d1234242cc174912a808301ac5d5823f032a076410288dd2246465c858858f01fe206c40b88d310460564196828880470044035910f21b208dc05f811322e22eac8b686a50046495c0264023a2e2163c352861f03b2081485485bd05d20db41e88423247e5ed2010c1951b1a39c200ec0111cda35ec7fe401b8022008489b80c31da10046008801b00060072008c01100e2006c11381f7004639f403a4023802201c400d822703ee0862008c0230afe160c03882d300be5bac3b3806b025a1a44008800d295e43fc0eb970902461cbc039830e804701c402f96eb0c6601ac01186910022003487f80412e12048c03993c28083))) (q (ReplayFast.packedGroup 5 0x115c00180471fb2531407983053151001e002801f000500160028007055500160038005003a000c10d800b01f6063c036800100760e740228034801703ec0058005000e015c00185ad037a003c006834306b6000400e8551031e14542a091e3194213ac0af925080170014003821b0029001600e8003000e03ec0c8800b0026001400c400b8006001c00b805700160084131803b03a20b14154400b803a03ec0c88003000e005c02b802d0372000c1318023002200f4b4a81bd0b02002a011c057000616c4c0481bd001a002a010c003000e06e400bc0ad01f5002e1b9803a800f03ec00580090072001c0018551008e06cc017819104e60c34d3a809f013615048f1806d2d2a0d141dd8993002e113c0b9804309be00c44948a672f4a04cc06940178006002400581db0045002e07d80470366008400482990016000c1869a75013600a2004c01733ee0022010c0470366005c1ce82030532084400380030a86515c7cc95ff09ca139c013800100de008401b80d504ba11040938180804f009c2518032801303ec0048003052e00fa003c00701f50026001803b010e00240208996806314fc3bf80b2802f03ec018818f002e011607d80070101010e09e868f1bca03348e5402981f615044c98551000602cc0148996808300a44c9401180220baa01fc0111e8d00ee0088186806f00443bb403580223b92018c011074900be00883a8802b005400140298052000a015c2970049009e008854528d2009c37e8790804f0044a3491cb2811009600890110022017c86f801100be009c01881650a8a00bc182820b004a1dfc0158322805f017c01780310cb6009c9bd8037006a05940158260806f00441bc90790252013c18f81b8806b009c9bd802f00be00c433081650a6a1dfc03481a91c7e62a400887310282052496d8ef5073a0c4a019c68f1e9500be008802f00be0a7c77a402f8022017c32d94ec804f0044013802f00be53b432d829e805f2614017805105c100c600894ed00bd00be0178785004e017c1ce80e0804f009c02f402f80be009c00898d1053e017a00fc01121bd005e0089178801328b4036801f005e01b40048a2d000669d4000804700661d7400b8703076a004400080030062071428080350506278a01ac0110002001c01886e10006190c4f28b3f01ee04948084033802269d44f089ff34fe676a004c009003e2622017c0110006011cceb9a7f005d00c60089186805f69d4777402d80f601b493a402b8022373a013c0111de900160019a75002200b403691e313260014013861527790016008806523c601b44c9802d008e000c10d99d70a2a2834002817303f2) (q (ReplayFast.packedGroup 1 0x6c00183010011000600280030002002c07d80471fb201b400680070c5a012419096950351003600080050056000a005c0fb0002001412d8025089e) (ReplayFast.packedGroup 0 0x28b400080050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37639 : (runProg 6 (evenMask 217) (s37639,get4 s37639 0) p37639).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [40, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [18] [40, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [30] [40, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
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
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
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
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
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
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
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
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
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
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h29 h30 h64 h72 h78 h87 h92 h93 h106 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z3993 u8 8) u23 23) u72 72) u87 87)
  have u81 := (R (R (R (R Z3994 u8 8) u23 23) u72 72) u87 87)
  have u33 := (R (R (R (R Z3995 u8 8) u23 23) u72 72) u87 87)
  have u97 := (R (R (R (R Z3996 u8 8) u23 23) u72 72) u87 87)
  have u14 := (R (R (R (R (R Z4754 u8 8) u23 23) u72 72) u78 78) u87 87)
  have u42 := (R (R (R (R (R Z4820 u8 8) u23 23) u72 72) u87 87) u106 106)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u41 := (R u45 (R u43 (R u42 Z2103 42) 43) 45)
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have good : Claims4 f s37639 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R (R Z7360 u16 16) u92 92),(R u1 Z3 1)⟩,⟨Z1009,(R (R Z4902 u8 8) u72 72),Z1009,Z1009⟩,⟨Z1884,(R (R Z5583 u23 23) u87 87),Z1884,Z1884⟩,⟨Z2669,(R Z6715 u16 16),Z2669,Z2669⟩⟩,⟨⟨(R Z189 u72 72),Z3672,(R Z7456 u30 30),(R Z189 u72 72)⟩,⟨Z1214,Z5014,Z1214,Z1214⟩,⟨Z2044,Z5807,Z2044,Z2044⟩,⟨Z2818,(R Z6924 u16 16),Z2818,Z2818⟩⟩,⟨⟨Z499,Z3861,Z7639,Z499⟩,⟨Z1385,Z5272,Z1385,Z1385⟩,⟨(R u43 (R u42 Z2244 42) 43),(R (R Z6166 u64 64) u128 128),(R u43 (R u42 Z2244 42) 43),(R u43 (R u42 Z2244 42) 43)⟩,⟨Z2985,(R (R Z7030 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨Z772,(R (R Z4810 u8 8) u72 72),(R (R (R Z7786 u30 30) u64 64) u128 128),Z772⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z5421 u23 23) u87 87),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2507 113),Z6450,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3191,(R Z7258 u30 30),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3525,(R (R (R Z7382 u16 16) u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R Z1041 u92 92),Z4939,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z1939 u97 97),Z5629,(R Z1939 u97 97),(R Z1939 u97 97)⟩,⟨(R u49 Z2694 49),(R Z6767 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3718,Z7507,(R u65 Z231 65)⟩,⟨(R (R Z1252 u72 72) u87 87),Z5048,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2076,Z5883,Z2076,Z2076⟩,⟨Z2850,(R (R Z6945 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R u107 Z548 107),Z3886,Z7669,(R u107 Z548 107)⟩,⟨Z1420,Z5307,Z1420,Z1420⟩,⟨(R u45 Z2309 45),(R Z6234 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3028 107),(R Z7176 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z894,(R (R Z4830 u8 8) u72 72),(R (R Z7836 u64 64) u128 128),Z894⟩,⟨(R Z1672 u92 92),Z5500,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2549 113),Z6514,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3237,(R (R Z7297 u16 16) u92 92),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3578,(R Z7402 u30 30),(R u65 Z71 65)⟩,⟨Z1107,Z4965,Z1107,Z1107⟩,⟨Z1975,Z5678,Z1975,Z1975⟩,⟨Z2750,(R Z6797 u30 30),Z2750,Z2750⟩⟩,⟨⟨Z300,Z3764,Z7574,Z300⟩,⟨Z1310,Z5209,Z1310,Z1310⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6018,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2882,(R (R Z6970 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨Z592,(R (R Z4768 u8 8) u72 72),(R Z7693 u92 92),Z592⟩,⟨Z1436,Z5342,Z1436,Z1436⟩,⟨(R u109 Z2357 109),Z6294,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3076,Z7198,Z3076,Z3076⟩⟩,⟨⟨(R Z934 u81 81),(R (R Z4860 u8 8) u72 72),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u43 Z1789 43),(R (R Z5527 u23 23) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2590 49),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3328,(R Z7318 u16 16),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,Z7426,(R u65 Z128 65)⟩,⟨Z1134,Z4984,Z1134,Z1134⟩,⟨Z1994,Z5766,Z1994,Z1994⟩,⟨Z2777,Z6904,Z2777,Z2777⟩⟩,⟨⟨(R (R Z429 u13 13) u41 41),Z3816,(R Z7600 u30 30),(R (R Z429 u13 13) u41 41)⟩,⟨Z1350,Z5238,Z1350,Z1350⟩,⟨(R u107 Z2227 107),Z6078,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2946,(R Z6999 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R Z4787 u8 8) u72 72),(R Z7741 u92 92),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R Z1571 u78 78),Z5386,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6342,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨(R u45 Z3117 45),Z7234,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z993,(R (R Z4880 u8 8) u72 72),Z993,Z993⟩,⟨Z1858,(R (R Z5556 u23 23) u87 87),Z1858,Z1858⟩,⟨Z2647,Z6642,Z2647,Z2647⟩,⟨Z3432,(R Z7338 u16 16),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3496,(R (R Z7364 u16 16) u30 30),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1021,(R (R Z4923 u23 23) u87 87),Z1021,Z1021⟩,⟨Z1888,Z5588,Z1888,Z1888⟩,⟨Z2673,Z6720,Z2673,Z2673⟩⟩,⟨⟨(R Z193 u72 72),Z3682,Z7463,(R Z193 u72 72)⟩,⟨(R Z1223 u23 23),Z5021,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2049,Z5818,Z2049,Z2049⟩,⟨Z2830,(R Z6928 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R Z509 u106 106),Z3873,(R Z7647 u92 92),(R Z509 u106 106)⟩,⟨Z1403,Z5276,Z1403,Z1403⟩,⟨(R u43 Z2248 43),Z6186,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2994,(R Z7053 u16 16),Z2994,Z2994⟩⟩,⟨⟨Z776,(R (R (R (R Z4816 u8 8) u23 23) u72 72) u87 87),(R (R (R Z7795 u30 30) u64 64) u128 128),Z776⟩,⟨(R Z1623 u87 87),Z5435,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2515 113),(R Z6458 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3203,Z7268,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3550,(R (R (R Z7387 u16 16) u64 64) u128 128),(R u1 Z43 1)⟩,⟨(R (R (R Z1089 u81 81) u87 87) u93 93),Z4944,(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R (R Z1089 u81 81) u87 87) u93 93)⟩,⟨Z1950,Z5645,Z1950,Z1950⟩,⟨(R u113 Z2712 113),(R Z6774 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z247,Z3733,(R (R (R Z7530 u64 64) u92 92) u128 128),Z247⟩,⟨(R u29 Z1266 29),Z5053,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2081,(R Z5966 u16 16),Z2081,Z2081⟩,⟨Z2859,Z6954,Z2859,Z2859⟩⟩,⟨⟨(R u107 Z557 107),(R (R (R (R Z4737 u8 8) u23 23) u72 72) u87 87),Z7675,(R u107 Z557 107)⟩,⟨Z1424,Z5312,Z1424,Z1424⟩,⟨(R u109 Z2315 109),(R Z6246 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3037 107),(R Z7180 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z907 u17 17),(R (R Z4835 u8 8) u72 72),(R (R Z7845 u64 64) u128 128),(R Z907 u17 17)⟩,⟨(R (R Z1677 u92 92) u128 128),(R (R Z5511 u23 23) u87 87),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2553 113),(R (R Z6530 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3258 u128 128),(R Z7302 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3583,Z7411,(R u1 Z99 1)⟩,⟨Z1122,(R (R Z4970 u23 23) u87 87),Z1122,Z1122⟩,⟨Z1981,Z5688,Z1981,Z1981⟩,⟨Z2759,Z6822,Z2759,Z2759⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z3771,Z7580,(R (R Z324 u8 8) u23 23)⟩,⟨Z1317,Z5221,Z1317,Z1317⟩,⟨(R (R u42 (R Z2176 u41 41) 42) u46 46),Z6036,(R (R u42 (R Z2176 u41 41) 42) u46 46),(R (R u42 (R Z2176 u41 41) 42) u46 46)⟩,⟨(R Z2890 u128 128),Z6974,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z604,(R (R Z4772 u8 8) u72 72),(R Z7701 u30 30),Z604⟩,⟨(R u29 Z1477 29),Z5349,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6310 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3092,Z7215,Z3092,Z3092⟩⟩,⟨⟨(R (R Z959 u17 17) u23 23),(R (R Z4866 u8 8) u72 72),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨(R u107 Z1819 107),(R (R Z5531 u23 23) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2604 113),(R Z6586 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3353,(R (R Z7322 u16 16) u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3633,(R (R Z7433 u64 64) u128 128),(R Z162 u8 8)⟩,⟨Z1138,Z4989,Z1138,Z1138⟩,⟨Z2008,Z5783,Z2008,Z2008⟩,⟨Z2781,(R Z6908 u30 30),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z446 65),Z3825,Z7608,(R u65 Z446 65)⟩,⟨(R Z1354 u92 92),Z5244,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2232 107),(R (R Z6099 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u42 Z2956 42),(R Z7003 u30 30),(R u42 Z2956 42),(R u42 Z2956 42)⟩⟩,⟨⟨(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R (R Z4792 u8 8) u72 72),(R (R (R Z7753 u64 64) u92 92) u128 128),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46)⟩,⟨(R u29 Z1576 29),Z5396,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨Z2483,Z6358,Z2483,Z2483⟩,⟨(R u109 Z3137 109),(R Z7239 u30 30),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z997,(R (R Z4885 u8 8) u72 72),Z997,Z997⟩,⟨Z1863,(R (R Z5562 u23 23) u87 87),Z1863,Z1863⟩,⟨Z2652,(R (R Z6670 u64 64) u128 128),Z2652,Z2652⟩,⟨Z3452,(R (R (R Z7342 u16 16) u64 64) u128 128),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3503,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1028,Z4929,Z1028,Z1028⟩,⟨(R u45 Z1899 45),Z5595,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2677,Z6727,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z201 1),Z3696,Z7475,(R u1 Z201 1)⟩,⟨(R Z1227 u8 8),Z5028,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2054,Z5843,Z2054,Z2054⟩,⟨(R Z2838 u87 87),Z6934,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u43 Z519 43),Z3877,(R Z7653 u30 30),(R u43 Z519 43)⟩,⟨(R Z1410 u92 92),Z5284,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2252 43),(R Z6199 u30 30),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z2998 u106 106),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z822,(R (R (R (R Z4821 u8 8) u23 23) u72 72) u87 87),(R (R Z7814 u64 64) u128 128),Z822⟩,⟨(R (R Z1646 u16 16) u30 30),Z5449,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2524 49),Z6470,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3207 u128 128),Z7288,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3557,(R (R (R Z7391 u16 16) u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R (R (R Z1094 u81 81) u87 87) u93 93),Z4950,(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,⟨Z1959,Z5651,Z1959,Z1959⟩,⟨(R u113 Z2719 113),Z6779,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z283,Z3741,(R (R Z7551 u64 64) u128 128),Z283⟩,⟨Z1284,(R (R Z5194 u23 23) u87 87),Z1284,Z1284⟩,⟨Z2089,Z5984,Z2089,Z2089⟩,⟨Z2867,(R Z6961 u92 92),Z2867,Z2867⟩⟩,⟨⟨Z573,(R (R Z4742 u8 8) u72 72),(R (R Z7681 u64 64) u128 128),Z573⟩,⟨Z1428,(R (R Z5330 u23 23) u87 87),Z1428,Z1428⟩,⟨(R u109 Z2320 109),(R Z6266 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3045 107),(R Z7184 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z922,(R (R Z4840 u8 8) u72 72),(R (R Z7851 u64 64) u128 128),Z922⟩,⟨Z1769,(R (R Z5517 u23 23) u87 87),Z1769,Z1769⟩,⟨(R u113 Z2557 113),(R Z6542 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3263,(R Z7307 u16 16),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3594,Z7415,(R u1 Z104 1)⟩,⟨Z1126,(R (R Z4975 u23 23) u87 87),Z1126,Z1126⟩,⟨Z1986,Z5705,Z1986,Z1986⟩,⟨Z2768,(R (R (R Z6847 u64 64) u92 92) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R Z348 u72 72),Z3794,(R (R Z7588 u30 30) u92 92),(R Z348 u72 72)⟩,⟨Z1327,(R (R Z5227 u23 23) u87 87),Z1327,Z1327⟩,⟨(R u43 Z2213 43),Z6044,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u49 Z2902 49),(R (R Z6981 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z613,(R (R Z4777 u8 8) u72 72),(R (R Z7726 u64 64) u128 128),Z613⟩,⟨Z1556,Z5360,Z1556,Z1556⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6320,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3102 u92 92),Z7219,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R (R Z4871 u8 8) u72 72),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1837,(R (R Z5547 u23 23) u87 87),Z1837,Z1837⟩,⟨(R u113 Z2614 113),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3373,(R Z7328 u16 16),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3641,Z7442,(R Z167 u8 8)⟩,⟨Z1142,Z4994,Z1142,Z1142⟩,⟨Z2020,Z5789,Z2020,Z2020⟩,⟨Z2785,(R (R Z6916 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R u42 (R u14 Z466 14) 42),Z3831,(R (R Z7617 u64 64) u128 128),(R u42 (R u14 Z466 14) 42)⟩,⟨(R Z1359 u92 92),Z5250,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2236 107),Z6114,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u42 Z2962 42),Z7009,(R u42 Z2962 42),(R u42 Z2962 42)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4797 u8 8) u72 72),(R (R (R Z7765 u64 64) u92 92) u128 128),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1584 29),Z5410,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u49 Z2490 49),Z6386,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3153 u93 93),(R (R Z7247 u64 64) u128 128),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z1001,(R (R Z4894 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1873,(R (R Z5569 u23 23) u87 87),Z1873,Z1873⟩,⟨Z2661,(R (R Z6686 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3458,(R Z7349 u16 16),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3519,(R Z7377 u16 16),Z35⟩,⟨(R Z1037 u92 92),Z4934,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u109 Z1924 109),Z5615,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2681,(R (R Z6763 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z221 65),Z3712,(R (R Z7485 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1245,Z5034,Z1245,Z1245⟩,⟨Z2061,Z5868,Z2061,Z2061⟩,⟨Z2843,Z6938,Z2843,Z2843⟩⟩,⟨⟨(R u43 Z531 43),Z3881,(R (R (R Z7659 u30 30) u64 64) u128 128),(R u43 Z531 43)⟩,⟨Z1416,Z5291,Z1416,Z1416⟩,⟨(R u107 Z2276 107),Z6222,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 Z3011 43),(R (R Z7162 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R (R (R Z4825 u8 8) u23 23) u72 72) u87 87),(R (R Z7829 u64 64) u128 128),(R (R Z827 u72 72) u78 78)⟩,⟨Z1653,Z5484,Z1653,Z1653⟩,⟨(R u49 Z2528 49),(R (R Z6492 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3211,(R Z7293 u16 16),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3570,(R (R (R Z7396 u16 16) u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1099,Z4958,Z1099,Z1099⟩,⟨(R Z1967 u46 46),Z5667,(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨Z2731,Z6785,Z2731,Z2731⟩⟩,⟨⟨(R Z296 u72 72),Z3760,(R Z7568 u92 92),(R Z296 u72 72)⟩,⟨(R (R Z1305 u81 81) u93 93),Z5200,(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨(R Z2098 u72 72),(R Z5994 u30 30),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2873,Z6965,Z2873,Z2873⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4747 u8 8) u72 72),(R (R Z7686 u64 64) u128 128),(R Z587 u16 16)⟩,⟨Z1432,(R (R Z5337 u23 23) u87 87),Z1432,Z1432⟩,⟨(R u109 Z2325 109),(R Z6278 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3067,Z7190,Z3067,Z3067⟩⟩,⟨⟨(R Z930 u81 81),(R (R Z4846 u8 8) u72 72),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1780 u97 97),(R (R Z5522 u23 23) u87 87),(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨(R u49 Z2576 49),(R Z6556 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3321,(R (R Z7311 u16 16) u30 30),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,(R (R Z7422 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1130,Z4979,Z1130,Z1130⟩,⟨Z1990,Z5758,Z1990,Z1990⟩,⟨Z2773,(R (R Z6873 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R Z352 u87 87),Z3800,(R (R (R Z7596 u64 64) u92 92) u128 128),(R Z352 u87 87)⟩,⟨Z1340,(R (R Z5233 u23 23) u87 87),Z1340,Z1340⟩,⟨(R u43 Z2223 43),(R Z6066 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2930 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4782 u8 8) u72 72),(R (R Z7733 u30 30) u92 92),(R Z617 u92 92)⟩,⟨(R (R Z1566 u78 78) u93 93),Z5377,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨Z2435,Z6330,Z2435,Z2435⟩,⟨(R u45 Z3108 45),Z7227,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z989,(R (R Z4875 u8 8) u72 72),Z989,Z989⟩,⟨Z1850,(R (R Z5551 u23 23) u87 87),Z1850,Z1850⟩,⟨Z2628,(R (R Z6628 u64 64) u128 128),Z2628,Z2628⟩,⟨Z3382,(R (R Z7333 u16 16) u92 92),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z181,Z3653,(R Z7448 u92 92),Z181⟩,⟨Z1146,Z5000,Z1146,Z1146⟩,⟨Z2032,Z5795,Z2032,Z2032⟩,⟨(R Z2809 u23 23),(R Z6920 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u42 Z475 42),Z3854,(R (R Z7629 u64 64) u128 128),(R u42 Z475 42)⟩,⟨Z1365,Z5256,Z1365,Z1365⟩,⟨(R u107 Z2240 107),Z6150,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2973,Z7020,Z2973,Z2973⟩⟩,⟨⟨Z756,(R (R Z4801 u8 8) u72 72),(R (R (R Z7775 u30 30) u64 64) u128 128),Z756⟩,⟨Z1604,Z5414,Z1604,Z1604⟩,⟨(R u49 Z2496 49),(R Z6412 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7251 u92 92),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z1005,(R (R Z4898 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1879,(R (R Z5579 u23 23) u87 87),Z1879,Z1879⟩,⟨Z2665,Z6702,Z2665,Z2665⟩,⟨Z3464,(R (R Z7355 u16 16) u92 92),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u1 Z4 1)⟩,⟨Z1016,(R (R Z4903 u8 8) u72 72),Z1016,Z1016⟩,⟨Z1885,(R (R Z5584 u23 23) u87 87),Z1885,Z1885⟩,⟨Z2670,Z6716,Z2670,Z2670⟩⟩,⟨⟨(R Z190 u72 72),Z3675,(R Z7457 u30 30),(R Z190 u72 72)⟩,⟨Z1216,Z5016,Z1216,Z1216⟩,⟨Z2046,Z5810,Z2046,Z2046⟩,⟨Z2819,(R Z6925 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R Z506 u78 78),Z3864,Z7641,(R Z506 u78 78)⟩,⟨Z1397,Z5273,Z1397,Z1397⟩,⟨(R u43 (R u42 Z2245 42) 43),(R Z6170 u16 16),(R u43 (R u42 Z2245 42) 43),(R u43 (R u42 Z2245 42) 43)⟩,⟨Z2987,Z7032,Z2987,Z2987⟩⟩,⟨⟨Z773,(R (R Z4812 u8 8) u72 72),(R (R (R Z7790 u30 30) u64 64) u128 128),Z773⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z5427 u23 23) u87 87),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2508 113),Z6452,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3193,(R Z7261 u30 30),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3545,(R Z7383 u16 16),(R u1 Z40 1)⟩,⟨Z1042,Z4940,Z1042,Z1042⟩,⟨Z1943,Z5630,Z1943,Z1943⟩,⟨(R u49 Z2699 49),(R Z6768 u16 16),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3719,(R (R Z7511 u64 64) u128 128),(R u65 Z232 65)⟩,⟨(R Z1253 u72 72),Z5049,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2077,Z5899,Z2077,Z2077⟩,⟨Z2852,(R Z6949 u92 92),Z2852,Z2852⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4734 u8 8) u72 72),(R (R Z7672 u64 64) u128 128),(R u107 Z551 107)⟩,⟨Z1421,Z5308,Z1421,Z1421⟩,⟨(R (R u45 (R (R Z2312 u13 13) u41 41) 45) u46 46),(R Z6236 u16 16),(R (R u45 (R (R Z2312 u13 13) u41 41) 45) u46 46),(R (R u45 (R (R Z2312 u13 13) u41 41) 45) u46 46)⟩,⟨(R u107 Z3031 107),(R Z7177 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z904 u17 17),(R (R Z4831 u8 8) u72 72),Z7837,(R Z904 u17 17)⟩,⟨(R (R Z1673 u92 92) u128 128),Z5502,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2550 113),Z6518,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3250,(R (R Z7298 u16 16) u30 30),Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z88,Z3579,Z7403,Z88⟩,⟨Z1108,(R (R Z4966 u23 23) u87 87),Z1108,Z1108⟩,⟨Z1976,Z5679,Z1976,Z1976⟩,⟨Z2754,(R Z6808 u92 92),Z2754,Z2754⟩⟩,⟨⟨Z318,Z3765,Z7576,Z318⟩,⟨Z1311,Z5217,Z1311,Z1311⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6022,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2885,Z6971,Z2885,Z2885⟩⟩,⟨⟨Z593,(R (R Z4769 u8 8) u72 72),(R Z7695 u92 92),Z593⟩,⟨Z1437,Z5343,Z1437,Z1437⟩,⟨(R u109 Z2358 109),Z6302,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3077 u64 64),Z7200,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z936,(R (R Z4861 u8 8) u72 72),Z936,Z936⟩,⟨(R Z1807 u33 33),(R (R Z5528 u23 23) u87 87),(R Z1807 u33 33),(R Z1807 u33 33)⟩,⟨(R u49 Z2591 49),(R Z6574 u30 30),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3337,(R (R (R Z7319 u16 16) u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,Z7429,(R u65 Z130 65)⟩,⟨Z1135,Z4986,Z1135,Z1135⟩,⟨Z1995,Z5779,Z1995,Z1995⟩,⟨Z2778,Z6905,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z434 65),Z3817,(R Z7601 u30 30),(R u65 Z434 65)⟩,⟨Z1351,Z5239,Z1351,Z1351⟩,⟨(R u107 Z2228 107),Z6086,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2947,(R (R (R Z7000 u64 64) u92 92) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R Z4789 u8 8) u72 72),(R Z7742 u92 92),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨Z1572,Z5387,Z1572,Z1572⟩,⟨Z2476,(R (R Z6346 u64 64) u128 128),Z2476,Z2476⟩,⟨(R u45 Z3119 45),Z7236,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z994,(R (R Z4881 u8 8) u72 72),Z994,Z994⟩,⟨Z1859,(R (R Z5557 u23 23) u87 87),Z1859,Z1859⟩,⟨Z2648,Z6646,Z2648,Z2648⟩,⟨Z3433,(R Z7339 u16 16),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,(R (R Z7365 u16 16) u30 30),(R u65 Z19 65)⟩,⟨Z1022,Z4924,Z1022,Z1022⟩,⟨Z1889,Z5590,Z1889,Z1889⟩,⟨Z2674,(R Z6721 u92 92),Z2674,Z2674⟩⟩,⟨⟨Z194,Z3683,Z7464,Z194⟩,⟨(R (R Z1224 u8 8) u23 23),Z5024,(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨Z2050,Z5819,Z2050,Z2050⟩,⟨(R Z2835 u87 87),(R Z6930 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z3874,(R Z7648 u92 92),(R (R Z510 u78 78) u106 106)⟩,⟨(R Z1407 u92 92),Z5280,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2249 43),Z6190,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2995 u106 106),(R Z7054 u16 16),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨Z809,(R (R (R (R Z4817 u8 8) u23 23) u72 72) u87 87),(R (R (R Z7796 u30 30) u64 64) u128 128),Z809⟩,⟨(R (R Z1624 u87 87) u93 93),Z5438,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6462,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3204,(R (R Z7271 u64 64) u128 128),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3551,(R Z7388 u16 16),(R u1 Z44 1)⟩,⟨(R (R (R Z1090 u81 81) u87 87) u93 93),Z4945,(R (R (R Z1090 u81 81) u87 87) u93 93),(R (R (R Z1090 u81 81) u87 87) u93 93)⟩,⟨Z1953,Z5647,Z1953,Z1953⟩,⟨(R u113 Z2713 113),(R Z6775 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3735,(R Z7533 u30 30),(R u14 Z256 14)⟩,⟨(R u29 Z1267 29),Z5054,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2083,Z5970,Z2083,Z2083⟩,⟨(R Z2861 u64 64),(R (R Z6958 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4738 u8 8) u72 72),(R (R Z7677 u64 64) u128 128),(R u107 Z558 107)⟩,⟨Z1425,(R (R Z5313 u23 23) u87 87),Z1425,Z1425⟩,⟨(R u109 Z2316 109),(R Z6248 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3041 107),(R Z7181 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z908 u17 17),(R (R Z4836 u8 8) u72 72),(R (R Z7847 u64 64) u128 128),(R Z908 u17 17)⟩,⟨Z1731,(R (R Z5512 u23 23) u87 87),Z1731,Z1731⟩,⟨(R u113 Z2554 113),(R (R Z6532 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3260 u128 128),(R Z7303 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3585,Z7412,(R u1 Z100 1)⟩,⟨Z1123,(R (R Z4971 u23 23) u87 87),Z1123,Z1123⟩,⟨Z1982,Z5699,Z1982,Z1982⟩,⟨Z2760,(R (R Z6828 u64 64) u128 128),Z2760,Z2760⟩⟩,⟨⟨Z341,Z3773,Z7584,Z341⟩,⟨Z1321,(R (R Z5222 u23 23) u87 87),Z1321,Z1321⟩,⟨(R (R u42 (R Z2177 u41 41) 42) u46 46),(R Z6038 u16 16),(R (R u42 (R Z2177 u41 41) 42) u46 46),(R (R u42 (R Z2177 u41 41) 42) u46 46)⟩,⟨(R Z2891 u128 128),Z6975,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z606,(R (R Z4774 u8 8) u72 72),(R (R (R Z7704 u30 30) u64 64) u128 128),Z606⟩,⟨(R (R u29 (R Z1489 u13 13) 29) u30 30),Z5353,(R (R u29 (R Z1489 u13 13) 29) u30 30),(R (R u29 (R Z1489 u13 13) 29) u30 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6312 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3099 u128 128),Z7216,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z960 u17 17),(R (R Z4867 u8 8) u72 72),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u107 Z1827 107),(R (R Z5542 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2605 113),(R Z6590 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3357,(R (R Z7323 u16 16) u30 30),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3635,(R Z7434 u92 92),(R Z164 u8 8)⟩,⟨Z1139,Z4990,Z1139,Z1139⟩,⟨Z2012,Z5784,Z2012,Z2012⟩,⟨Z2782,Z6909,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z449 65),Z3827,Z7610,(R u65 Z449 65)⟩,⟨(R Z1355 u92 92),Z5245,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2233 107),Z6102,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u42 Z2958 42),(R Z7005 u30 30),(R u42 Z2958 42),(R u42 Z2958 42)⟩⟩,⟨⟨Z724,(R (R Z4794 u8 8) u72 72),(R (R (R Z7758 u64 64) u92 92) u128 128),Z724⟩,⟨Z1578,Z5399,Z1578,Z1578⟩,⟨(R Z2484 u128 128),(R Z6362 u92 92),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R u109 Z3139 109),Z7240,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z998,(R (R Z4886 u8 8) u72 72),Z998,Z998⟩,⟨Z1866,(R (R Z5563 u23 23) u87 87),Z1866,Z1866⟩,⟨Z2653,Z6674,Z2653,Z2653⟩,⟨Z3454,(R (R Z7344 u16 16) u30 30),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R Z7370 u16 16),(R u65 Z25 65)⟩,⟨Z1031,Z4930,Z1031,Z1031⟩,⟨(R u45 Z1904 45),Z5596,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2678,(R Z6732 u16 16),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z206 1),Z3707,(R (R Z7478 u64 64) u128 128),(R u1 Z206 1)⟩,⟨Z1238,Z5031,Z1238,Z1238⟩,⟨Z2055,Z5865,Z2055,Z2055⟩,⟨(R Z2839 u87 87),Z6935,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u43 Z522 43),Z3878,(R Z7655 u30 30),(R u43 Z522 43)⟩,⟨(R Z1411 u92 92),Z5288,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2273 107),Z6206,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2999,(R (R Z7081 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R (R (R Z4822 u8 8) u23 23) u72 72) u87 87),(R (R Z7817 u64 64) u128 128),(R (R Z824 u72 72) u78 78)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5451,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2525 49),Z6486,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3208 u128 128),(R (R Z7289 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3559,(R Z7392 u16 16),(R u65 Z64 65)⟩,⟨Z1095,(R (R Z4952 u23 23) u87 87),Z1095,Z1095⟩,⟨Z1962,Z5652,Z1962,Z1962⟩,⟨(R u113 Z2720 113),Z6781,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z292,Z3756,(R (R Z7556 u64 64) u128 128),Z292⟩,⟨(R (R Z1301 u81 81) u93 93),Z5195,(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z2092,Z5986,Z2092,Z2092⟩,⟨Z2869,(R Z6962 u30 30),Z2869,Z2869⟩⟩,⟨⟨Z579,(R (R Z4743 u8 8) u72 72),Z7682,Z579⟩,⟨Z1429,(R (R Z5331 u23 23) u87 87),Z1429,Z1429⟩,⟨(R u109 Z2322 109),(R Z6270 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3047,(R Z7186 u16 16),Z3047,Z3047⟩⟩,⟨⟨Z924,(R (R Z4841 u8 8) u72 72),Z924,Z924⟩,⟨Z1776,(R (R Z5518 u23 23) u87 87),Z1776,Z1776⟩,⟨(R u113 Z2558 113),(R Z6546 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3317,(R Z7308 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3595,Z7417,(R u65 Z115 65)⟩,⟨Z1127,(R (R Z4976 u23 23) u87 87),Z1127,Z1127⟩,⟨Z1987,Z5706,Z1987,Z1987⟩,⟨Z2769,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3795,(R Z7589 u92 92),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1330 u30 30),(R (R Z5230 u23 23) u87 87),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 Z2214 43),Z6058,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u49 Z2911 49),(R Z6982 u92 92),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4779 u8 8) u72 72),Z7728,(R Z614 u92 92)⟩,⟨Z1558,Z5361,Z1558,Z1558⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6322,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R Z3103 u92 92) u128 128),Z7223,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R (R Z4872 u8 8) u72 72),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1840,(R (R Z5548 u23 23) u87 87),Z1840,Z1840⟩,⟨(R u113 Z2616 113),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3375,(R Z7330 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z175,Z3644,(R (R Z7443 u64 64) u128 128),Z175⟩,⟨Z1143,Z4995,Z1143,Z1143⟩,⟨Z2021,Z5791,Z2021,Z2021⟩,⟨Z2786,(R Z6917 u16 16),Z2786,Z2786⟩⟩,⟨⟨(R u14 Z470 14),Z3842,Z7619,(R u14 Z470 14)⟩,⟨Z1360,Z5253,Z1360,Z1360⟩,⟨(R u107 Z2237 107),Z6126,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u42 Z2963 42),Z7012,(R u42 Z2963 42),(R u42 Z2963 42)⟩⟩,⟨⟨(R Z750 u13 13),(R (R Z4798 u8 8) u72 72),(R (R (R Z7768 u64 64) u92 92) u128 128),(R Z750 u13 13)⟩,⟨(R u29 Z1585 29),Z5411,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u49 Z2491 49),Z6390,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3158,(R (R Z7248 u30 30) u92 92),Z3158,Z3158⟩⟩,⟨⟨Z1002,(R (R Z4895 u8 8) u72 72),Z1002,Z1002⟩,⟨Z1875,(R (R Z5570 u23 23) u87 87),Z1875,Z1875⟩,⟨Z2662,Z6690,Z2662,Z2662⟩,⟨Z3460,(R (R (R Z7352 u16 16) u64 64) u128 128),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3521,(R Z7378 u16 16),(R u1 Z36 1)⟩,⟨Z1038,Z4935,Z1038,Z1038⟩,⟨(R u109 Z1925 109),Z5621,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2682 49),(R Z6764 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3713,(R (R Z7488 u64 64) u128 128),(R u65 Z225 65)⟩,⟨(R (R Z1248 u72 72) u87 87),Z5035,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2063,Z5869,Z2063,Z2063⟩,⟨Z2844,Z6940,Z2844,Z2844⟩⟩,⟨⟨(R u107 Z542 107),Z3882,Z7663,(R u107 Z542 107)⟩,⟨Z1417,Z5304,Z1417,Z1417⟩,⟨(R u107 Z2277 107),Z6226,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u43 Z3015 43),(R Z7173 u16 16),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4826 u8 8) u72 72),(R (R Z7832 u64 64) u128 128),(R Z828 u72 72)⟩,⟨Z1654,Z5485,Z1654,Z1654⟩,⟨(R u49 Z2529 49),(R Z6498 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3232 u64 64),(R Z7294 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,(R (R (R Z7397 u16 16) u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1101,Z4961,Z1101,Z1101⟩,⟨(R Z1969 u46 46),Z5669,(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨Z2734,Z6789,Z2734,Z2734⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3761,(R Z7569 u30 30),(R (R Z297 u72 72) u78 78)⟩,⟨(R (R Z1306 u81 81) u93 93),Z5203,(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨(R Z2099 u72 72),Z6002,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2876,Z6966,Z2876,Z2876⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4748 u8 8) u72 72),(R (R Z7687 u64 64) u128 128),(R Z588 u16 16)⟩,⟨Z1433,(R (R Z5338 u23 23) u87 87),Z1433,Z1433⟩,⟨(R u109 Z2326 109),(R Z6286 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3073 u64 64),Z7191,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z931 u81 81),(R (R Z4847 u8 8) u72 72),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1781 u97 97) u106 106),(R (R Z5523 u23 23) u87 87),(R (R Z1781 u97 97) u106 106),(R (R Z1781 u97 97) u106 106)⟩,⟨(R u49 Z2578 49),(R Z6558 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3322,(R Z7314 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3615,Z7423,(R u65 Z125 65)⟩,⟨Z1131,Z4981,Z1131,Z1131⟩,⟨Z1991,Z5763,Z1991,Z1991⟩,⟨Z2774,(R (R Z6883 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨Z406,Z3810,(R Z7597 u30 30),Z406⟩,⟨Z1341,(R (R Z5234 u23 23) u87 87),Z1341,Z1341⟩,⟨(R u43 Z2224 43),Z6070,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2934 113),(R (R Z6992 u30 30) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4783 u8 8) u72 72),(R (R Z7735 u30 30) u92 92),(R u109 Z657 109)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5378,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R (R Z2456 u46 46) u64 64),Z6334,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨(R u45 Z3111 45),(R Z7228 u92 92),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z990,(R (R Z4876 u8 8) u72 72),Z990,Z990⟩,⟨Z1851,(R (R Z5552 u23 23) u87 87),Z1851,Z1851⟩,⟨Z2633,Z6630,Z2633,Z2633⟩,⟨Z3388,(R (R Z7334 u16 16) u30 30),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z182,Z3654,(R Z7449 u92 92),Z182⟩,⟨Z1147,Z5001,Z1147,Z1147⟩,⟨Z2038,Z5797,Z2038,Z2038⟩,⟨(R Z2810 u23 23),(R Z6921 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u42 (R u14 Z477 14) 42),Z3858,(R (R Z7632 u64 64) u128 128),(R u42 (R u14 Z477 14) 42)⟩,⟨Z1368,Z5257,Z1368,Z1368⟩,⟨(R u107 Z2241 107),Z6154,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2976,(R (R Z7021 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨Z758,(R (R Z4805 u8 8) u72 72),(R Z7778 u30 30),Z758⟩,⟨Z1605,Z5416,Z1605,Z1605⟩,⟨(R u49 Z2499 49),Z6444,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7253 u92 92),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z1006,(R (R Z4899 u8 8) u72 72),Z1006,Z1006⟩,⟨Z1880,(R (R Z5580 u23 23) u87 87),Z1880,Z1880⟩,⟨Z2666,(R (R Z6706 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3465,(R (R Z7356 u16 16) u92 92),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3493,(R (R Z7362 u16 16) u30 30),(R u1 Z8 1)⟩,⟨Z1018,Z4921,Z1018,Z1018⟩,⟨Z1886,(R (R Z5585 u23 23) u87 87),Z1886,Z1886⟩,⟨Z2671,Z6717,Z2671,Z2671⟩⟩,⟨⟨Z191,Z3677,(R Z7459 u30 30),Z191⟩,⟨Z1219,Z5018,Z1219,Z1219⟩,⟨Z2047,Z5811,Z2047,Z2047⟩,⟨Z2821,(R Z6926 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z3866,(R (R Z7642 u64 64) u128 128),(R (R Z507 u78 78) u106 106)⟩,⟨Z1398,Z5274,Z1398,Z1398⟩,⟨(R u43 (R u42 Z2246 42) 43),Z6174,(R u43 (R u42 Z2246 42) 43),(R u43 (R u42 Z2246 42) 43)⟩,⟨Z2990,(R (R Z7033 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨Z774,(R (R (R (R Z4813 u8 8) u23 23) u72 72) u87 87),(R Z7792 u30 30),Z774⟩,⟨(R Z1621 u93 93),(R (R Z5429 u23 23) u87 87),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2511 113),(R Z6454 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3201,(R Z7263 u30 30),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3546,(R Z7384 u16 16),(R u1 Z41 1)⟩,⟨(R (R Z1065 u17 17) u23 23),Z4942,(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨Z1947,Z5636,Z1947,Z1947⟩,⟨(R u49 Z2700 49),(R (R Z6769 u16 16) u92 92),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3722,(R (R Z7522 u30 30) u92 92),(R u65 Z237 65)⟩,⟨Z1254,Z5050,Z1254,Z1254⟩,⟨Z2078,Z5923,Z2078,Z2078⟩,⟨Z2853,(R Z6950 u30 30),Z2853,Z2853⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4735 u8 8) u72 72),Z7673,(R u107 Z554 107)⟩,⟨Z1422,Z5309,Z1422,Z1422⟩,⟨(R u109 Z2313 109),(R Z6240 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3033 107),(R (R Z7178 u16 16) u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z905 u17 17),(R (R Z4833 u8 8) u72 72),(R (R Z7839 u64 64) u128 128),(R Z905 u17 17)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5505,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2551 113),Z6520,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3252,(R Z7299 u16 16),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3581,Z7406,(R u1 Z89 1)⟩,⟨Z1111,(R (R Z4967 u23 23) u87 87),Z1111,Z1111⟩,⟨Z1979,Z5682,Z1979,Z1979⟩,⟨Z2756,(R Z6819 u92 92),Z2756,Z2756⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3767,(R (R Z7577 u64 64) u128 128),(R (R Z321 u8 8) u23 23)⟩,⟨Z1315,Z5218,Z1315,Z1315⟩,⟨(R u42 Z2169 42),(R (R Z6026 u64 64) u128 128),(R u42 Z2169 42),(R u42 Z2169 42)⟩,⟨(R Z2887 u128 128),(R Z6972 u92 92),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z596,(R (R (R (R Z4770 u8 8) u23 23) u72 72) u87 87),(R (R (R Z7696 u64 64) u92 92) u128 128),Z596⟩,⟨Z1438,Z5347,Z1438,Z1438⟩,⟨(R u109 Z2363 109),Z6304,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3078 u64 64),(R (R Z7201 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R Z957 u17 17) u23 23),(R (R Z4864 u8 8) u72 72),(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,⟨(R u107 Z1815 107),(R (R Z5529 u23 23) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2602 113),(R Z6578 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3351,(R Z7320 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z141,Z3620,Z7430,Z141⟩,⟨Z1136,Z4987,Z1136,Z1136⟩,⟨Z1996,Z5780,Z1996,Z1996⟩,⟨Z2779,Z6906,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z437 65),Z3818,(R Z7603 u30 30),(R u65 Z437 65)⟩,⟨Z1352,Z5242,Z1352,Z1352⟩,⟨(R u107 Z2229 107),Z6094,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u42 Z2949 42),(R Z7001 u30 30),(R u42 Z2949 42),(R u42 Z2949 42)⟩⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R Z4790 u8 8) u72 72),(R Z7744 u92 92),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R u29 Z1573 29),Z5392,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨Z2479,(R (R Z6348 u64 64) u128 128),Z2479,Z2479⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7237 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z995,(R (R Z4882 u8 8) u72 72),Z995,Z995⟩,⟨Z1861,(R (R Z5558 u23 23) u87 87),Z1861,Z1861⟩,⟨Z2650,(R (R Z6650 u64 64) u128 128),Z2650,Z2650⟩,⟨Z3434,(R Z7340 u16 16),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R (R Z7366 u16 16) u30 30),(R u65 Z20 65)⟩,⟨Z1025,Z4925,Z1025,Z1025⟩,⟨Z1890,Z5591,Z1890,Z1890⟩,⟨Z2675,(R Z6722 u30 30),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z195 1),Z3684,(R (R Z7467 u64 64) u128 128),(R u1 Z195 1)⟩,⟨(R (R Z1225 u8 8) u23 23),Z5026,(R (R Z1225 u8 8) u23 23),(R (R Z1225 u8 8) u23 23)⟩,⟨Z2051,Z5828,Z2051,Z2051⟩,⟨(R Z2836 u87 87),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z3875,(R Z7650 u92 92),(R (R Z511 u78 78) u106 106)⟩,⟨(R Z1408 u92 92),Z5282,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2250 43),(R Z6194 u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2996 u106 106),(R Z7055 u16 16),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨Z810,(R (R (R (R Z4818 u8 8) u23 23) u72 72) u87 87),(R (R Z7802 u64 64) u128 128),Z810⟩,⟨Z1625,Z5440,Z1625,Z1625⟩,⟨Z2522,Z6464,Z2522,Z2522⟩,⟨(R Z3205 u128 128),(R (R Z7277 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3553,(R Z7389 u16 16),(R u1 Z45 1)⟩,⟨(R (R Z1091 u81 81) u87 87),Z4947,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z1955,Z5648,Z1955,Z1955⟩,⟨(R u113 Z2714 113),(R Z6777 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3737,(R (R (R Z7538 u30 30) u64 64) u128 128),(R u14 Z267 14)⟩,⟨(R Z1278 u17 17),Z5055,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2086,Z5972,Z2086,Z2086⟩,⟨(R Z2864 u64 64),Z6959,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z559,(R (R Z4739 u8 8) u72 72),Z7678,Z559⟩,⟨Z1426,(R (R Z5327 u23 23) u87 87),Z1426,Z1426⟩,⟨(R u109 Z2317 109),(R (R Z6254 u16 16) u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3042 107),(R Z7182 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z920,(R (R Z4837 u8 8) u72 72),(R (R Z7848 u64 64) u128 128),Z920⟩,⟨(R u42 Z1742 42),(R (R Z5513 u23 23) u87 87),(R u42 Z1742 42),(R u42 Z1742 42)⟩,⟨(R u113 Z2555 113),(R (R Z6534 u30 30) u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3261 u128 128),(R Z7305 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3589,(R Z7413 u92 92),(R u1 Z101 1)⟩,⟨Z1124,(R (R Z4972 u23 23) u87 87),Z1124,Z1124⟩,⟨Z1984,Z5700,Z1984,Z1984⟩,⟨Z2762,(R (R Z6839 u30 30) u92 92),Z2762,Z2762⟩⟩,⟨⟨Z344,Z3774,Z7586,Z344⟩,⟨Z1322,(R (R Z5223 u23 23) u87 87),Z1322,Z1322⟩,⟨(R (R u42 (R Z2178 u41 41) 42) u46 46),(R Z6040 u16 16),(R (R u42 (R Z2178 u41 41) 42) u46 46),(R (R u42 (R Z2178 u41 41) 42) u46 46)⟩,⟨(R Z2892 u128 128),Z6978,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z609,(R (R Z4775 u8 8) u72 72),Z7708,Z609⟩,⟨(R (R u29 (R Z1490 u13 13) 29) u30 30),Z5355,(R (R u29 (R Z1490 u13 13) 29) u30 30),(R (R u29 (R Z1490 u13 13) 29) u30 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6314 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7217 u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z971,(R (R Z4868 u8 8) u72 72),Z971,Z971⟩,⟨(R u107 Z1828 107),(R (R Z5544 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2612 113),(R Z6594 u30 30),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3359,(R Z7325 u16 16),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z165,Z3637,Z7436,Z165⟩,⟨Z1140,Z4992,Z1140,Z1140⟩,⟨Z2017,Z5786,Z2017,Z2017⟩,⟨Z2783,Z6913,Z2783,Z2783⟩⟩,⟨⟨Z455,Z3829,(R (R Z7611 u64 64) u128 128),Z455⟩,⟨(R Z1356 u92 92),Z5248,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2234 107),(R Z6108 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2959,(R Z7007 u30 30),Z2959,Z2959⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4795 u8 8) u72 72),(R (R (R Z7762 u64 64) u92 92) u128 128),(R (R Z746 u13 13) u16 16)⟩,⟨Z1579,Z5408,Z1579,Z1579⟩,⟨(R Z2485 u128 128),(R Z6366 u30 30),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R u109 Z3143 109),Z7244,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z999,(R (R Z4887 u8 8) u72 72),Z999,Z999⟩,⟨Z1869,(R (R Z5564 u23 23) u87 87),Z1869,Z1869⟩,⟨Z2654,Z6678,Z2654,Z2654⟩,⟨Z3455,(R Z7347 u16 16),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3506,(R Z7373 u16 16),(R u65 Z28 65)⟩,⟨Z1034,Z4932,Z1034,Z1034⟩,⟨(R Z1913 u33 33),Z5612,(R Z1913 u33 33),(R Z1913 u33 33)⟩,⟨Z2679,(R Z6748 u16 16),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z207 1),Z3708,(R (R Z7482 u64 64) u128 128),(R u1 Z207 1)⟩,⟨Z1240,Z5032,Z1240,Z1240⟩,⟨Z2057,Z5866,Z2057,Z2057⟩,⟨Z2840,(R Z6936 u92 92),Z2840,Z2840⟩⟩,⟨⟨(R u43 Z525 43),Z3879,(R Z7656 u30 30),(R u43 Z525 43)⟩,⟨Z1414,Z5289,Z1414,Z1414⟩,⟨(R u107 Z2274 107),Z6214,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u43 Z3005 43),(R (R Z7117 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R (R (R Z4823 u8 8) u23 23) u72 72) u87 87),(R (R Z7822 u64 64) u128 128),(R (R Z825 u72 72) u78 78)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5453,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2526 49),Z6488,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3209,(R (R Z7291 u64 64) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3560,(R Z7393 u16 16),(R u65 Z65 65)⟩,⟨Z1096,Z4953,Z1096,Z1096⟩,⟨(R Z1964 u46 46),Z5664,(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨(R u113 Z2725 113),(R Z6783 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3758,(R (R Z7560 u64 64) u128 128),(R (R Z294 u72 72) u78 78)⟩,⟨(R (R Z1302 u81 81) u93 93),Z5196,(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z2096,(R Z5990 u92 92),Z2096,Z2096⟩,⟨Z2870,Z6963,Z2870,Z2870⟩⟩,⟨⟨Z585,(R (R Z4744 u8 8) u72 72),Z7683,Z585⟩,⟨Z1430,(R (R Z5335 u23 23) u87 87),Z1430,Z1430⟩,⟨(R u109 Z2323 109),(R Z6274 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3052,(R (R (R Z7187 u16 16) u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z926,(R (R Z4842 u8 8) u72 72),Z926,Z926⟩,⟨(R (R Z1778 u97 97) u106 106),(R (R Z5519 u23 23) u87 87),(R (R Z1778 u97 97) u106 106),(R (R Z1778 u97 97) u106 106)⟩,⟨Z2574,(R Z6550 u92 92),Z2574,Z2574⟩,⟨Z3318,(R Z7309 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3596,Z7419,(R u65 Z116 65)⟩,⟨Z1128,(R (R Z4977 u23 23) u87 87),Z1128,Z1128⟩,⟨Z1988,Z5707,Z1988,Z1988⟩,⟨Z2770,(R (R Z6862 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3797,(R Z7593 u92 92),(R (R Z350 u72 72) u87 87)⟩,⟨Z1338,(R (R Z5231 u23 23) u87 87),Z1338,Z1338⟩,⟨(R u43 Z2221 43),(R Z6062 u92 92),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2921 113),Z6984,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4780 u8 8) u72 72),(R (R Z7729 u64 64) u128 128),(R Z615 u92 92)⟩,⟨Z1560,Z5362,Z1560,Z1560⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6326,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R (R Z3104 u92 92) u128 128),Z7225,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z986 u81 81),(R (R Z4873 u8 8) u72 72),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1847,(R (R Z5549 u23 23) u87 87),Z1847,Z1847⟩,⟨(R u113 Z2617 113),Z6616,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3378,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z176,Z3649,(R (R Z7444 u30 30) u92 92),Z176⟩,⟨Z1144,Z4997,Z1144,Z1144⟩,⟨Z2028,Z5792,Z2028,Z2028⟩,⟨Z2787,(R Z6918 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u14 Z471 14),Z3843,(R (R Z7622 u64 64) u128 128),(R u14 Z471 14)⟩,⟨Z1361,Z5254,Z1361,Z1361⟩,⟨(R u107 Z2238 107),(R Z6130 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u42 Z2965 42),Z7014,(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨Z752,(R (R (R (R Z4799 u8 8) u23 23) u72 72) u87 87),(R Z7770 u30 30),Z752⟩,⟨(R u29 Z1588 29),Z5412,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u49 Z2492 49),Z6394,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3163,(R Z7249 u92 92),Z3163,Z3163⟩⟩,⟨⟨Z1003,(R (R Z4896 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1876,(R (R Z5577 u23 23) u87 87),Z1876,Z1876⟩,⟨Z2663,Z6694,Z2663,Z2663⟩,⟨Z3462,(R (R (R Z7353 u16 16) u30 30) u92 92),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3522,(R Z7379 u16 16),(R u1 Z37 1)⟩,⟨(R Z1039 u92 92),Z4936,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 Z1930 109),Z5622,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2687 49),(R Z6765 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3715,Z7490,(R u65 Z226 65)⟩,⟨(R (R Z1250 u72 72) u87 87),Z5039,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2066,Z5870,Z2066,Z2066⟩,⟨Z2846,Z6942,Z2846,Z2846⟩⟩,⟨⟨(R u107 Z545 107),Z3883,Z7665,(R u107 Z545 107)⟩,⟨Z1418,Z5305,Z1418,Z1418⟩,⟨(R u107 Z2278 107),(R (R Z6230 u64 64) u128 128),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u43 Z3016 43),(R Z7174 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R Z4828 u8 8) u72 72),Z7833,(R (R Z829 u72 72) u78 78)⟩,⟨Z1659,Z5487,Z1659,Z1659⟩,⟨(R u49 Z2530 49),Z6506,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3234 u64 64),(R Z7295 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3574,Z7399,(R u65 Z69 65)⟩,⟨Z1102,Z4962,Z1102,Z1102⟩,⟨Z1970,Z5672,Z1970,Z1970⟩,⟨Z2748,(R (R Z6792 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R Z298 u78 78),Z3762,Z7570,(R Z298 u78 78)⟩,⟨Z1307,Z5206,Z1307,Z1307⟩,⟨(R Z2100 u72 72),Z6010,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2878,Z6967,Z2878,Z2878⟩⟩,⟨⟨Z589,(R (R Z4749 u8 8) u72 72),(R (R Z7688 u30 30) u92 92),Z589⟩,⟨Z1434,(R (R Z5339 u23 23) u87 87),Z1434,Z1434⟩,⟨(R u109 Z2327 109),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3074 u64 64),(R Z7192 u92 92),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z932 u81 81),(R (R Z4848 u8 8) u72 72),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1782 u97 97) u106 106),(R (R Z5524 u23 23) u87 87),(R (R Z1782 u97 97) u106 106),(R (R Z1782 u97 97) u106 106)⟩,⟨(R u49 Z2579 49),(R Z6562 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3324,(R Z7315 u16 16),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R Z7424 u92 92),(R u65 Z126 65)⟩,⟨Z1132,Z4982,Z1132,Z1132⟩,⟨Z1992,Z5764,Z1992,Z1992⟩,⟨Z2775,(R Z6901 u16 16),Z2775,Z2775⟩⟩,⟨⟨(R u1 Z408 1),Z3811,(R Z7598 u30 30),(R u1 Z408 1)⟩,⟨Z1342,Z5235,Z1342,Z1342⟩,⟨(R u43 (R Z2225 u41 41) 43),Z6072,(R u43 (R Z2225 u41 41) 43),(R u43 (R Z2225 u41 41) 43)⟩,⟨(R u113 Z2937 113),(R Z6993 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R (R Z4785 u8 8) u23 23) u72 72) u87 87),(R (R Z7739 u30 30) u92 92),(R u109 Z659 109)⟩,⟨(R (R Z1569 u78 78) u93 93),Z5379,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6336,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨(R u45 Z3113 45),(R Z7229 u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z991,(R (R Z4878 u8 8) u72 72),Z991,Z991⟩,⟨Z1853,(R (R Z5554 u23 23) u87 87),Z1853,Z1853⟩,⟨Z2645,Z6634,Z2645,Z2645⟩,⟨Z3390,(R Z7335 u16 16),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z187,Z3661,(R Z7451 u92 92),Z187⟩,⟨Z1201,Z5012,Z1201,Z1201⟩,⟨Z2041,Z5798,Z2041,Z2041⟩,⟨Z2815,(R (R Z6922 u16 16) u92 92),Z2815,Z2815⟩⟩,⟨⟨(R u42 (R u14 Z478 14) 42),Z3859,(R Z7633 u92 92),(R u42 (R u14 Z478 14) 42)⟩,⟨Z1369,Z5268,Z1369,Z1369⟩,⟨Z2242,Z6158,Z2242,Z2242⟩,⟨Z2979,Z7023,Z2979,Z2979⟩⟩,⟨⟨Z764,(R (R Z4808 u8 8) u72 72),(R (R (R Z7781 u30 30) u64 64) u128 128),Z764⟩,⟨Z1608,(R (R Z5418 u23 23) u87 87),Z1608,Z1608⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z6446 u64 64) u128 128),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7255 u92 92),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z1007,(R (R Z4900 u8 8) u72 72),Z1007,Z1007⟩,⟨Z1881,(R (R Z5581 u23 23) u87 87),Z1881,Z1881⟩,⟨Z2667,(R (R Z6710 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3467,(R (R Z7357 u16 16) u92 92),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3495,(R (R Z7363 u16 16) u30 30),(R u1 Z9 1)⟩,⟨Z1019,Z4922,Z1019,Z1019⟩,⟨Z1887,(R (R Z5586 u23 23) u87 87),Z1887,Z1887⟩,⟨Z2672,Z6718,Z2672,Z2672⟩⟩,⟨⟨(R Z192 u72 72),Z3680,(R (R (R Z7460 u30 30) u64 64) u128 128),(R Z192 u72 72)⟩,⟨(R (R Z1222 u8 8) u23 23),Z5020,(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨Z2048,Z5814,Z2048,Z2048⟩,⟨Z2827,(R Z6927 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z3868,(R Z7644 u92 92),(R (R Z508 u78 78) u106 106)⟩,⟨Z1399,Z5275,Z1399,Z1399⟩,⟨(R u43 Z2247 43),Z6178,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2993 u106 106),(R (R Z7036 u64 64) u128 128),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z775,(R (R (R (R Z4814 u8 8) u23 23) u72 72) u87 87),(R (R (R Z7793 u30 30) u64 64) u128 128),Z775⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z5430 u23 23) u87 87),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2512 113),(R Z6456 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3202,(R (R (R Z7264 u30 30) u64 64) u128 128),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3547,(R Z7386 u16 16),(R u1 Z42 1)⟩,⟨Z1078,Z4943,Z1078,Z1078⟩,⟨Z1949,Z5644,Z1949,Z1949⟩,⟨(R u113 Z2708 113),(R (R Z6770 u16 16) u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3724,(R Z7526 u92 92),(R u65 Z239 65)⟩,⟨(R u29 Z1255 29),Z5052,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2080,Z5962,Z2080,Z2080⟩,⟨Z2856,Z6951,Z2856,Z2856⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4736 u8 8) u72 72),Z7674,(R u107 Z556 107)⟩,⟨Z1423,Z5310,Z1423,Z1423⟩,⟨(R u109 Z2314 109),(R Z6244 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3035 107),(R (R Z7179 u16 16) u30 30),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z906 u17 17),(R (R Z4834 u8 8) u72 72),Z7843,(R Z906 u17 17)⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R Z5509 u23 23) u87 87),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2552 113),Z6526,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3255,(R Z7301 u16 16),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3582,(R (R Z7410 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1114,(R (R Z4969 u23 23) u87 87),Z1114,Z1114⟩,⟨Z1980,Z5686,Z1980,Z1980⟩,⟨Z2757,Z6821,Z2757,Z2757⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3769,(R Z7578 u92 92),(R (R Z323 u8 8) u23 23)⟩,⟨Z1316,Z5219,Z1316,Z1316⟩,⟨(R u42 Z2175 42),Z6034,(R u42 Z2175 42),(R u42 Z2175 42)⟩,⟨(R Z2888 u128 128),(R Z6973 u30 30),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z602,(R (R Z4771 u8 8) u72 72),(R Z7699 u30 30),Z602⟩,⟨Z1439,Z5348,Z1439,Z1439⟩,⟨(R (R Z2381 u78 78) u106 106),Z6306,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3080,Z7207,Z3080,Z3080⟩⟩,⟨⟨(R (R Z958 u17 17) u23 23),(R (R Z4865 u8 8) u72 72),(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,⟨(R u107 Z1818 107),(R (R Z5530 u23 23) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2603 113),(R Z6582 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3352,(R Z7321 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z161,Z3632,Z7432,Z161⟩,⟨Z1137,Z4988,Z1137,Z1137⟩,⟨Z2006,Z5782,Z2006,Z2006⟩,⟨Z2780,(R Z6907 u92 92),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z440 65),Z3823,(R (R (R Z7604 u30 30) u64 64) u128 128),(R u65 Z440 65)⟩,⟨Z1353,Z5243,Z1353,Z1353⟩,⟨(R u107 Z2230 107),(R (R Z6098 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u42 Z2952 42),(R Z7002 u30 30),(R u42 Z2952 42),(R u42 Z2952 42)⟩⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R Z4791 u8 8) u72 72),(R (R (R Z7747 u64 64) u92 92) u128 128),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R u29 Z1575 29),Z5394,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R Z2482 u128 128),Z6354,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R u109 Z3134 109),(R Z7238 u92 92),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z996,(R (R Z4884 u8 8) u72 72),Z996,Z996⟩,⟨Z1862,(R (R Z5559 u23 23) u87 87),Z1862,Z1862⟩,⟨Z2651,Z6658,Z2651,Z2651⟩,⟨Z3451,(R Z7341 u16 16),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R (R Z7368 u16 16) u30 30),(R u65 Z21 65)⟩,⟨Z1027,Z4928,Z1027,Z1027⟩,⟨(R u45 Z1892 45),Z5593,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2676,Z6723,Z2676,Z2676⟩⟩,⟨⟨(R u1 Z200 1),Z3686,(R (R Z7473 u64 64) u128 128),(R u1 Z200 1)⟩,⟨(R (R Z1226 u8 8) u23 23),Z5027,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2052,Z5835,Z2052,Z2052⟩,⟨(R Z2837 u87 87),Z6933,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z512,Z3876,(R (R (R Z7651 u64 64) u92 92) u128 128),Z512⟩,⟨(R Z1409 u92 92),Z5283,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2251 43),(R Z6198 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z2997 u106 106),(R Z7056 u16 16),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z813,(R (R (R (R Z4819 u8 8) u23 23) u72 72) u87 87),Z7813,Z813⟩,⟨Z1630,Z5441,Z1630,Z1630⟩,⟨(R u49 Z2523 49),Z6466,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3206 u128 128),(R (R Z7282 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3555,(R Z7390 u16 16),(R u65 Z62 65)⟩,⟨(R (R Z1093 u81 81) u93 93),Z4949,(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨Z1956,Z5650,Z1956,Z1956⟩,⟨(R u113 Z2718 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3739,(R (R Z7545 u64 64) u128 128),(R Z270 u8 8)⟩,⟨Z1283,Z5056,Z1283,Z1283⟩,⟨Z2087,Z5974,Z2087,Z2087⟩,⟨(R Z2866 u64 64),Z6960,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z565,(R (R Z4741 u8 8) u72 72),Z7679,Z565⟩,⟨Z1427,(R (R Z5328 u23 23) u87 87),Z1427,Z1427⟩,⟨(R u109 Z2319 109),(R (R Z6258 u16 16) u30 30),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3044 107),(R Z7183 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z921,(R (R Z4839 u8 8) u72 72),(R (R Z7850 u64 64) u128 128),Z921⟩,⟨(R Z1754 u33 33),(R (R Z5516 u23 23) u87 87),(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨(R u113 Z2556 113),(R Z6538 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3262 u128 128),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3591,(R Z7414 u30 30),(R u1 Z102 1)⟩,⟨Z1125,(R (R Z4974 u23 23) u87 87),Z1125,Z1125⟩,⟨Z1985,Z5701,Z1985,Z1985⟩,⟨Z2764,(R Z6843 u92 92),Z2764,Z2764⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3793,(R (R Z7587 u64 64) u128 128),(R (R Z347 u72 72) u87 87)⟩,⟨Z1323,(R (R Z5225 u23 23) u87 87),Z1323,Z1323⟩,⟨(R (R u42 (R Z2180 u41 41) 42) u46 46),Z6042,(R (R u42 (R Z2180 u41 41) 42) u46 46),(R (R u42 (R Z2180 u41 41) 42) u46 46)⟩,⟨Z2893,Z6980,Z2893,Z2893⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4776 u8 8) u72 72),(R (R Z7711 u64 64) u128 128),(R Z612 u92 92)⟩,⟨(R (R u29 (R Z1491 u13 13) 29) u30 30),Z5358,(R (R u29 (R Z1491 u13 13) 29) u30 30),(R (R u29 (R Z1491 u13 13) 29) u30 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6318,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7218 u30 30),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R (R Z4869 u8 8) u72 72),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨(R Z1833 u97 97),(R (R Z5546 u23 23) u87 87),(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨(R u113 Z2613 113),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3372,(R Z7327 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3639,Z7440,(R Z166 u8 8)⟩,⟨Z1141,Z4993,Z1141,Z1141⟩,⟨Z2018,Z5787,Z2018,Z2018⟩,⟨Z2784,Z6915,Z2784,Z2784⟩⟩,⟨⟨Z459,Z3830,Z7614,Z459⟩,⟨(R Z1357 u92 92),Z5249,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2235 107),Z6110,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u42 Z2960 42),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u42 Z2960 42),(R u42 Z2960 42)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4796 u8 8) u72 72),(R Z7764 u92 92),(R (R Z747 u13 13) u16 16)⟩,⟨Z1582,Z5409,Z1582,Z1582⟩,⟨(R Z2486 u128 128),Z6374,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R u109 Z3145 109),Z7246,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1000,(R (R Z4888 u8 8) u72 72),Z1000,Z1000⟩,⟨Z1870,(R (R Z5565 u23 23) u87 87),Z1870,Z1870⟩,⟨Z2659,Z6682,Z2659,Z2659⟩,⟨Z3456,(R Z7348 u16 16),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3517,(R (R (R Z7376 u16 16) u64 64) u128 128),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1036 u92 92),Z4933,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u109 Z1918 109),Z5614,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2680,Z6752,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z213 1),Z3710,Z7484,(R u1 Z213 1)⟩,⟨Z1242,Z5033,Z1242,Z1242⟩,⟨Z2060,Z5867,Z2060,Z2060⟩,⟨Z2841,(R Z6937 u30 30),Z2841,Z2841⟩⟩,⟨⟨(R u43 Z530 43),Z3880,(R Z7658 u30 30),(R u43 Z530 43)⟩,⟨Z1415,Z5290,Z1415,Z1415⟩,⟨(R u107 Z2275 107),Z6218,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u43 Z3009 43),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z826 u78 78),(R (R (R (R Z4824 u8 8) u23 23) u72 72) u87 87),(R (R Z7826 u64 64) u128 128),(R Z826 u78 78)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5476,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),(R (R Z6490 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3210 u128 128),(R (R Z7292 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3569,(R (R (R Z7394 u16 16) u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1098,Z4954,Z1098,Z1098⟩,⟨(R Z1965 u46 46),Z5665,(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨(R u113 Z2726 113),(R Z6784 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3759,Z7567,(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1304 u81 81),Z5199,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z2097 u72 72),(R Z5992 u92 92),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2872,Z6964,Z2872,Z2872⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4746 u8 8) u72 72),(R (R Z7684 u64 64) u128 128),(R Z586 u16 16)⟩,⟨Z1431,(R (R Z5336 u23 23) u87 87),Z1431,Z1431⟩,⟨(R u109 Z2324 109),(R Z6276 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3056,Z7189,Z3056,Z3056⟩⟩,⟨⟨Z927,(R (R Z4844 u8 8) u72 72),Z927,Z927⟩,⟨(R (R Z1779 u97 97) u106 106),(R (R Z5520 u23 23) u87 87),(R (R Z1779 u97 97) u106 106),(R (R Z1779 u97 97) u106 106)⟩,⟨Z2575,(R Z6554 u92 92),Z2575,Z2575⟩,⟨Z3319,(R (R Z7310 u16 16) u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,Z7421,(R u65 Z117 65)⟩,⟨Z1129,(R (R Z4978 u23 23) u87 87),Z1129,Z1129⟩,⟨Z1989,Z5753,Z1989,Z1989⟩,⟨Z2771,(R (R Z6868 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3799,(R Z7595 u92 92),(R (R Z351 u72 72) u87 87)⟩,⟨Z1339,(R (R Z5232 u23 23) u87 87),Z1339,Z1339⟩,⟨(R u43 Z2222 43),(R Z6064 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2928 113),Z6988,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4781 u8 8) u72 72),(R (R Z7732 u64 64) u128 128),(R Z616 u92 92)⟩,⟨Z1563,Z5374,Z1563,Z1563⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6328,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3105,(R (R Z7226 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R (R Z4874 u8 8) u72 72),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1849,(R (R Z5550 u23 23) u87 87),Z1849,Z1849⟩,⟨Z2626,(R (R Z6626 u64 64) u128 128),Z2626,Z2626⟩,⟨Z3380,(R Z7332 u16 16),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z177,Z3652,(R Z7445 u92 92),Z177⟩,⟨Z1145,Z4999,Z1145,Z1145⟩,⟨Z2029,Z5793,Z2029,Z2029⟩,⟨Z2795,(R Z6919 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u42 (R u14 Z472 14) 42),Z3847,Z7628,(R u42 (R u14 Z472 14) 42)⟩,⟨Z1362,Z5255,Z1362,Z1362⟩,⟨(R u107 Z2239 107),Z6142,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2968,(R (R Z7015 u64 64) u128 128),Z2968,Z2968⟩⟩,⟨⟨Z753,(R (R Z4800 u8 8) u72 72),(R Z7772 u30 30),Z753⟩,⟨Z1591,Z5413,Z1591,Z1591⟩,⟨(R u49 Z2495 49),(R (R Z6398 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7250 u92 92),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z1004,(R (R Z4897 u8 8) u72 72),Z1004,Z1004⟩,⟨Z1877,(R (R Z5578 u23 23) u87 87),Z1877,Z1877⟩,⟨Z2664,(R (R Z6698 u64 64) u128 128),Z2664,Z2664⟩,⟨Z3463,(R (R Z7354 u16 16) u92 92),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3524,(R Z7381 u16 16),(R u1 Z38 1)⟩,⟨(R Z1040 u92 92),(R (R Z4938 u23 23) u87 87),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u109 Z1936 109),Z5623,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2688 49),(R Z6766 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3716,(R Z7502 u92 92),(R u65 Z227 65)⟩,⟨(R (R Z1251 u72 72) u87 87),Z5047,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R Z2072 u8 8),Z5872,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2847,Z6944,Z2847,Z2847⟩⟩,⟨⟨(R u107 Z547 107),Z3885,(R (R Z7666 u64 64) u128 128),(R u107 Z547 107)⟩,⟨Z1419,Z5306,Z1419,Z1419⟩,⟨(R Z2294 u106 106),(R (R Z6232 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u43 Z3018 43),(R Z7175 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z883,(R (R Z4829 u8 8) u72 72),Z7834,Z883⟩,⟨Z1665,Z5499,Z1665,Z1665⟩,⟨(R u49 Z2532 49),Z6510,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3235 u64 64),(R Z7296 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,(R Z7401 u92 92),(R u65 Z70 65)⟩,⟨Z1105,Z4963,Z1105,Z1105⟩,⟨Z1973,Z5675,Z1973,Z1973⟩,⟨Z2749,(R Z6796 u92 92),Z2749,Z2749⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3763,Z7571,(R (R Z299 u72 72) u78 78)⟩,⟨Z1309,Z5207,Z1309,Z1309⟩,⟨(R Z2101 u72 72),Z6014,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2879,Z6969,Z2879,Z2879⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4750 u8 8) u72 72),(R Z7689 u92 92),(R Z591 u16 16)⟩,⟨Z1435,Z5340,Z1435,Z1435⟩,⟨(R u109 Z2328 109),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3075 u64 64),(R Z7193 u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z933 u81 81),(R (R Z4859 u8 8) u72 72),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1784,(R (R Z5525 u23 23) u87 87),Z1784,Z1784⟩,⟨(R u49 Z2588 49),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3325,(R Z7316 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,(R Z7425 u30 30),(R u65 Z127 65)⟩,⟨Z1133,Z4983,Z1133,Z1133⟩,⟨Z1993,Z5765,Z1993,Z1993⟩,⟨Z2776,Z6902,Z2776,Z2776⟩⟩,⟨⟨(R u1 Z414 1),Z3813,(R Z7599 u30 30),(R u1 Z414 1)⟩,⟨Z1343,Z5237,Z1343,Z1343⟩,⟨(R u107 Z2226 107),Z6074,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2942,(R Z6997 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4786 u8 8) u72 72),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R (R Z665 u78 78) u93 93)⟩,⟨(R (R Z1570 u78 78) u93 93),Z5385,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6338,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7230,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z992,(R (R Z4879 u8 8) u72 72),Z992,Z992⟩,⟨Z1856,(R (R Z5555 u23 23) u87 87),Z1856,Z1856⟩,⟨Z2646,Z6638,Z2646,Z2646⟩,⟨Z3403,(R Z7336 u16 16),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3671,(R (R (R Z7452 u64 64) u92 92) u128 128),(R Z188 u72 72)⟩,⟨Z1212,Z5013,Z1212,Z1212⟩,⟨Z2043,Z5799,Z2043,Z2043⟩,⟨Z2816,(R (R Z6923 u16 16) u30 30),Z2816,Z2816⟩⟩,⟨⟨Z488,Z3860,Z7635,Z488⟩,⟨Z1383,Z5270,Z1383,Z1383⟩,⟨(R u43 (R u42 Z2243 42) 43),Z6162,(R u43 (R u42 Z2243 42) 43),(R u43 (R u42 Z2243 42) 43)⟩,⟨Z2983,(R (R Z7026 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z767,(R (R Z4809 u8 8) u72 72),(R Z7783 u30 30),Z767⟩,⟨Z1617,(R (R Z5419 u23 23) u87 87),Z1617,Z1617⟩,⟨(R u113 Z2506 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3189,(R (R (R Z7256 u64 64) u92 92) u128 128),Z3189,Z3189⟩⟩,⟨⟨Z1008,(R (R Z4901 u8 8) u72 72),Z1008,Z1008⟩,⟨Z1882,(R (R Z5582 u23 23) u87 87),Z1882,Z1882⟩,⟨Z2668,(R (R Z6712 u64 64) u128 128),Z2668,Z2668⟩,⟨Z3488,(R (R Z7358 u16 16) u92 92),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37639 ok37639)
