import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s40533 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249050817) (lf 122607492366386) (lf 57349)) (node (lf 26940786663433) (lf 107213658325022) (lf 1153049059096592422) (lf 26940786663433)) (node (lf 6912811079) (lf 9297915701458217795608) (lf 6912811079) (lf 6912811079)) (node (lf 8929278100447367282850) (lf 1008916274136809518) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9740205152082650513412) (lf 3260715) (lf 792708304429219848) (lf 9740205152082650513412)) (node (lf 26941189349415) (lf 138551552344110) (lf 129755123646524) (lf 26941189349415)) (node (lf 130306960662733) (lf 837761893560287262) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449976939) (lf 7600959383852160712768) (lf 7449976939) (lf 7449976939))) (node (node (lf 936845489248256136) (lf 3440987) (lf 1062953974791766024) (lf 936845489248256136)) (node (lf 11437512780695877238806) (lf 1135030264486920288) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 134704738771141) (lf 1135030259721961502) (lf 134704738771141) (lf 134704738771141)) (node (lf 15906709681) (lf 950367282642059272) (lf 15906709681) (lf 15906709681))) (node (node (lf 1269907) (lf 107212585435160) (lf 8781695092272004923406) (lf 1269907)) (node (lf 855786745484361882) (lf 900819990696493110) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810643) (lf 113261241024558) (lf 1810643) (lf 1810643)) (node (lf 16577880247) (lf 122606552842276) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1597575) (lf 3547567) (lf 1044951124375568440) (lf 1597575)) (node (lf 101716168335525) (lf 138549404860446) (lf 855785096081768496) (lf 101716168335525)) (node (lf 44535120453641) (lf 1008889885857529880) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443613413) (lf 8264979114614571089974) (lf 16443613413) (lf 16443613413))) (node (node (lf 110512261243017) (lf 3424567) (lf 1153002877594271752) (lf 110512261243017)) (node (lf 167130062790702) (lf 1116994970222878778) (lf 936856487383924804) (lf 167130062790702)) (node (lf 114912858267791) (lf 116559775957022) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941613) (lf 9298113881832055013440) (lf 1941613) (lf 1941613))) (node (node (lf 1220755) (lf 3342691) (lf 747687700647411724) (lf 1220755)) (node (lf 9076626847213796245654) (lf 92368640737310) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777875) (lf 900812289283047464) (lf 1777875) (lf 1777875)) (node (lf 111830139851395719213236274) (lf 122606955347980) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1843345) (lf 105564056191040) (lf 855775199671664676) (lf 1843345)) (node (lf 12886466742) (lf 918839886764146752) (lf 12886466742) (lf 12886466742)) (node (lf 6510321741) (lf 927843789363068986) (lf 6510321741) (lf 6510321741)) (node (lf 141303956283577) (lf 122606687060006) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 4630814725) (lf 3178773) (lf 129756532932668) (lf 4630814725)) (node (lf 128104984289417) (lf 100067101294627) (lf 8560226095687728234544) (lf 128104984289417)) (node (lf 128107668906181) (lf 8264979098121896673304) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 9298077847537477845046) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624500363) (lf 3440961) (lf 1153012773199069192) (lf 13624500363)) (node (lf 92487031319406406267060242) (lf 1116998268757762112) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1513262256791076936) (lf 918834384642424862) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 15906676941) (lf 9298167929425630068808) (lf 15906676941) (lf 15906676941))) (node (node (lf 3691241495) (lf 3424627) (lf 17181425676) (lf 3691241495)) (node (lf 12953526455) (lf 837761899331797032) (lf 12953526455) (lf 12953526455)) (node (lf 6510288981) (lf 8264979106917989695528) (lf 6510288981) (lf 6510288981)) (node (lf 13724936103172250681444) (lf 127558314950668) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1315106069256880132) (lf 123156242235488) (lf 1071946878650122276) (lf 1315106069256880132)) (node (lf 141300197695665) (lf 1135019265948090444) (lf 141300197695665) (lf 141300197695665)) (node (lf 1827023) (lf 927853684967718988) (lf 1827023) (lf 1827023)) (node (lf 16980599027) (lf 116009885728810) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 10134560903) (lf 3490079) (lf 1044951125180874820) (lf 10134560903)) (node (lf 129205167022219) (lf 123156846370912) (lf 140750240546872) (lf 129205167022219)) (node (lf 13758980235) (lf 7822338305145354944536) (lf 13758980235) (lf 13758980235)) (node (lf 16712016103) (lf 7600959380553625829434) (lf 16712016103) (lf 16712016103))) (node (node (lf 113809185431687) (lf 3359055) (lf 7231952413996934955016) (lf 113809185431687)) (node (lf 12416491669) (lf 954875282128011340) (lf 12416491669) (lf 12416491669)) (node (lf 14027399313) (lf 1135012667535654942) (lf 14027399313) (lf 14027399313)) (node (lf 13503516619794991923246) (lf 9298276029010826690656) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10268893333) (lf 3391869) (lf 792711603769704462) (lf 10268893333)) (node (lf 9150449853405433495704) (lf 116559776448596) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 15101272217) (lf 8265060171711282511912) (lf 15101272217) (lf 15101272217)) (node (lf 16980549861) (lf 122608298344462) (lf 16980549861) (lf 16980549861))) (node (node (lf 88859811120685952352403462) (lf 900809545872900120) (lf 8707691956389057855526) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 864774695634059288) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942183) (lf 900819985864507438) (lf 942183) (lf 942183)) (node (lf 141304224719085) (lf 122608298623024) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 548871) (lf 3162371) (lf 1044957721042681906) (lf 548871)) (node (lf 57727112241161) (lf 100066497314846) (lf 1062942977796046890) (lf 57727112241161)) (node (lf 98531217785703672605851654) (lf 900814493675225112) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258181) (lf 1008918473160097838) (lf 7047258181) (lf 7047258181))) (node (node (lf 92918464454791) (lf 3178801) (lf 882780298318807048) (lf 92918464454791)) (node (lf 61026184060967) (lf 1008906378532012067) (lf 1062957271447273532) (lf 61026184060967)) (node (lf 1062970472298815690) (lf 927833887449874462) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7449960491) (lf 9298059838636526469184) (lf 7449960491) (lf 7449960491))) (node (node (lf 3422740499) (lf 3375457) (lf 9002893888271801679880) (lf 3422740499)) (node (lf 105015777091735) (lf 94568201715736) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002018649834406036) (lf 837764099965665320) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17248886993) (lf 1044957718224109576) (lf 17248886993) (lf 17248886993))) (node (node (lf 12550627467) (lf 11544060048) (lf 7674638249566820237332) (lf 12550627467)) (node (lf 1126002723126591642) (lf 1008906381753581622) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1827019) (lf 138550008840238) (lf 1827019) (lf 1827019)) (node (lf 66528440393833) (lf 1044957720103157796) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 1597587) (lf 3293449) (lf 1071972722139840568) (lf 1597587)) (node (lf 97318121824393) (lf 837761893560287267) (lf 936845484885508144) (lf 97318121824393)) (node (lf 57729259970569) (lf 7084369463003828371480) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 7600923349557583544374) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379454317793297612932) (lf 3277113) (lf 7674584199774221926408) (lf 7379454317793297612932)) (node (lf 11879686313) (lf 900825489529700416) (lf 140751448555600) (lf 11879686313)) (node (lf 131405532717199) (lf 100059182383134) (lf 131405532717199) (lf 131405532717199)) (node (lf 1639378441399517284) (lf 7600977402648716738632) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10268876933) (lf 3260777) (lf 96761050169356) (lf 10268876933)) (node (lf 35737953558569) (lf 102264245534750) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777815) (lf 6863008542915004121128) (lf 1777815) (lf 1777815)) (node (lf 16846348531) (lf 122607492284428) (lf 16846348531) (lf 16846348531))) (node (node (lf 303139) (lf 109962102702152) (lf 8781397866791225835556) (lf 303139)) (node (lf 1441187618913452080) (lf 1116998270368809024) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 8389369933) (lf 900825490133680192) (lf 8389369933) (lf 8389369933)) (node (lf 9445854497302812360920) (lf 1044957720237375526) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 11074183301) (lf 3293461) (lf 134154579509308) (lf 11074183301)) (node (lf 8560081976655523119240) (lf 105564660326464) (lf 1062947375842558002) (lf 8560081976655523119240)) (node (lf 8560262142083443769540) (lf 7527136356769936703512) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781927) (lf 9298113876334496874550) (lf 16577781927) (lf 16577781927))) (node (node (lf 1207006482449645572) (lf 3178821) (lf 8560054936911655288840) (lf 1207006482449645572)) (node (lf 12550824083) (lf 918844288233209928) (lf 12550824083) (lf 12550824083)) (node (lf 14027448525) (lf 900822184887795742) (lf 14027448525) (lf 14027448525)) (node (lf 15906480301) (lf 9150539935839179931724) (lf 15906480301) (lf 15906480301))) (node (node (lf 12282159251) (lf 3277173) (lf 140753326931980) (lf 12282159251)) (node (lf 106115288719529) (lf 927833891879370792) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510288969) (lf 7527136365566029725736) (lf 6510288969) (lf 6510288969)) (node (lf 139104933028083) (lf 134154579509260) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11342749829) (lf 136349106503747) (lf 8560226089090658467876) (lf 11342749829)) (node (lf 1597507) (lf 1135020365459718222) (lf 1597507) (lf 1597507)) (node (lf 193520556802136) (lf 1135019267827138636) (lf 193520556802136) (lf 193520556802136)) (node (lf 16846250171) (lf 950373881993625642) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11208351879) (lf 3227941) (lf 1062965524495695952) (lf 11208351879)) (node (lf 8633913990596238000266) (lf 138551552737404) (lf 1153029269094957112) (lf 8633913990596238000266)) (node (lf 1679437) (lf 7822347312344609701912) (lf 1679437) (lf 1679437)) (node (lf 136904835915945) (lf 9298059835337991585850) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 113259362508934) (lf 3293521) (lf 8781478916191355863048) (lf 113259362508934)) (node (lf 101167016476820) (lf 954876383787122766) (lf 101167016476820) (lf 101167016476820)) (node (lf 942163) (lf 1008916274136809502) (lf 942163) (lf 942163)) (node (lf 16040960233) (lf 1004392885984198664) (lf 16040960233) (lf 16040960233))) (node (node (lf 10268876937) (lf 3359103) (lf 855785093800067086) (lf 10268876937)) (node (lf 33539064422427) (lf 100065222246446) (lf 33539064422427) (lf 33539064422427)) (node (lf 9150593986187708924056) (lf 9150512894450206359592) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 2023543) (lf 140752454795278) (lf 2023543) (lf 2023543))) (node (node (lf 127005875298439) (lf 954852741401444376) (lf 1062940778772791334) (lf 127005875298439)) (node (lf 125907840344261) (lf 1008889885857398808) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 900822184887795758) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153060609606910172) (lf 950373882396278832) (lf 1153060609606910172) (lf 1153060609606910172))))) (node (node (node (node (lf 1106053) (lf 3227907) (lf 1098994319501459506) (lf 1106053)) (node (lf 31338833158153) (lf 109962102112286) (lf 140750240432170) (lf 31338833158153)) (node (lf 15503843527) (lf 1116987275789402136) (lf 15503843527) (lf 15503843527)) (node (lf 7315693605) (lf 1008922871206674478) (lf 7315693605) (lf 7315693605))) (node (node (lf 110512261111943) (lf 3326257) (lf 6124958618387998687240) (lf 110512261111943)) (node (lf 61026049810447) (lf 900822184887795747) (lf 140751447654460) (lf 61026049810447)) (node (lf 61028197556239) (lf 1134999473395925022) (lf 61028197556239) (lf 61028197556239)) (node (lf 15906726091) (lf 9150503900445091135552) (lf 15906726091) (lf 15906726091))) (node (node (lf 7748434236364146507923) (lf 3490145) (lf 8781587002582412951560) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 864774701003046936) (lf 105015642841255) (lf 105015642841255)) (node (lf 974937) (lf 927836092513239080) (lf 974937) (lf 974937)) (node (lf 1153052362330144976) (lf 140751649439752) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1288046537603203086) (lf 13087408174) (lf 140747420958740) (lf 1288046537603203086)) (node (lf 1423205656265465914) (lf 900822189719748666) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 2056403) (lf 918834391085056054) (lf 2056403) (lf 2056403)) (node (lf 13872496543863466164280) (lf 140752454975524) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1409359877) (lf 3244301) (lf 140751649833016) (lf 1409359877)) (node (lf 101716705222821) (lf 900827139132686376) (lf 882809992380973104) (lf 101716705222821)) (node (lf 99135164195684672269221896) (lf 8264961083723387158552) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449944167) (lf 9298023804341949300790) (lf 7449944167) (lf 7449944167))) (node (node (lf 1006739467) (lf 3178813) (lf 9002749773083725561864) (lf 1006739467)) (node (lf 12953460905) (lf 927847081589628992) (lf 1153035866970128452) (lf 12953460905)) (node (lf 8781650092566125265038) (lf 112155286683678) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1639378441399468108) (lf 7822347338732888768584) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 1745045) (lf 3195245) (lf 936849882931986444) (lf 1745045)) (node (lf 66524279136297) (lf 113259361976350) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827015) (lf 8264961092519480180776) (lf 1827015) (lf 1827015)) (node (lf 2007157) (lf 14965768204) (lf 2007157) (lf 2007157))) (node (node (lf 1351843) (lf 113259361976355) (lf 8560081973902582349860) (lf 1351843)) (node (lf 175926222979120) (lf 954873081829687368) (lf 175926222979120) (lf 175926222979120)) (node (lf 1843421) (lf 1008911881190768704) (lf 1843421) (lf 1843421)) (node (lf 9445854497302006923448) (lf 1099000915765919782) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1105927) (lf 3424537) (lf 122608701390916) (lf 1105927)) (node (lf 1400875) (lf 112161730093132) (lf 936849882932019256) (lf 1400875)) (node (lf 8560262142083443769480) (lf 9150449835259330035736) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500738633) (lf 7379562422871689527354) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1171471) (lf 3293509) (lf 7674638242969750470664) (lf 1171471)) (node (lf 133603213598867) (lf 954873077803057219) (lf 133603213598867) (lf 133603213598867)) (node (lf 114912858284177) (lf 1116994970222805022) (lf 114912858284177) (lf 114912858284177)) (node (lf 139104127393965) (lf 9298276018015710412876) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 31337759285257) (lf 3408249) (lf 8707601871202370748430) (lf 31337759285257)) (node (lf 136901614297241) (lf 1134999474738790440) (lf 136901614297241) (lf 136901614297241)) (node (lf 5973286937) (lf 9150449844055423057960) (lf 5973286937) (lf 5973286937)) (node (lf 16443662549) (lf 1004393985898496014) (lf 16443662549) (lf 16443662549))) (node (node (lf 8412490009117514285188) (lf 138551552508028) (lf 6789194543922755797030) (lf 8412490009117514285188)) (node (lf 1614019) (lf 1117015862554853472) (lf 1614019) (lf 1614019)) (node (lf 17248821465) (lf 1135020367338766414) (lf 17248821465) (lf 17248821465)) (node (lf 68727329366077) (lf 1098994318964588586) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 7305658333200028598407) (lf 3162407) (lf 1062977070374420584) (lf 7305658333200028598407)) (node (lf 130303739125925) (lf 109955994992675) (lf 1153035866164822072) (lf 130303739125925)) (node (lf 59928820162573) (lf 9150539907251877609496) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835899593) (lf 9298086856935755857978) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 114908697059465) (lf 3473749) (lf 882780298319200264) (lf 114908697059465)) (node (lf 134152767963284) (lf 1008922871206674467) (lf 134152767963284) (lf 134152767963284)) (node (lf 1990867) (lf 1008918473160097822) (lf 1990867) (lf 1990867)) (node (lf 17248936169) (lf 1004399483054063624) (lf 17248936169) (lf 17248936169))) (node (node (lf 12416393353) (lf 3473791) (lf 1062927584633257998) (lf 12416393353)) (node (lf 11585104750433446215706) (lf 112159850332206) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 761883) (lf 9150593959243499175976) (lf 761883) (lf 761883)) (node (lf 974963) (lf 122608298393620) (lf 974963) (lf 974963))) (node (node (lf 8486322021408760414342) (lf 1008889885857701912) (lf 1044939578295517222) (lf 8486322021408760414342)) (node (lf 117111747289221) (lf 6715371531134182948888) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 918839882200645678) (lf 1876163) (lf 1876163)) (node (lf 25636585590) (lf 1062972119417978928) (lf 25636585590) (lf 25636585590))))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 122608298688568) (lf 1597573)) (node (lf 57728186064937) (lf 116561319460894) (lf 8560226092389193351210) (lf 57728186064937)) (node (lf 1646665) (lf 900803493190025240) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 7084387493895012302902) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187370117) (lf 3277107) (lf 8559928836122088685576) (lf 110511187370117)) (node (lf 35737416622121) (lf 954865386523361338) (lf 1099008059235991612) (lf 35737416622121)) (node (lf 12322920481182758551566) (lf 105564659515422) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16040943787) (lf 9150512907644345892928) (lf 16040943787) (lf 16040943787))) (node (node (lf 1243006692703223812) (lf 3195235) (lf 8781695088973470040072) (lf 1243006692703223812)) (node (lf 135802505322663) (lf 954846693550620696) (lf 135802505322663) (lf 135802505322663)) (node (lf 974919) (lf 1135001675372658728) (lf 974919) (lf 974919)) (node (lf 1153052362061512880) (lf 122606552645644) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 1253521) (lf 107214598701110) (lf 9002947938064399990804) (lf 1253521)) (node (lf 105565935583414) (lf 1008908580776837178) (lf 105565935583414) (lf 105565935583414)) (node (lf 2056347) (lf 1135007173199233078) (lf 2056347) (lf 2056347)) (node (lf 141303956300021) (lf 950357389050527782) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 2483134469) (lf 3162383) (lf 122608700391484) (lf 2483134469)) (node (lf 128105521160357) (lf 1008898686447255592) (lf 140750240481328) (lf 128105521160357)) (node (lf 114912455614601) (lf 7379535382582227583000) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927719) (lf 8265042165009354391606) (lf 7449927719) (lf 7449927719))) (node (node (lf 10403045515) (lf 3309885) (lf 7674593206973476683784) (lf 10403045515)) (node (lf 11289668611578869858322) (lf 1008911880586788928) (lf 1153051260938453072) (lf 11289668611578869858322)) (node (lf 53331750412365) (lf 138546786975774) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127639757) (lf 8265096218100487585864) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1677910023) (lf 3342701) (lf 12751175692) (lf 1677910023)) (node (lf 66524816023577) (lf 138548129792030) (lf 66524816023577) (lf 66524816023577)) (node (lf 1630359) (lf 7379535391378320605224) (lf 1630359) (lf 1630359)) (node (lf 68727597867109) (lf 122608700391436) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1351717) (lf 116559172468820) (lf 1153022670682914852) (lf 1351717)) (node (lf 12953575601) (lf 927853683088670796) (lf 12953575601) (lf 12953575601)) (node (lf 16980353229) (lf 927851485944463432) (lf 16980353229) (lf 16980353229)) (node (lf 8389615675) (lf 1004399485335765034) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2617368583) (lf 3359007) (lf 130856850538606) (lf 2617368583)) (node (lf 10994736881380117200906) (lf 113262785298510) (lf 936853188446388280) (lf 10994736881380117200906)) (node (lf 7181279307) (lf 7822320290746845429784) (lf 7181279307) (lf 7181279307)) (node (lf 13282128667113555558440) (lf 8265006138411358617658) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 43432789794823) (lf 3457353) (lf 7674647250169005228040) (lf 43432789794823)) (node (lf 16443187379) (lf 1117002669690388552) (lf 16443187379) (lf 16443187379)) (node (lf 114912724066449) (lf 927847081589604382) (lf 114912724066449) (lf 114912724066449)) (node (lf 7449960495) (lf 9298167932724164952142) (lf 7449960495) (lf 7449960495))) (node (node (lf 10330573028832560988180) (lf 3539321) (lf 8560036925811680657422) (lf 10330573028832560988180)) (node (lf 12416524441) (lf 105564660170816) (lf 12416524441) (lf 12416524441)) (node (lf 16711885013) (lf 7822320299542938452008) (lf 16711885013) (lf 16711885013)) (node (lf 136905641205973) (lf 1004400582968360974) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 88858040197222780681601030) (lf 837753097467224088) (lf 8781442903887011250214) (lf 88858040197222780681601030)) (node (lf 46734412161093) (lf 94568200781848) (lf 46734412161093) (lf 46734412161093)) (node (lf 876645) (lf 1117015864433901664) (lf 876645) (lf 876645)) (node (lf 14020088513050675216444) (lf 950360688256548912) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 22541666164741) (lf 3326247) (lf 140753327874156) (lf 22541666164741)) (node (lf 1062946280693907620) (lf 116561319460910) (lf 1153052358839484472) (lf 1062946280693907620)) (node (lf 114912724082885) (lf 9298275989428408090648) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638012073) (lf 9150593969139103825978) (lf 15638012073) (lf 15638012073))) (node (node (lf 11879456905) (lf 3424599) (lf 140746615652360) (lf 11879456905)) (node (lf 11437512781245968695334) (lf 1135023667417153620) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 64327135043605) (lf 1008922871206674462) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248936113) (lf 1004403881100640264) (lf 17248936113) (lf 17248936113))) (node (node (lf 2080595987) (lf 107213658325027) (lf 1071961174449176590) (lf 2080595987)) (node (lf 105015911211163) (lf 136349106503726) (lf 105015911211163) (lf 105015911211163)) (node (lf 614427) (lf 102266124582958) (lf 614427) (lf 614427)) (node (lf 7986798647) (lf 950352990869733412) (lf 7986798647) (lf 7986798647))) (node (node (lf 31338833174565) (lf 1134996726496591896) (lf 8560226090190170095654) (lf 31338833174565)) (node (lf 8412670170696942895236) (lf 7527028270378879615000) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 1116998268757737518) (lf 1990891) (lf 1990891)) (node (lf 17249050873) (lf 140751649767472) (lf 17249050873) (lf 17249050873)))))) (node (node (node (node (node (lf 90117) (lf 17249018081) (lf 122608298639410) (lf 90117)) (node (lf 57727649128487) (lf 11544059934) (lf 792726996932493354) (lf 57727649128487)) (node (lf 4899528711) (lf 819749700382408728) (lf 4899528711) (lf 4899528711)) (node (lf 1876069) (lf 1117002666804314158) (lf 1876069) (lf 1876069))) (node (node (lf 9740205152083657170950) (lf 3309867) (lf 828737101985054728) (lf 9740205152083657170950)) (node (lf 26941189349391) (lf 900819991971561526) (lf 17181425724) (lf 26941189349391)) (node (lf 8707854109071898132676) (lf 864783491727163422) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8255283307) (lf 7822320312737077985344) (lf 8255283307) (lf 8255283307))) (node (node (lf 1204243) (lf 3490139) (lf 1071961174046523400) (lf 1204243)) (node (lf 105015777091763) (lf 1135043458626453624) (lf 105015777091763) (lf 105015777091763)) (node (lf 134704470204565) (lf 1135043453861691422) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248919761) (lf 936823494854443016) (lf 17248919761) (lf 17248919761))) (node (node (lf 1269899) (lf 9664225310) (lf 1153049057485979662) (lf 1269899)) (node (lf 1126004372998078634) (lf 918834389206007862) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810635) (lf 116559775957038) (lf 1810635) (lf 1810635)) (node (lf 16577781943) (lf 122608298524708) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1204363) (lf 3178761) (lf 1044957721445335096) (lf 1204363)) (node (lf 92919941079177) (lf 138551552344094) (lf 8560118009296671146032) (lf 92919941079177)) (node (lf 57729259986953) (lf 1116976278525034520) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676933) (lf 9297996782744185028662) (lf 15906676933) (lf 15906676933))) (node (node (lf 6198790635083801870468) (lf 3506487) (lf 6125057697579801018376) (lf 6198790635083801870468)) (node (lf 167130062790696) (lf 1116999922454822970) (lf 1044942878441013316) (lf 167130062790696)) (node (lf 131405666967695) (lf 123156845821982) (lf 131405666967695) (lf 131405666967695)) (node (lf 68726792478797) (lf 9150593972437638709312) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14295408787) (lf 3178857) (lf 90163980304396) (lf 14295408787)) (node (lf 9076653869361651826838) (lf 11543904286) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827033) (lf 1008898681950552104) (lf 1827033) (lf 1827033)) (node (lf 16577896691) (lf 116010288283660) (lf 16577896691) (lf 16577896691))) (node (node (lf 1843393) (lf 105562780491840) (lf 7674593222366639472676) (lf 1843393)) (node (lf 12819316918) (lf 927847086018904128) (lf 12819316918) (lf 12819316918)) (node (lf 8389402717) (lf 954865387127341114) (lf 8389402717) (lf 8389402717)) (node (lf 136905641238745) (lf 122608298541094) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 10000343173) (lf 3195157) (lf 129757338239036) (lf 10000343173)) (node (lf 128105521160329) (lf 100067101401142) (lf 1153035865627951152) (lf 128105521160329)) (node (lf 119310502109321) (lf 9150422813661565763608) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257831) (lf 9298086854736732602422) (lf 15638257831) (lf 15638257831))) (node (node (lf 909820593553129611) (lf 3506497) (lf 6789167505832317108232) (lf 909820593553129611)) (node (lf 12550856883) (lf 1116999922857476160) (lf 12550856883) (lf 12550856883)) (node (lf 1513262256791060552) (lf 1008906378532012062) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 15906676909) (lf 9298276015816687157320) (lf 15906676909) (lf 15906676909))) (node (node (lf 10268893331) (lf 3178869) (lf 936856480001851404) (lf 10268893331)) (node (lf 12416639145) (lf 864783497096069160) (lf 12416639145) (lf 12416639145)) (node (lf 5973385289) (lf 9150422822457658785832) (lf 5973385289) (lf 5973385289)) (node (lf 13724918087124272316500) (lf 129756532932620) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11611218085) (lf 123154966773827) (lf 140748494700580) (lf 11611218085)) (node (lf 17248559289) (lf 954876380364570702) (lf 17248559289) (lf 17248559289)) (node (lf 1843297) (lf 954875282731991116) (lf 1843297) (lf 1843297)) (node (lf 16980599019) (lf 116011228807210) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11208302727) (lf 3522847) (lf 1062965523690389572) (lf 11208302727)) (node (lf 837764100167843978) (lf 123156845822019) (lf 7674728341350577111096) (lf 837764100167843978)) (node (lf 15772278987) (lf 8265060162915189489688) (lf 15772278987) (lf 15772278987)) (node (lf 15638257865) (lf 7822320309438543102010) (lf 15638257865) (lf 15638257865))) (node (node (lf 79174434898054) (lf 3440975) (lf 7674674271766769500168) (lf 79174434898054)) (node (lf 16443187365) (lf 954875284275494988) (lf 16443187365) (lf 16443187365)) (node (lf 8265082710607389065360) (lf 918844280247222302) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16040943823) (lf 116007603634184) (lf 16040943823) (lf 16040943823))) (node (node (lf 84122774184073) (lf 3416479) (lf 7674638246268285353998) (lf 84122774184073)) (node (lf 1531963) (lf 123156846215264) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 9150503887250951602216) (lf 16711885001) (lf 16711885001)) (node (lf 16980549845) (lf 1044957718626762766) (lf 16980549845) (lf 16980549845))) (node (node (lf 100616656707719) (lf 900827138058944536) (lf 8781478932684030279718) (lf 100616656707719)) (node (lf 97926681115941660810297348) (lf 900803493189894168) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843843) (lf 1008906378532012078) (lf 843843) (lf 843843)) (node (lf 9445872513900345131228) (lf 950367285326413872) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 155659) (lf 3187075) (lf 1062965522482430002) (lf 155659)) (node (lf 31339370061861) (lf 107214597963806) (lf 1071950177185005610) (lf 31339370061861)) (node (lf 13893181639) (lf 918828892184739864) (lf 13893181639) (lf 13893181639)) (node (lf 7047258149) (lf 1117004865827602478) (lf 7047258149) (lf 7047258149))) (node (node (lf 110510650499207) (lf 3211569) (lf 936823494652559368) (lf 110510650499207)) (node (lf 61026184060943) (lf 1008913531129298998) (lf 140750642249788) (lf 61026184060943)) (node (lf 1062970472097464516) (lf 954855485616750622) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8255266859) (lf 7600977398250670227520) (lf 8255266859) (lf 8255266859))) (node (node (lf 3422773267) (lf 3408225) (lf 1153029265873731592) (lf 3422773267)) (node (lf 135802505339063) (lf 83572547764248) (lf 135802505339063) (lf 135802505339063)) (node (lf 9002984002601856041108) (lf 864785697729937448) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17248886961) (lf 1062965519663857672) (lf 17248886961) (lf 17248886961))) (node (node (lf 1269909) (lf 13087637648) (lf 7674674278363839266836) (lf 1269909)) (node (lf 9224227823600260169882) (lf 1116992772810670134) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056415) (lf 837769597792239670) (lf 2056415) (lf 2056415)) (node (lf 66528440393785) (lf 1062972118612672548) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 7158066364012550996100) (lf 3326217) (lf 1071979319209607224) (lf 7158066364012550996100)) (node (lf 128104984289447) (lf 837761900606865448) (lf 1062946276330930224) (lf 128104984289447)) (node (lf 57730333810761) (lf 7379517368183718068248) (lf 57730333810761) (lf 57730333810761)) (node (lf 15369543845) (lf 7822284278442500816950) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454317793767399558) (lf 3359035) (lf 8560027915313891016712) (lf 7379454317793767399558)) (node (lf 106114751766673) (lf 900827140743299136) (lf 1062977068159828072) (lf 106114751766673)) (node (lf 8781650092566125297862) (lf 102258474074142) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1639370194860933196) (lf 7822338331533634011208) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 14295441557) (lf 3309929) (lf 140749299908620) (lf 14295441557)) (node (lf 35737953558553) (lf 105562780467230) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728711) (lf 7084369471799921393704) (lf 1728711) (lf 1728711)) (node (lf 16577880243) (lf 116010825220108) (lf 16577880243) (lf 16577880243))) (node (node (lf 319523) (lf 109960827043907) (lf 1153012775078117412) (lf 319523)) (node (lf 1441187618913452080) (lf 1135012668878323776) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15101305045) (lf 918839888643194944) (lf 15101305045) (lf 15101305045)) (node (lf 9445854497302812360888) (lf 1062965521677123622) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 13221666949) (lf 3326229) (lf 134155384815676) (lf 13221666949)) (node (lf 8560118005452542083208) (lf 105564659540032) (lf 140749434224690) (lf 8560118005452542083208)) (node (lf 7969930299079227113608) (lf 7600923333064909127704) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15503777959) (lf 9150593966940080570422) (lf 15503777959) (lf 15503777959))) (node (node (lf 147339658502154) (lf 3195205) (lf 6789194527430081380360) (lf 147339658502154)) (node (lf 16308986035) (lf 927851487487967304) (lf 16308986035) (lf 16308986035)) (node (lf 114912858316945) (lf 918836583665713182) (lf 114912858316945) (lf 114912858316945)) (node (lf 139104127590605) (lf 9298113888429124780108) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12282159239) (lf 3309941) (lf 6125057700878335901710) (lf 12282159239)) (node (lf 136902151184567) (lf 954855489643642920) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120967257) (lf 7600923341861002149928) (lf 8120967257) (lf 8120967257)) (node (lf 136905641320661) (lf 134155384815628) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 15369314469) (lf 136352529252472) (lf 1153035864822644772) (lf 15369314469)) (node (lf 565315) (lf 1008922874427998292) (lf 565315) (lf 565315)) (node (lf 193520556802128) (lf 954876382243618894) (lf 193520556802128) (lf 193520556802128)) (node (lf 1135045111048913082) (lf 1044951123436044330) (lf 1135045111048913082) (lf 1135045111048913082)))) (node (node (node (lf 13355835527) (lf 3260709) (lf 1071979320820219984) (lf 13355835527)) (node (lf 1053944578863022218) (lf 107214597963822) (lf 8560226100085774745656) (lf 1053944578863022218)) (node (lf 59928551710789) (lf 8265069170114444247064) (lf 59928551710789) (lf 59928551710789)) (node (lf 16712016101) (lf 8265060181606887161914) (lf 16712016101) (lf 16712016101))) (node (node (lf 113259295359110) (lf 3375445) (lf 9002839845076273135624) (lf 113259295359110)) (node (lf 134152768077988) (lf 1008919579315667022) (lf 134152768077988) (lf 134152768077988)) (node (lf 679955) (lf 1117002666804314142) (lf 679955) (lf 679955)) (node (lf 17248936173) (lf 950350789967396872) (lf 17248936173) (lf 17248936173))) (node (node (lf 12416393365) (lf 3383707) (lf 7231952417295469838350) (lf 12416393365)) (node (lf 11584825526706189451290) (lf 102264245534766) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 761939) (lf 9298086847040151207976) (lf 761939) (lf 761939)) (node (lf 8121147507) (lf 950352989795991572) (lf 8121147507) (lf 8121147507))) (node (node (lf 819747502366670982) (lf 954870333587488792) (lf 1071947978161750054) (lf 819747502366670982)) (node (lf 112713432342661) (lf 1116976278524903448) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 1116994970222805038) (lf 1892581) (lf 1892581)) (node (lf 1139548161054703836) (lf 1004417077924724784) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 140752455090226) (lf 1138821)) (node (lf 57728185999397) (lf 109964249595934) (lf 7674728333653995716650) (lf 57728185999397)) (node (lf 13893165191) (lf 1135001674298916888) (lf 13893165191) (lf 13893165191)) (node (lf 7852564549) (lf 1135023662652096558) (lf 7852564549) (lf 7852564549))) (node (node (lf 84122371432581) (lf 3162419) (lf 6789041405042750504968) (lf 84122371432581)) (node (lf 61026049777679) (lf 900822184887869498) (lf 1062977062656868412) (lf 61026049777679)) (node (lf 61028197523471) (lf 11543101470) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726059) (lf 9298077853035035983936) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220629) (lf 3514795) (lf 9002947931467330224136) (lf 1220629)) (node (lf 105015642841239) (lf 900803498022076440) (lf 105015642841239) (lf 105015642841239)) (node (lf 729111) (lf 954857690277511208) (lf 729111) (lf 729111)) (node (lf 1153052362330144944) (lf 140752454746120) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 157232243359766) (lf 100065222246435) (lf 8560226080294565445652) (lf 157232243359766)) (node (lf 173731159187514) (lf 918836588229263418) (lf 173731159187514) (lf 173731159187514)) (node (lf 1728667) (lf 954863188104085558) (lf 1728667) (lf 1728667)) (node (lf 13872496543863466033208) (lf 950352991003951142) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 2483101701) (lf 3260685) (lf 140752455139384) (lf 2483101701)) (node (lf 97318121808009) (lf 918841537642201128) (lf 936853187909517360) (lf 97318121808009)) (node (lf 99135754527527676485877768) (lf 9150404799263056248856) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7986815079) (lf 7527172402059630149686) (lf 7986815079) (lf 7986815079))) (node (node (lf 2885787659) (lf 3195197) (lf 1153011673687425032) (lf 2885787659)) (node (lf 11879653521) (lf 927848738507571264) (lf 1153051260133146692) (lf 11879653521)) (node (lf 8781650092016033906830) (lf 116553870065694) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484331) (lf 8265069196502723313736) (lf 16980484331) (lf 16980484331))) (node (node (lf 14295408773) (lf 3244397) (lf 1044936275599491084) (lf 14295408773)) (node (lf 66524279136281) (lf 116557896908830) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023647) (lf 9150404808059149271080) (lf 2023647) (lf 2023647)) (node (lf 68727597867123) (lf 14161526796) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1368227) (lf 113259361976387) (lf 1153018272636338212) (lf 1368227)) (node (lf 106115691389105) (lf 1008916277358231624) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832804045) (lf 1116998272247857216) (lf 14832804045) (lf 14832804045)) (node (lf 9445854496202495295672) (lf 140751649685542) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1006706695) (lf 3473689) (lf 122609506697296) (lf 1006706695)) (node (lf 10994520702000933650442) (lf 112163273670732) (lf 1062950674377441336) (lf 10994520702000933650442)) (node (lf 8560262142083443753096) (lf 9298023787849274884120) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66527500509225) (lf 7527136375461634375738) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 25840603750411) (lf 3342661) (lf 8560081958509419560968) (lf 25840603750411)) (node (lf 8929061901273685835922) (lf 954873085252239432) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101206735) (lf 1135009369000722462) (lf 15101206735) (lf 15101206735)) (node (lf 9298226494919463764140) (lf 8265096221399022469198) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 48932092846089) (lf 3424633) (lf 8781388847497343172622) (lf 48932092846089)) (node (lf 12953526441) (lf 11543904302) (lf 12953526441) (lf 12953526441)) (node (lf 8120901657) (lf 9298023796645367906344) (lf 8120901657) (lf 8120901657)) (node (lf 139104933028069) (lf 950352989393338382) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1368103) (lf 107212584501272) (lf 792724797909237798) (lf 1368103)) (node (lf 1630403) (lf 1135030261064368224) (lf 1630403) (lf 1630403)) (node (lf 17248821457) (lf 1008922876307046484) (lf 17248821457) (lf 17248821457)) (node (lf 68727329235005) (lf 140751649718314) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1122313) (lf 3211559) (lf 1099005866588143720) (lf 1122313)) (node (lf 130304007577765) (lf 109964249595950) (lf 8707908139066776682552) (lf 130304007577765)) (node (lf 59928551661581) (lf 9298113859841822457880) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835899561) (lf 8265096210403906191418) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11879456911) (lf 3490133) (lf 936823494652952584) (lf 11879456911)) (node (lf 1499191) (lf 1008922871206674499) (lf 1499191) (lf 1499191)) (node (lf 1728659) (lf 1117004865827602462) (lf 1728659) (lf 1728659)) (node (lf 16040927441) (lf 950357387037261832) (lf 16040927441) (lf 16040927441))) (node (node (lf 14564139161) (lf 3506559) (lf 1071934784022216718) (lf 14564139161)) (node (lf 11585104749883086422042) (lf 113259361976366) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1007699) (lf 9298167911833444024360) (lf 1007699) (lf 1007699)) (node (lf 7986896951) (lf 936830091924209684) (lf 7986896951) (lf 7986896951))) (node (node (lf 1035927981061849222) (lf 1008913529116033048) (lf 1071961176059789350) (lf 1035927981061849222)) (node (lf 8412670172896167502018) (lf 6862945483724127797272) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 927847081589604398) (lf 1925351) (lf 1925351)) (node (lf 25636585582) (lf 1071979318672736304) (lf 25636585582) (lf 25636585582))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 950367285863284792) (lf 1138823)) (node (lf 57727649128457) (lf 123156241842206) (lf 1153052357899960362) (lf 57727649128457)) (node (lf 57729259987013) (lf 918817891967942680) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 7379535399074901999670) (lf 16443580645) (lf 16443580645))) (node (node (lf 92919001391241) (lf 3309875) (lf 1152999579059339272) (lf 92919001391241)) (node (lf 1369129474381430824) (lf 1008908577555300387) (lf 140753326932028) (lf 1369129474381430824)) (node (lf 12322920481182758518798) (lf 109962706092062) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16846250155) (lf 9298086860234290741312) (lf 16846250155) (lf 16846250155))) (node (node (lf 1243039678052057092) (lf 3228003) (lf 1153049057083326472) (lf 1243039678052057092)) (node (lf 7010591510958326464662) (lf 1008889889079164952) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 581655) (lf 819747494782418984) (lf 581655) (lf 581655)) (node (lf 1153051262549885104) (lf 116009617113100) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 1581209) (lf 102264245534755) (lf 1153035863748902932) (lf 1581209)) (node (lf 105565935583414) (lf 1116994971833925690) (lf 105565935583414) (lf 105565935583414)) (node (lf 9224371956932425629850) (lf 864793394579767354) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141303956300009) (lf 950360687585460262) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 4630618117) (lf 3244303) (lf 122609505796156) (lf 4630618117)) (node (lf 128104447385737) (lf 1008913530189774888) (lf 7674728336952530599984) (lf 128104447385737)) (node (lf 128106595147913) (lf 7527109335172172431384) (lf 128106595147913) (lf 128106595147913)) (node (lf 6912794663) (lf 9150485880549023481910) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 3350935) (lf 8560036922513145774088) (lf 11476787339)) (node (lf 11289920815357227327522) (lf 1008911876090257472) (lf 1153052360450097232) (lf 11289920815357227327522)) (node (lf 53331750412361) (lf 837769590141796382) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127639725) (lf 9150539933640156676168) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3691192343) (lf 3285391) (lf 129749620326412) (lf 3691192343)) (node (lf 66524279021593) (lf 94569275457576) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023575) (lf 7527109343968265453608) (lf 2023575) (lf 2023575)) (node (lf 68727597867093) (lf 116012436029452) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1315073083908046852) (lf 116557896908867) (lf 936838887815741476) (lf 1315073083908046852)) (node (lf 141300197744817) (lf 954875280852942924) (lf 141300197744817) (lf 141300197744817)) (node (lf 1810637) (lf 1008916279237279816) (lf 1810637) (lf 1810637)) (node (lf 1007731) (lf 950357389318963242) (lf 1007731) (lf 1007731)))) (node (node (node (lf 4764852231) (lf 3408159) (lf 134155385421940) (lf 4764852231)) (node (lf 102815948431499) (lf 116559776604244) (lf 1044939579503476792) (lf 102815948431499)) (node (lf 5167996939) (lf 8265042148516679974936) (lf 5167996939) (lf 5167996939)) (node (lf 108807751456828358694338600) (lf 9150449853951027707962) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 43433863667727) (lf 3539273) (lf 8560090965708674318344) (lf 43433863667727)) (node (lf 12013838485) (lf 1117002671837872200) (lf 12013838485) (lf 12013838485)) (node (lf 15101206733) (lf 954868679756480542) (lf 15101206733) (lf 15101206733)) (node (lf 7449927759) (lf 9150593983432754987092) (lf 7449927759) (lf 7449927759))) (node (node (lf 84628054252196339615170568) (lf 3187075) (lf 8781397854696597929998) (lf 84628054252196339615170568)) (node (lf 16711622825) (lf 109962706681928) (lf 16711622825) (lf 16711622825)) (node (lf 14564368537) (lf 8265042157312772997160) (lf 14564368537) (lf 14564368537)) (node (lf 16712114405) (lf 1004403881503293454) (lf 16712114405) (lf 16712114405))) (node (node (lf 88859811120685952419553314) (lf 837759151089598488) (lf 1153018272770555942) (lf 88859811120685952419553314)) (node (lf 55530505183301) (lf 83565970964504) (lf 55530505183301) (lf 55530505183301)) (node (lf 942181) (lf 1135030262943416416) (lf 942181) (lf 942181)) (node (lf 14020088513050138345532) (lf 1004403883784994864) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 40133852209157) (lf 3162411) (lf 140753864745076) (lf 40133852209157)) (node (lf 129754184655018) (lf 123158389325870) (lf 107764890763324) (lf 129754184655018)) (node (lf 130306155323595) (lf 94569274605598) (lf 130306155323595) (lf 130306155323595)) (node (lf 136904835670185) (lf 9298167921729048674362) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14026940553) (lf 3490135) (lf 882809989696618504) (lf 14026940553)) (node (lf 11437512781245968695318) (lf 1117015865977405536) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 102762974726248130400632900) (lf 1117009263874179102) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040730801) (lf 116007604027400) (lf 16040730801) (lf 16040730801))) (node (node (lf 2080595979) (lf 13086605347) (lf 140750240202766) (lf 2080595979)) (node (lf 138001528610987) (lf 138548129792046) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007643) (lf 105564659515438) (lf 1007643) (lf 1007643)) (node (lf 16712130803) (lf 1004399484933111844) (lf 16712130803) (lf 16712130803))) (node (node (lf 22542605918217) (lf 1135014318682636312) (lf 1153035864956862502) (lf 22542605918217)) (node (lf 8412670172895966150788) (lf 7822176175558769311768) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 1135012667535654958) (lf 1925315) (lf 1925315)) (node (lf 141304224751841) (lf 140752455073840) (lf 141304224751841) (lf 141304224751841)))))) (node (node (node (node (node (lf 90119) (lf 17249018049) (lf 950367285460631602) (lf 90119)) (node (lf 31338833174537) (lf 13087637534) (lf 1153018273038991402) (lf 31338833174537)) (node (lf 6912860231) (lf 837764098891923480) (lf 6912860231) (lf 6912860231)) (node (lf 7315726437) (lf 1135017065582231598) (lf 7315726437) (lf 7315726437))) (node (node (lf 9740205152083657170948) (lf 3326251) (lf 74770817318920) (lf 9740205152083657170948)) (node (lf 61026184060971) (lf 900827140072210486) (lf 936856480001851452) (lf 61026184060971)) (node (lf 990906280989769924) (lf 900812289282998302) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7315742795) (lf 8265042170506912530496) (lf 7315742795) (lf 7315742795))) (node (node (lf 1812111379) (lf 3539291) (lf 140750240153608) (lf 1812111379)) (node (lf 101717107957927) (lf 83572547633176) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406084) (lf 94569274654760) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17248919729) (lf 950373879711924232) (lf 17248919729) (lf 17248919729))) (node (node (lf 1532059) (lf 13087408158) (lf 1153052356020912142) (lf 1532059)) (node (lf 1126004372998078618) (lf 927841588460765238) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2056413) (lf 123156845821998) (lf 2056413) (lf 2056413)) (node (lf 1117028513516142774) (lf 1004410480049553444) (lf 1117028513516142774) (lf 1117028513516142774)))) (node (node (node (lf 1335435) (lf 3211529) (lf 1062965522885083192) (lf 1335435)) (node (lf 128104447402149) (lf 94569275613224) (lf 1153022671488221232) (lf 128104447402149)) (node (lf 57729796874309) (lf 1134990677302951960) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 7379562420672666271798) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379382255801213173892) (lf 3522871) (lf 6493992579054663139336) (lf 7379382255801213173892)) (node (lf 106114751766697) (lf 1135009369000722467) (lf 140750643249220) (lf 106114751766697)) (node (lf 131405532717255) (lf 136350985551902) (lf 131405532717255) (lf 131405532717255)) (node (lf 68726792429645) (lf 9298167925027583557696) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1253525) (lf 3211625) (lf 828753594659684364) (lf 1253525)) (node (lf 9076653868811560468630) (lf 9664053278) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777863) (lf 1116985074618056744) (lf 1777863) (lf 1777863)) (node (lf 16846332147) (lf 122607358050316) (lf 16846332147) (lf 16846332147))) (node (node (lf 12953264273) (lf 107215269789760) (lf 8560036937906308562980) (lf 12953264273)) (node (lf 1581121) (lf 954868683783176256) (lf 1581121) (lf 1581121)) (node (lf 6241820749) (lf 1008908582655885370) (lf 6241820749) (lf 6241820749)) (node (lf 141303956185273) (lf 950367284655325222) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 11074084997) (lf 3227925) (lf 130856044576828) (lf 11074084997)) (node (lf 6789194545579406164104) (lf 102266125443130) (lf 1153051258790969392) (lf 6789194545579406164104)) (node (lf 128106595131529) (lf 9297996766251510611992) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 8265096208204882935862) (lf 16577847527) (lf 16577847527))) (node (node (lf 147335430619140) (lf 3522881) (lf 7231889363602151653384) (lf 147335430619140)) (node (lf 12282388627) (lf 1135012670153392192) (lf 12282388627) (lf 12282388627)) (node (lf 114912858317001) (lf 1135007169977434142) (lf 114912858317001) (lf 114912858317001)) (node (lf 16980484301) (lf 7822347340931912024140) (lf 16980484301) (lf 16980484301))) (node (node (lf 10268893319) (lf 3195253) (lf 140750642249740) (lf 10268893319)) (node (lf 12416639129) (lf 900812294115098664) (lf 12416639129) (lf 12416639129)) (node (lf 8120901717) (lf 9297996775047603634216) (lf 8120901717) (lf 8120901717)) (node (lf 13724936101522781798484) (lf 129757338238988) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 95119098552453) (lf 123158389719136) (lf 1044939578161299492) (lf 95119098552453)) (node (lf 17248559281) (lf 1008919575893114958) (lf 17248559281) (lf 17248559281)) (node (lf 1585320401323098192) (lf 1008918478260535372) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 16980598971) (lf 122608298573866) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13355786375) (lf 3178789) (lf 1098994320709419076) (lf 13355786375)) (node (lf 1053944578930204834) (lf 123158389948512) (lf 8560172056890246201400) (lf 1053944578930204834)) (node (lf 13893197963) (lf 9150503878454858579992) (lf 13893197963) (lf 13893197963)) (node (lf 15638257833) (lf 8265042167208377647162) (lf 15638257833) (lf 15638257833))) (node (node (lf 927820697673220230) (lf 3457359) (lf 8560117987306438590472) (lf 927820697673220230)) (node (lf 16443187349) (lf 1008918479804039244) (lf 16443187349) (lf 16443187349)) (node (lf 1728595) (lf 927851479636181022) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 122604673400840) (lf 16040911055) (lf 16040911055))) (node (node (lf 12416393367) (lf 3441021) (lf 8781442890692871716878) (lf 12416393367)) (node (lf 33539064487979) (lf 136350985748600) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564270233) (lf 9298077839840896450600) (lf 14564270233) (lf 14564270233)) (node (lf 16443547861) (lf 1071979316391034894) (lf 16443547861) (lf 16443547861))) (node (node (lf 127005875314855) (lf 918841536568459288) (lf 1153022670817132582) (lf 127005875314855)) (node (lf 97926681115943859833552900) (lf 918817891967811608) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942187) (lf 1135007169977434158) (lf 942187) (lf 942187)) (node (lf 1153060609606975724) (lf 1004410480854859824) (lf 1153060609606975724) (lf 1153060609606975724))))) (node (node (node (node (lf 548875) (lf 3195139) (lf 1071972721737187378) (lf 548875)) (node (lf 26940786647049) (lf 107214866432030) (lf 140748897353770) (lf 26940786647049)) (node (lf 15503794375) (lf 954857689203769368) (lf 15503794375) (lf 15503794375)) (node (lf 7852630117) (lf 1135019264605519918) (lf 7852630117) (lf 7852630117))) (node (node (lf 92919001325703) (lf 3244337) (lf 1044909887320064008) (lf 92919001325703)) (node (lf 25841409253391) (lf 864793393975787578) (lf 1044949469739221052) (lf 25841409253391)) (node (lf 1062970472298815684) (lf 1008898681950502942) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 7181262891) (lf 7822338327135587500096) (lf 7181262891) (lf 7181262891))) (node (node (lf 10134659219) (lf 3440993) (lf 8560226073697495678984) (lf 10134659219)) (node (lf 101717107859607) (lf 819738704729260056) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 900814494748966952) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 15638077617) (lf 1062972116733624328) (lf 15638077617) (lf 15638077617))) (node (node (lf 1810581) (lf 9664053283) (lf 936830091722719252) (lf 1810581)) (node (lf 68723839311931) (lf 1135007171320184886) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826971) (lf 864791195556511798) (lf 1826971) (lf 1826971)) (node (lf 66528306077753) (lf 1071979317867429924) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1089541) (lf 3178765) (lf 1098994319904112696) (lf 1089541)) (node (lf 128105521160359) (lf 837761894164414504) (lf 1071953475719888944) (lf 128105521160359)) (node (lf 57729796874249) (lf 7527091320773662916632) (lf 57729796874249) (lf 57729796874249)) (node (lf 9003074085041038983332) (lf 8265006136212335362102) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7379454317793767399556) (lf 3391803) (lf 8707601867903835865096) (lf 7379454317793767399556)) (node (lf 12953460909) (lf 918841539252813888) (lf 1071984267414585448) (lf 12953460909)) (node (lf 8191291231262545068174) (lf 105557411610654) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1639378441399517260) (lf 8265060189303468556360) (lf 1639378441399517260) (lf 1639378441399517260))) (node (node (lf 1220741) (lf 3342697) (lf 104465953128460) (lf 1220741)) (node (lf 66524816023607) (lf 109960827043870) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023635) (lf 7600878305864728363048) (lf 2023635) (lf 2023635)) (node (lf 16846315699) (lf 122607894986764) (lf 16846315699) (lf 16846315699))) (node (node (lf 352291) (lf 112159850332227) (lf 6789194542823244169252) (lf 352291)) (node (lf 175926223011896) (lf 918844284810657864) (lf 175926223011896) (lf 175926223011896)) (node (lf 15101305037) (lf 927847087897952320) (lf 15101305037) (lf 15101305037)) (node (lf 9445854497302812229816) (lf 1062972118746890278) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 13221798021) (lf 3375385) (lf 17181597756) (lf 13221798021)) (node (lf 8560118009301034123400) (lf 107215270019136) (lf 140750240497714) (lf 8560118009301034123400)) (node (lf 8560226109437932765320) (lf 7822284261949826400280) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9076870068535266164902) (lf 9298167919530025418806) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1207006482449645572) (lf 3227973) (lf 855780695350837256) (lf 1207006482449645572)) (node (lf 102816619585683) (lf 954873077803057187) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085573321) (lf 954865381221548062) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104127590573) (lf 9150593979034708475980) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 819738705199775878) (lf 3252619) (lf 7674584203072756809742) (lf 819738705199775878)) (node (lf 101717107875993) (lf 1008898685172187176) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510288921) (lf 7822284270745919422504) (lf 6510288921) (lf 6510288921)) (node (lf 16712114419) (lf 17181696012) (lf 16712114419) (lf 16712114419))) (node (node (lf 11611185285) (lf 138549405024380) (lf 8781695104366632828964) (lf 11611185285)) (node (lf 581699) (lf 1117009265485086804) (lf 581699) (lf 581699)) (node (lf 193520556769360) (lf 1008919577772163150) (lf 193520556769360) (lf 193520556769360)) (node (lf 2072701) (lf 1062965521945559082) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208417415) (lf 3309861) (lf 140751650029648) (lf 11208417415)) (node (lf 97318390292645) (lf 107214866432046) (lf 8707800052675719594040) (lf 97318390292645)) (node (lf 59928820162629) (lf 9298086838244058185752) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241481) (lf 9298077849736501100602) (lf 15638241481) (lf 15638241481))) (node (node (lf 9731956873) (lf 3391829) (lf 1153022668803866632) (lf 9731956873)) (node (lf 134152768077972) (lf 1117005970372755534) (lf 134152768077972) (lf 134152768077972)) (node (lf 1745107) (lf 1135017065582231582) (lf 1745107) (lf 1745107)) (node (lf 16040960209) (lf 1004393985495842824) (lf 16040960209) (lf 16040960209))) (node (node (lf 14563877013) (lf 3408255) (lf 8560117990604973473806) (lf 14563877013)) (node (lf 11585104750433446281258) (lf 105562780467246) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 761931) (lf 9150539916047970631720) (lf 761931) (lf 761931)) (node (lf 991351) (lf 1004399483859370004) (lf 991351) (lf 991351))) (node (node (lf 1035927981128999074) (lf 1008889885857439768) (lf 140748628918310) (lf 1035927981128999074)) (node (lf 125908377215173) (lf 1134990677302820888) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 1135009369000722478) (lf 1925349) (lf 1925349)) (node (lf 1153060609204256988) (lf 1044957720908464176) (lf 1153060609204256988) (lf 1153060609204256988))))) (node (node (node (node (lf 1204357) (lf 3260675) (lf 116010825252920) (lf 1204357)) (node (lf 57727112224777) (lf 112163272884254) (lf 8560172049193664806954) (lf 57727112224777)) (node (lf 15503777927) (lf 837753097467314200) (lf 15503777927) (lf 15503777927)) (node (lf 7852564517) (lf 1117015860944044078) (lf 7852564517) (lf 7852564517))) (node (node (lf 92918464454789) (lf 3195187) (lf 7231763262812585050120) (lf 92918464454789)) (node (lf 11142328842871013425166) (lf 918836589504331834) (lf 140753058463804) (lf 11142328842871013425166)) (node (lf 12322920481182758551622) (lf 100067101294622) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16846282987) (lf 7822347334334842257472) (lf 16846282987) (lf 16846282987))) (node (node (lf 46730922074131) (lf 3539297) (lf 1153035862943596552) (lf 46730922074131)) (node (lf 135801968418983) (lf 918817896531591192) (lf 135801968418983) (lf 135801968418983)) (node (lf 974931) (lf 1008900885806055464) (lf 974931) (lf 974931)) (node (lf 1071986469257216176) (lf 122605076070412) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 157232243359758) (lf 100066498052150) (lf 8707800032884510294036) (lf 157232243359758)) (node (lf 173731159212093) (lf 927843787484020794) (lf 173731159212093) (lf 173731159212093)) (node (lf 2056395) (lf 1008906383632629814) (lf 2056395) (lf 2056395)) (node (lf 13872496543862660726840) (lf 950356289538883622) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 4630585349) (lf 3293453) (lf 14966833212) (lf 4630585349)) (node (lf 128104984289445) (lf 927848736896958504) (lf 1044939578966605872) (lf 128104984289445)) (node (lf 99135754527527676485861384) (lf 9297978751853001097240) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274567) (lf 7600959378354602573878) (lf 7047274567) (lf 7047274567))) (node (node (lf 2885804043) (lf 3244349) (lf 6494001586253917896712) (lf 2885804043)) (node (lf 864788446778294416) (lf 954870336271843392) (lf 1153052359644790852) (lf 864788446778294416)) (node (lf 1712209) (lf 123151745138718) (lf 1712209) (lf 1712209)) (node (lf 15906726093) (lf 9150512912042392404040) (lf 15906726093) (lf 15906726093))) (node (node (lf 1237015) (lf 3260781) (lf 1062950674377408524) (lf 1237015)) (node (lf 35737953443865) (lf 123154966773790) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826967) (lf 9297978760649094119464) (lf 1826967) (lf 1826967)) (node (lf 66528306159701) (lf 14966833164) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1400995) (lf 113262785069134) (lf 855785095276462116) (lf 1400995)) (node (lf 12953575609) (lf 1117002668415320136) (lf 12953575609) (lf 12953575609)) (node (lf 16980353237) (lf 1135012670757371968) (lf 16980353237) (lf 16980353237)) (node (lf 2056315) (lf 140752454991910) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2617319431) (lf 3490073) (lf 127558315655272) (lf 2617319431)) (node (lf 10994736881380318601250) (lf 113261241024547) (lf 140749836877880) (lf 10994736881380318601250)) (node (lf 1663051) (lf 7527172385566955733016) (lf 1663051) (lf 1663051)) (node (lf 13282196222757368004680) (lf 7600923351756606799930) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 43432789794827) (lf 3162439) (lf 1153018270757289992) (lf 43432789794827)) (node (lf 12416606373) (lf 1008916278633300040) (lf 12416606373) (lf 12416606373)) (node (lf 14027448465) (lf 900825483422728222) (lf 14027448465) (lf 14027448465)) (node (lf 1957999) (lf 9298113889528636407886) (lf 1957999) (lf 1957999))) (node (node (lf 10330428896601853558792) (lf 3449251) (lf 747675607495917582) (lf 10330428896601853558792)) (node (lf 12953526425) (lf 100067102031926) (lf 12953526425) (lf 12953526425)) (node (lf 15101272277) (lf 7527172394363048755240) (lf 15101272277) (lf 15101272277)) (node (lf 139104933028053) (lf 1004399483456716814) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 30239724216359) (lf 878294296514854936) (lf 855780697364103206) (lf 30239724216359)) (node (lf 1663171) (lf 1135043455203901560) (lf 1663171) (lf 1663171)) (node (lf 9445746397716005191888) (lf 1117009267364134996) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 14020088513050675347548) (lf 950357389721616432) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 22541666164743) (lf 3227943) (lf 140753059438696) (lf 22541666164743)) (node (lf 96768634470564) (lf 112163272884270) (lf 1153049060304551992) (lf 96768634470564)) (node (lf 100344827939109294114947140) (lf 9150593950447406153752) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16712016073) (lf 9150539925943575281722) (lf 16712016073) (lf 16712016073))) (node (node (lf 14026940559) (lf 3539285) (lf 1044909887320457224) (lf 14026940559)) (node (lf 31339772796967) (lf 1008922877850550356) (lf 31339772796967) (lf 31339772796967)) (node (lf 1744981) (lf 1135019264605519902) (lf 1744981) (lf 1744981)) (node (lf 16040927409) (lf 1004400582565707784) (lf 16040927409) (lf 16040927409))) (node (node (lf 7969822186296669536392) (lf 3539327) (lf 140747018305550) (lf 7969822186296669536392)) (node (lf 105015911276715) (lf 116557896908846) (lf 105015911276715) (lf 105015911276715)) (node (lf 679963) (lf 9298275998224501112872) (lf 679963) (lf 679963)) (node (lf 974951) (lf 140752454844436) (lf 974951) (lf 974951))) (node (node (lf 1384489) (lf 1116999920173121560) (lf 140750240399398) (lf 1384489)) (node (lf 7822338331541218279556) (lf 7084306412609045069848) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 954868679756480558) (lf 1990887) (lf 1990887)) (node (lf 25636552814) (lf 1098994319367241776) (lf 25636552814) (lf 25636552814))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1004410481391730744) (lf 1204359)) (node (lf 57728185999369) (lf 123158389325854) (lf 8781451916583824146480) (lf 57728185999369)) (node (lf 40136939708425) (lf 927825091356901400) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 7527109351664846848054) (lf 15638241477) (lf 15638241477))) (node (node (lf 110511187435657) (lf 3326259) (lf 6789068426640514777096) (lf 110511187435657)) (node (lf 1369129474381430824) (lf 1008908582051905594) (lf 140753461166140) (lf 1369129474381430824)) (node (lf 12322920480632667160590) (lf 112161729380382) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 15772246187) (lf 8265096213702441074752) (lf 15772246187) (lf 15772246187))) (node (node (lf 1243039678253408260) (lf 3260771) (lf 1153052355618258952) (lf 1243039678253408260)) (node (lf 9076653869361651925158) (lf 1116976280136253464) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 974871) (lf 837761893560336424) (lf 974871) (lf 974871)) (node (lf 1990771) (lf 122606686879756) (lf 1990771) (lf 1990771))) (node (node (lf 1843353) (lf 102264245608506) (lf 6494001601647080685604) (lf 1843353)) (node (lf 105565935583414) (lf 1135009370343440442) (lf 105565935583414) (lf 105565935583414)) (node (lf 1810525) (lf 900822191598796858) (lf 1810525) (lf 1810525)) (node (lf 141303956283625) (lf 1004403883113906214) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 2483200005) (lf 3293455) (lf 127557509644348) (lf 2483200005)) (node (lf 101716705222793) (lf 11543101475) (lf 8560172052492199690288) (lf 101716705222793)) (node (lf 128107132035269) (lf 7600896311467144855576) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 9298059833138968330294) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624270987) (lf 3375425) (lf 8707610875103090622472) (lf 13624270987)) (node (lf 11289920813158002606098) (lf 1008913531800387648) (lf 1153055658985029712) (lf 11289920813158002606098)) (node (lf 53331750395977) (lf 864791188308672542) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307900154029) (lf 9298113886230101524552) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2080563219) (lf 3342703) (lf 17180360716) (lf 2080563219)) (node (lf 11511056563710617518104) (lf 92368640786472) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 9076798002143725928598) (lf 7600896320263237877800) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 66528306045013) (lf 122609505796108) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1315106069458231330) (lf 116561319952468) (lf 1044925280483246116) (lf 1315106069458231330)) (node (lf 17248559295) (lf 1008918476381487180) (lf 17248559295) (lf 17248559295)) (node (lf 2072797) (lf 1117002670294368328) (lf 2072797) (lf 2072797)) (node (lf 1007723) (lf 1004400584847409194) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4765048839) (lf 3440927) (lf 17181696190) (lf 4765048839)) (node (lf 129205167038635) (lf 116561320181844) (lf 1062953978012991544) (lf 129205167038635)) (node (lf 13893214411) (lf 9150485864056349065240) (lf 13893214411) (lf 13893214411)) (node (lf 13282196222757367775272) (lf 9298023806540972556346) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 9961593105863866925062) (lf 3391821) (lf 828737102253850632) (lf 9961593105863866925062)) (node (lf 16443138213) (lf 1135017070347386952) (lf 16443138213) (lf 16443138213)) (node (lf 14027432081) (lf 1008911876090232862) (lf 14027432081) (lf 14027432081)) (node (lf 7449927727) (lf 9298167936022699835476) (lf 7449927727) (lf 7449927727))) (node (node (lf 10330573028832560988168) (lf 3219847) (lf 765690006005432334) (lf 10330573028832560988168)) (node (lf 16711622809) (lf 112161729937484) (lf 16711622809) (lf 16711622809)) (node (lf 15101272265) (lf 9150485872852442087464) (lf 15101272265) (lf 15101272265)) (node (lf 16712114389) (lf 116008006680590) (lf 16712114389) (lf 16712114389))) (node (node (lf 88859811084653856798556166) (lf 837753098071392280) (lf 855785095410679846) (lf 88859811084653856798556166)) (node (lf 55531042086981) (lf 819738698689265688) (lf 55531042086981) (lf 55531042086981)) (node (lf 827459) (lf 1135043457082949752) (lf 827459) (lf 827459)) (node (lf 14020088509751603462204) (lf 116010288382000) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 40134926082057) (lf 3195179) (lf 738665108095467528) (lf 40134926082057)) (node (lf 129753983303844) (lf 136352529055790) (lf 114361960628284) (lf 129753983303844)) (node (lf 121510062301381) (lf 92362064068638) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150634525732254580904) (lf 9298276008120105762874) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 114910844559497) (lf 3359067) (lf 936853185225162760) (lf 114910844559497)) (node (lf 93696104703966975552176150) (lf 1135030259721961507) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762089264516544363790356) (lf 1135023662652096542) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17248919785) (lf 122604673794056) (lf 17248919785) (lf 17248919785))) (node (node (lf 3959676955) (lf 89620399390744) (lf 7674728318260832927758) (lf 3959676955)) (node (lf 102816351084699) (lf 837769595913191478) (lf 102816351084699) (lf 102816351084699)) (node (lf 12765696388744587329562) (lf 109962706092078) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 16712130791) (lf 1004400584444756004) (lf 16712130791) (lf 16712130791))) (node (node (lf 57727112241189) (lf 92361661374494) (lf 8707908129171172032550) (lf 57727112241189)) (node (lf 1630279) (lf 8264898033328603856920) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 927851479636181038) (lf 1925283) (lf 1925283)) (node (lf 141304224751809) (lf 950360688390766642) (lf 141304224751809) (lf 141304224751809)))))) (node (node (node (node (node (lf 155655) (lf 1157563659344150720) (lf 1044951123972915250) (lf 155655)) (node (lf 57728185999399) (lf 13086605342) (lf 1153022671085568042) (lf 57728185999399)) (node (lf 5302181895) (lf 864785696656195608) (lf 5302181895) (lf 5302181895)) (node (lf 7852597349) (lf 954875276826345518) (lf 7852597349) (lf 7852597349))) (node (node (lf 84122371432583) (lf 3457327) (lf 104462731542536) (lf 84122371432583)) (node (lf 26941189316623) (lf 927848737836482614) (lf 1044942872669356092) (lf 26941189316623)) (node (lf 1062963875027697860) (lf 918826688060915742) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7315742763) (lf 9150485886046581620800) (lf 7315742763) (lf 7315742763))) (node (node (lf 3422724115) (lf 3318163) (lf 7674728314962298044424) (lf 3422724115)) (node (lf 105015777091751) (lf 756688309945958424) (lf 105015777091751) (lf 105015777091751)) (node (lf 8117540287063797563540) (lf 819749701456150568) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 15906513073) (lf 1004417075240370184) (lf 15906513073) (lf 15906513073))) (node (node (lf 12550627475) (lf 92369916657704) (lf 7674593213570546450452) (lf 12550627475)) (node (lf 1126004372998013082) (lf 954863186225037366) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810587) (lf 136350985551918) (lf 1810587) (lf 1810587)) (node (lf 2039929) (lf 1004417077119418404) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597579) (lf 3227913) (lf 1062972119954849848) (lf 1597579)) (node (lf 101716705222823) (lf 819747502097350696) (lf 104465416290352) (lf 101716705222823)) (node (lf 44535120437257) (lf 6863008534118911098904) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 7527136373262611120182) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379454313395251101828) (lf 3211577) (lf 6789140484234552836104) (lf 7379454313395251101828)) (node (lf 97318390276241) (lf 1135009369000796218) (lf 1044949475510779984) (lf 97318390276241)) (node (lf 113813078204559) (lf 138550008840222) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788191944845590604) (lf 9298276011418640646208) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 14295441557) (lf 3228009) (lf 91263491948556) (lf 14295441557)) (node (lf 1515577) (lf 100065222246430) (lf 1515577) (lf 1515577)) (node (lf 2023641) (lf 1134999473395974184) (lf 2023641) (lf 2023641)) (node (lf 16443662515) (lf 116010422517772) (lf 16443662515) (lf 16443662515))) (node (node (lf 123158188458128) (lf 109960827043875) (lf 8707610890496253411364) (lf 123158188458128)) (node (lf 35738222010417) (lf 1008911879311720512) (lf 35738222010417) (lf 35738222010417)) (node (lf 8389369941) (lf 1116994973712973882) (lf 8389369941) (lf 8389369941)) (node (lf 141303956054201) (lf 950373881725190182) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 13221568645) (lf 3277077) (lf 130856849883196) (lf 13221568645)) (node (lf 8560118009301034123428) (lf 105564659515427) (lf 1153022671622438962) (lf 8560118009301034123428)) (node (lf 128107132035209) (lf 7379562404179991855128) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911015) (lf 9150539923744552026166) (lf 16040911015) (lf 16040911015))) (node (node (lf 1207006482449645572) (lf 3547567) (lf 7674611221371986198536) (lf 1207006482449645572)) (node (lf 16308953267) (lf 918844280247222307) (lf 16308953267) (lf 16308953267)) (node (lf 123709085573325) (lf 864793387331960862) (lf 123709085573325) (lf 123709085573325)) (node (lf 16980484269) (lf 8265096220299510841420) (lf 16980484269) (lf 16980484269))) (node (node (lf 12282175639) (lf 3228021) (lf 140751447654412) (lf 12282175639)) (node (lf 16711622839) (lf 918826692624613416) (lf 16711622839) (lf 16711622839)) (node (lf 5973385241) (lf 7379562412976084877352) (lf 5973385241) (lf 5973385241)) (node (lf 13724936103172250566740) (lf 130856849883148) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 125905692598437) (lf 136350381768824) (lf 140750240383012) (lf 125905692598437)) (node (lf 1153027620231119024) (lf 1117005966950203470) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1585320401323098192) (lf 1117004869317623884) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 16846315707) (lf 950367284923760682) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 10134610055) (lf 3195173) (lf 140751649931332) (lf 10134610055)) (node (lf 1053936882281627786) (lf 138550009159804) (lf 8707746009480191049784) (lf 1053936882281627786)) (node (lf 8634004080183119200394) (lf 9298077831044803428376) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835915977) (lf 9150485882748046737466) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 113259362508938) (lf 3211601) (lf 8707691939896383438856) (lf 113259362508938)) (node (lf 16443023509) (lf 1117004870861127756) (lf 16443023509) (lf 16443023509)) (node (lf 696403) (lf 954873077803057182) (lf 696403) (lf 696403)) (node (lf 131407344877774) (lf 1004380791356112904) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 101715094462601) (lf 3506557) (lf 8781451897892126474254) (lf 101715094462601)) (node (lf 33539064487963) (lf 138550009004156) (lf 33539064487963) (lf 33539064487963)) (node (lf 16711884953) (lf 8265069178910537269288) (lf 16711884953) (lf 16711884953)) (node (lf 9298276040563618513108) (lf 1099000914155307022) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 127004935774343) (lf 927848735823216664) (lf 1044926379994873894) (lf 127004935774343)) (node (lf 117111747322053) (lf 954846689523646488) (lf 117111747322053) (lf 117111747322053)) (node (lf 942147) (lf 864793387331960878) (lf 942147) (lf 942147)) (node (lf 1153060609606975708) (lf 936845485086998576) (lf 1153060609606975708) (lf 1153060609606975708))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 1071979318806954034) (lf 77978150488493595035746308)) (node (lf 57727649128485) (lf 107215269134366) (lf 1071961176328224810) (lf 57727649128485)) (node (lf 13490512007) (lf 1008900884732313624) (lf 13490512007) (lf 13490512007)) (node (lf 7315693637) (lf 1008919572671741998) (lf 7315693637) (lf 7315693637))) (node (node (lf 110511187370119) (lf 3309873) (lf 6051171642093026263048) (lf 110511187370119)) (node (lf 61026049810471) (lf 878307492936286266) (lf 1062963868517138492) (lf 61026049810471)) (node (lf 61028331806735) (lf 1116985074618007582) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040960235) (lf 8265060184905422045248) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013707411) (lf 3473761) (lf 8707800026287440527368) (lf 12013707411)) (node (lf 135802102669479) (lf 837753103238774808) (lf 135802102669479) (lf 135802102669479)) (node (lf 729159) (lf 918828893258481704) (lf 729159) (lf 729159)) (node (lf 17248690353) (lf 1098994316682887176) (lf 17248690353) (lf 17248690353))) (node (node (lf 14765211796) (lf 9664225326) (lf 1062930883168141332) (lf 14765211796)) (node (lf 173727132655674) (lf 864793392700719162) (lf 173727132655674) (lf 173727132655674)) (node (lf 1728715) (lf 900819992575541302) (lf 1728715) (lf 1728715)) (node (lf 13872496543863466164312) (lf 1099000915631702052) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 872488965) (lf 3195149) (lf 1099000916973879352) (lf 872488965)) (node (lf 128104447402121) (lf 900812289282998307) (lf 140749300006960) (lf 128104447402121)) (node (lf 99135754527527676485877828) (lf 7822239225953552613400) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892455) (lf 9150449851752004452406) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 3506491) (lf 8781388844198808289288) (lf 1138699)) (node (lf 11879686289) (lf 927847081589604387) (lf 140753059168360) (lf 11879686289)) (node (lf 8781650092566125297806) (lf 109955994992670) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429788191944845590604) (lf 9150503904843137646664) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 14295408773) (lf 3178861) (lf 882806686598234124) (lf 14295408773)) (node (lf 31339772715033) (lf 112159850332190) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728663) (lf 7822239234749645635624) (lf 1728663) (lf 1728663)) (node (lf 9224480056519836713138) (lf 14160461836) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 417827) (lf 112163273441356) (lf 855780697229885476) (lf 417827)) (node (lf 175926223011888) (lf 927851484065415240) (lf 175926223011888) (lf 175926223011888)) (node (lf 16980386013) (lf 954868685662224448) (lf 16980386013) (lf 16980386013)) (node (lf 9187586568371679461560) (lf 1098994318696153126) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 882795696851320965) (lf 3408153) (lf 17181696060) (lf 882795696851320965)) (node (lf 8560118009301034107016) (lf 109962706837576) (lf 104465953161272) (lf 8560118009301034107016)) (node (lf 8560262138234951729288) (lf 8265006119719660945432) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908841) (lf 9298276005921082507318) (lf 1908841) (lf 1908841))) (node (node (lf 147339658502148) (lf 3260741) (lf 7231916385199915925512) (lf 147339658502148)) (node (lf 133603213631667) (lf 954873083104755784) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027448521) (lf 1008908577555300382) (lf 14027448521) (lf 14027448521)) (node (lf 130307497500845) (lf 9298167931624653324364) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1253401) (lf 3375481) (lf 8560027918612425900046) (lf 1253401)) (node (lf 136901614297257) (lf 1116985076229275688) (lf 136901614297257) (lf 136901614297257)) (node (lf 8120901705) (lf 8265006128515753967656) (lf 8120901705) (lf 8120901705)) (node (lf 16980549875) (lf 1004392886386851854) (lf 16980549875) (lf 16980549875))) (node (node (lf 15369347237) (lf 138548129792067) (lf 765703200144965670) (lf 15369347237)) (node (lf 614467) (lf 1135023663994601556) (lf 614467) (lf 614467)) (node (lf 15101272273) (lf 1117005968829251662) (lf 15101272273) (lf 15101272273)) (node (lf 68727732084797) (lf 1071972721200316458) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 13356032135) (lf 3326245) (lf 1062977069569114216) (lf 13356032135)) (node (lf 130304007577771) (lf 107215269134382) (lf 9002947957855609290808) (lf 130304007577771)) (node (lf 44535388872717) (lf 8265096191712208519192) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241449) (lf 8265069188806141919290) (lf 15638241449) (lf 15638241449))) (node (node (lf 97316511015049) (lf 3424597) (lf 104462731935752) (lf 97316511015049)) (node (lf 134152365310100) (lf 1135020368882270286) (lf 134152365310100) (lf 134152365310100)) (node (lf 1728707) (lf 954875276826345502) (lf 1728707) (lf 1728707)) (node (lf 16040960177) (lf 950352988990685192) (lf 16040960177) (lf 16040960177))) (node (node (lf 101715094446217) (lf 3441023) (lf 1044913185855340558) (lf 101715094446217)) (node (lf 11585104750433446281242) (lf 109960827043886) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1007709) (lf 9298113868637915480104) (lf 1007709) (lf 1007709)) (node (lf 8121147447) (lf 116008409333780) (lf 8121147447) (lf 8121147447))) (node (node (lf 1035920284480454790) (lf 1008895936929988632) (lf 882809991709884454) (lf 1035920284480454790)) (node (lf 117111478853765) (lf 774711505085333528) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 900825483422728238) (lf 1990885) (lf 1990885)) (node (lf 210014909153390) (lf 1062965522348212272) (lf 210014909153390) (lf 210014909153390))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 122607895019576) (lf 1335429)) (node (lf 31339370061833) (lf 113262784528414) (lf 1153029268155433002) (lf 31339370061833)) (node (lf 8486430125394151096454) (lf 864774695634190360) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 1135030259721961518) (lf 6778560549) (lf 6778560549))) (node (node (lf 110510650499205) (lf 3227955) (lf 7674485120582419595272) (lf 110510650499205)) (node (lf 1450033) (lf 927848738104918074) (lf 1071986461069115452) (lf 1450033)) (node (lf 12322785372643846045710) (lf 102266124582942) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16040943819) (lf 8265069192104676802624) (lf 16040943819) (lf 16040943819))) (node (node (lf 46730922074117) (lf 3162467) (lf 8707908112678497615880) (lf 46730922074117)) (node (lf 105015642742935) (lf 927825095786348568) (lf 105015642742935) (lf 105015642742935)) (node (lf 679959) (lf 1116987276863143976) (lf 679959) (lf 679959)) (node (lf 1153052362329948336) (lf 122605478772748) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 157232243326990) (lf 100065222352950) (lf 8781587009179482718228) (lf 157232243326990)) (node (lf 106115691405495) (lf 954865385248292922) (lf 106115691405495) (lf 106115691405495)) (node (lf 1663131) (lf 1116992774689718326) (lf 1663131) (lf 1663131)) (node (lf 13872496542763149099064) (lf 1004399485067329574) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1409392645) (lf 3326221) (lf 116011630624828) (lf 1409392645)) (node (lf 101716168319113) (lf 1008898681950502947) (lf 1071961176730878000) (lf 101716168319113)) (node (lf 128106595147973) (lf 7084387477402337886232) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 7822320307239519846454) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033517067) (lf 3277117) (lf 6789149491433807593480) (lf 5033517067)) (node (lf 1466419) (lf 1008911876090232867) (lf 1153049061915164752) (lf 1466419)) (node (lf 44535523156041) (lf 136347495284766) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906726061) (lf 9298086864632337252424) (lf 15906726061) (lf 15906726061))) (node (node (lf 2080579607) (lf 3309933) (lf 140749836845068) (lf 2080579607)) (node (lf 66524816023593) (lf 136349106503710) (lf 66524816023593) (lf 66524816023593)) (node (lf 2023623) (lf 7084387486198430908456) (lf 2023623) (lf 2023623)) (node (lf 68727329415253) (lf 116011630624780) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1466531) (lf 116557896908835) (lf 8560118002699601379364) (lf 1466531)) (node (lf 141300197744825) (lf 1135017066924834888) (lf 141300197744825) (lf 141300197744825)) (node (lf 1810645) (lf 918844286689706056) (lf 1810645) (lf 1810645)) (node (lf 1024123) (lf 950356289807319082) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4764803079) (lf 3522841) (lf 129757338910828) (lf 4764803079)) (node (lf 10994736874783047434250) (lf 113261241024579) (lf 882809992917844024) (lf 10994736874783047434250)) (node (lf 5302231115) (lf 7600959361861928157208) (lf 5302231115) (lf 5302231115)) (node (lf 13282196222757368004648) (lf 7822284280641524072506) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 25840603750407) (lf 3424585) (lf 7231925392399170682888) (lf 25840603750407)) (node (lf 12416606357) (lf 1008916280780783688) (lf 12416606357) (lf 12416606357)) (node (lf 14027432137) (lf 918839882200645662) (lf 14027432137) (lf 14027432137)) (node (lf 7449960527) (lf 9150593980134220103758) (lf 7449960527) (lf 7449960527))) (node (node (lf 10330573011789929414664) (lf 3506553) (lf 7674593210272011567118) (lf 10330573011789929414664)) (node (lf 16711688377) (lf 102266125287482) (lf 16711688377) (lf 16711688377)) (node (lf 14564368585) (lf 7600959370658021179432) (lf 14564368585) (lf 14564368585)) (node (lf 16980582645) (lf 950357387439915022) (lf 16980582645) (lf 16980582645))) (node (node (lf 56628540203047) (lf 107212584632344) (lf 8560081975002093977638) (lf 56628540203047)) (node (lf 1613893) (lf 756688302966554648) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 1135023665873649748) (lf 843877) (lf 843877)) (node (lf 14020088513050675347516) (lf 1004400585250062384) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 40133852209159) (lf 3309863) (lf 1099008065611399276) (lf 40133852209159)) (node (lf 1062946280693907620) (lf 113262784528430) (lf 1153051259327840312) (lf 1062946280693907620)) (node (lf 100344237589254090412032012) (lf 9298167903037351002136) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16712016041) (lf 9298113878533520130106) (lf 16712016041) (lf 16712016041))) (node (node (lf 114910844559503) (lf 3359063) (lf 1062924286098374664) (lf 114910844559503)) (node (lf 11437233557518980268054) (lf 1117009268907638868) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 64327672045637) (lf 1117005965339246622) (lf 64327672045637) (lf 64327672045637)) (node (lf 17248936145) (lf 950360685572194312) (lf 17248936145) (lf 17248936145))) (node (node (lf 1269787) (lf 10939924547) (lf 1044939576684904462) (lf 1269787)) (node (lf 138001528610995) (lf 123154966773806) (lf 138001528610995) (lf 138001528610995)) (node (lf 1007691) (lf 100067101294638) (lf 1007691) (lf 1007691)) (node (lf 974903) (lf 1004393987374891044) (lf 974903) (lf 974903))) (node (node (lf 26940786663461) (lf 1134990677302861848) (lf 1153029267886997542) (lf 26940786663461)) (node (lf 8412634141899923931268) (lf 7379454317788934766616) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 1008911876090232878) (lf 1892547) (lf 1892547)) (node (lf 210014909153390) (lf 1099000916437008432) (lf 210014909153390) (lf 210014909153390))))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1004417078461595704) (lf 1335431)) (node (lf 97318121824421) (lf 136352529055774) (lf 1153019372953288752) (lf 97318121824421)) (node (lf 57729796874311) (lf 954846689523777560) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241445) (lf 7822257256844736544822) (lf 15638241445) (lf 15638241445))) (node (node (lf 110512261177481) (lf 3359031) (lf 7674512142180183867400) (lf 110512261177481)) (node (lf 167129056133160) (lf 1008913531397734458) (lf 140753863868476) (lf 167129056133160)) (node (lf 114912858300559) (lf 113261241024542) (lf 114912858300559) (lf 114912858300559)) (node (lf 9224444023324234301610) (lf 9150539929242110165056) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10268876947) (lf 3309923) (lf 1153055654153191432) (lf 10268876947)) (node (lf 9076653869361651925142) (lf 1134990678645768216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104419557378146326) (lf 864783491727212584) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 7852679219) (lf 116009885581324) (lf 7852679219) (lf 7852679219))) (node (node (lf 1581201) (lf 107214867136570) (lf 6789149506826970382372) (lf 1581201)) (node (lf 12886466746) (lf 900825488254632000) (lf 12886466746) (lf 12886466746)) (node (lf 6510321749) (lf 918836590108311610) (lf 6510321749) (lf 6510321749)) (node (lf 141303956283609) (lf 116009617293350) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 4630683653) (lf 3326223) (lf 127558314950716) (lf 4630683653)) (node (lf 128105521225897) (lf 11543273518) (lf 1153029268558086192) (lf 128105521225897)) (node (lf 114912455598217) (lf 7822257240352062128152) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 7822338321638029361206) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476885643) (lf 3408193) (lf 8781397851398063046664) (lf 11476885643)) (node (lf 11289920815357025861650) (lf 1116998268757737507) (lf 1153052362060709992) (lf 11289920815357025861650)) (node (lf 1513254010252525640) (lf 900819985864507422) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16980484325) (lf 9150593976835685220424) (lf 16980484325) (lf 16980484325))) (node (node (lf 2080563207) (lf 3482023) (lf 127556100358156) (lf 2080563207)) (node (lf 11511308769138242404392) (lf 819747500822282280) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1777753) (lf 7822257249148155150376) (lf 1777753) (lf 1777753)) (node (lf 68727329300565) (lf 127557509644300) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10773348921001831055364) (lf 123154966773795) (lf 1062939679261163556) (lf 10773348921001831055364)) (node (lf 12953526449) (lf 1117004867438575692) (lf 12953526449) (lf 12953526449)) (node (lf 1843423) (lf 1135017068803883080) (lf 1843423) (lf 1843423)) (node (lf 1007675) (lf 950360687853895722) (lf 1007675) (lf 1007675)))) (node (node (node (lf 9597689991) (lf 3473695) (lf 950373883738456132) (lf 9597689991)) (node (lf 129204227498123) (lf 123156845821987) (lf 1071961177267748920) (lf 129204227498123)) (node (lf 15772262603) (lf 9298059816646293913624) (lf 15772262603) (lf 15772262603)) (node (lf 13282196222757233557544) (lf 7527172404258653405242) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 113809185431691) (lf 3457357) (lf 855785093397413896) (lf 113809185431691)) (node (lf 16443138197) (lf 927853686511222860) (lf 16443138197) (lf 16443138197)) (node (lf 15101206729) (lf 1116998268757737502) (lf 15101206729) (lf 15101206729)) (node (lf 7449731119) (lf 9298276022413756923988) (lf 7449731119) (lf 7449731119))) (node (node (lf 10330573028832560971784) (lf 3375485) (lf 8781415869095107444750) (lf 10330573028832560971784)) (node (lf 136901614182553) (lf 113261241565262) (lf 136901614182553) (lf 136901614182553)) (node (lf 16711950553) (lf 9298059825442386935848) (lf 16711950553) (lf 16711950553)) (node (lf 139104664461525) (lf 122605076447246) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88859811120682653817520134) (lf 878307490654584856) (lf 8560118003799113007142) (lf 88859811120682653817520134)) (node (lf 46734412128261) (lf 837753097467183128) (lf 46734412128261) (lf 46734412128261)) (node (lf 876647) (lf 864791188308672558) (lf 876647) (lf 876647)) (node (lf 141304224768237) (lf 122607358148656) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 9740061028098481635332) (lf 3244331) (lf 747672307484426248) (lf 9740061028098481635332)) (node (lf 129754184655012) (lf 138549404860462) (lf 127556100358204) (lf 129754184655012)) (node (lf 130306155323589) (lf 819747494782369822) (lf 130306155323589) (lf 130306155323589)) (node (lf 1925227) (lf 7527172407557188288576) (lf 1925227) (lf 1925227))) (node (node (lf 14027202705) (lf 3391835) (lf 1044939576282251272) (lf 14027202705)) (node (lf 11437512781245968597014) (lf 1135030259721961539) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 102762974726248130400632852) (lf 1117015860944044062) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 15906709713) (lf 122608298295304) (lf 15906709713) (lf 15906709713))) (node (node (lf 3959644179) (lf 83572547936280) (lf 1153029266276384782) (lf 3959644179)) (node (lf 138001260109995) (lf 864791193677463606) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827037) (lf 112161729380398) (lf 1827037) (lf 1827037)) (node (lf 16712130743) (lf 1004403882979688484) (lf 16712130743) (lf 16712130743))) (node (node (lf 31339370061863) (lf 92363473354782) (lf 8781695105466144456742) (lf 31339370061863)) (node (lf 5302198343) (lf 9150341748868272947224) (lf 5302198343) (lf 5302198343)) (node (lf 1990851) (lf 954873077803057198) (lf 1990851) (lf 1990851)) (node (lf 17249050849) (lf 1004403883919212594) (lf 17249050849) (lf 17249050849)))))))
set_option maxRecDepth 524288 in
private def p40533 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1440349097016a43f418890d9020e1c7c007874326a6202299cc21f03624d540e885eb0bda4ce29abc21f265e06c40d681af218e43649aa81d10bd617b40f682c304c94d56008801303de17cc133535392b6250a9a8c89310164d3e458838ea69b1a4c1335341820e0ae2229c45321f94c7e40b8898a63306141c2484381660e3c12985e7a68a22c2229c84322264d04879910f08a6431c34390b903564cc484f932f2646438c16e90d9020e0bd41b282b9112e204c43f931f04b1114e4219113268218a485c81ab2662427c997932321c606c498c81d103ea08d416e910d21b2041c17a934d015e02ec84b908b00b200dc2298873101e203444a800f0bce0af29a6d09f21b2041c31b81ab1e0a3c1c13382630bf61a7434c836306f2444415c8895101e21cc0ed84530526014484b802b022214e425580eaa633443c0d88013009a099c8459107090e1a6423993192221212616e90d8908742e4998909f265e1cc44248843221a08d4990910709f21c049a34843a1e6210c9a1c7d12685210e997932321c61e3430382070c6e210c32b534b87a2013431583f6a69313d427c910712530f44026862b07f1210e997932321c61e343039331213e2494407882f108622cc4a2874709ea13e488383d1009a18ac49483fa9b930dd496a4929a1e611a48458395006e438c19581190016031a424d0b92662427c997932321c621240fa8235221a181c3c68637125213d427c910707a2013431583fb07f211a420c865b21e624944078931222a1c1437c910f22221f4434086a6925342e44248235221a18dc997932321c61e3430381f52662427c32b81ab12462494405880f10e2210c2298001000e046a285c5590a152126997932321c64c8488386131b9244343c68637040e2124438880b1246195a424d0e3040e18dc0d5845300b2425c32b8929102e22a419f83a501e60ad240dc81b10913726998909f265e4c8488384f91b914d1e84591071e0a443c24384731b8616dc286534592b621ea6e4d0f32116441c39887010e16443c24387d108e637246e185b70fd94cc69989343a21e4d063829114a67f21cc4ae8894a663422c99890c700924cbc99190e305b60b9c87990d922261f440d7871f0c1a4cfc99081f5043e08d485c910d05ea1e343a08943101621c44498453000e0af299fd11321b21a84997932321c606c4883848708e64cfc0e8821f046a42e488682f50f1a36446e3877f064214a43d7533fa65e4c8c87181b10bd617b430f81cb221a343c10390b9267307bc00d8266a66302cc99890f2891b14a41914487891a160c2435333a5ce063a997d32f220e18ac139910f21e6422c13690c7039a02cc3439331213e4ccc86c82dd2226183488987d1213e00dc05986871e0a4ce4357933d819a4cee49b8835920e20d299cc3d108d20fdc1fd93378aae4cd62db8508a66700dc1e880b3035a0d94083825910f6202c4168841019a046c23484f507f54cc634381ad05c20b6c17390e321b2444c1b2860d0fa21c7c12c887b10fe202c40988b11286225c1c88741065a0aea997d08b04da431c0598273221e1a1c0d690f30c1e11cc01d932f21b20d9412c931ba63621ea997c03b07960b6c16e909f222613e406683e5265b20c4995c94d11994c6e405931aa64708c40d89321220e4c8c009802d0092427c16a82e321b2444c87981af020e1c7c27c811b1082202c44982bf06c60d9413190c6a65302cc066532384624c8488381b103a20b8416a82e30bda180c312909f21b2444c879910f020e13e40d7871f0fa21d144a1880b11260afc1b1836504ca431a990c1b1009a18ac0e8531f8166422a98ccd7f14a20a3c14990c7212e4c6405d8262a6331a64888869d1e0e09846bf931f26424c64868932300d61b7c2558dc0a64f24cc992c94d10d14c8e07980e2a6431a6434e8d7f263e09842f98a5100d207cc87e8069060e0e5c87990e31b56038c1d380f321a14c7e7839097095e370406d8c9ca63b184401e81c0a63720b4066491b9026246c2f45319a172294414b8d7f25ee0a1c1449097222202ec98bc69904cd4c56355887b12b624ba989c1ad00b20a340ee40e992d62162073c0e7003603a2988c337065a0ce45f8530f86620cec614530d80aa18dc0ee530b839a04b417853098182166a983c7270c361d9a982c5230a4202e405e859aa60702ec349826aa603191c34786e6a5ff1db43ca92fd87624bee4a9895511814be61b28d7891b324fc46c52f7a172434414090c6a5eb080c0fb90aaa5bb16fc263845d095911062e092dc886f110421b853c9e673ccc79a853ca5e70dd416985f904d54bc62fc8264a5df0e847c152ed87124bae3e487c70c01114e31b81de889b114c292844c8d2f0f44281862707f51a5634b86950b354ba62b28174a5cf06040c1802aa5cb242c32fc96311d9197632f85d70cb94b8e4b1890aa5c31194259424b836206cc12552df8a3a1fc296ec40b09614b6e3e287eaa5b3117424152d7a16a432c10390d2a5ab1a6413552d390b225ac42652d182fa1efc0ca92cf8fe24b36430891312e54b2e1318267030a1a6c34e859a91cf109c1f084c30707232c4ae88e687030e0c2cc8380a59318c434486e08d9b1ae436586008d771aec3668600a58f154c1998792a58b15042cf85c8a58705040c945c58a9a1712960c1a9037d) (ReplayFast.packedGroup 6 0x9941cb81f2a5e335dc85c8369044a4dc422981b104ce1a4c34c87149aef43f49b8800921c606c46bb82f521b20dd413190fd0012438c6bb82f521b20dd417993710362008c97882d29aef4dc422990d11aee02ec0809097050e2d4a6bbd0fd26e2114c86881b104c6099c34c9111051235ec1cb8d76a6e3070c1b45369877a1c6a9b3c1870709252e3789114923b06ac17a82ba913321c4419c95b11120a6a004c8330d320022419c3690472114c00486930e290026004836903860d8c0d88264901b203400740099066002440b4893929a22d240bc369044242e40d582e305c2444c84f871f020e0afa004c369044242e422990d1036200241438289212e444405d86990386099a004c00905c6444a004c369044242e444a880f10e606ac0fa8239221a18dc0ee8059212e02ec0048899102e2474449880b116206c4303871f0bd219fc133827121e6443c4a2c7d107251f9634d859a8bb725144ae892487cb0f2c30984f907c90da62ed911306d2438c4a587e50092427c2ed9113009a441c27c90f3005a004c1b490e3039a0b5486c81af020e046c420880b11260afc1b29369218d3c0e4ad889290af0574410c82110ad1f963f2911492971c7c419c2d521b11f963f2883292730edc1cd48cd8b2a1222424c7450236206c4a547e58fca427c1b490e321e6176c88981b10c4a074413882d5218e4d9c86c81ad06ca1c7c08382bf26a6210e44b894d10fd207e234881e90671f94887909f06d2438c16a90d921fa0da487183b710660d8c1cf4833820e176c889871f035e43cc3e882bf1126202c45883928fcb0da417090e28bcf1f942c287ec86d3176c88988cd06d2181c9b8450b806e03121b4c8cd0bb6444c22990d11e0a44541b4804d0092441c84f84f90a161bf4886450b8092013410c878d039a142a1b4d0f3222a233422990d1074e212413890c726ce06b41b482db21b20d949a9887b101622244194369a11623344248271218e02cc0d6936721e6114c86883a7213e00dc42183690bce095c43d880b127120ce37e829d0432443240fc4f509f21d1e1fd91068bcf43cc2ed91130bce1f4c3e78f030d121a342be88ff103e25b43f945e7919a1894845845321a243cc1d385db2226179c3a3884904e20b6c8639367213e06b40598037072a22c445a88b71016204c40b887b128e20cc12b80cd0bca11a43a284f509f2441c9bbc3d107f51d1e466845321a243cc1d385db222601340249107213e13e41ca88b51026251c3a3878d26e3443437e91148bcf0c9c2ed90d90bce212402482ec8bcf06bc466845321a243cc1d38271218e4d9c2f3534780de14f2466c8cd009a0f4422990d121e60e9c2ed9113221e1f449a381cf0c1a4ddc23483fb269613d42ab937b05b6436438f93710e894dee7829334a6ef114c86890f3074e176c889910f0fa218341ca9377116d24d649a8817116e0e52466d0f30bb6444c88787d10c1a422c8838473119a4dde40b89350d61233688383cb211600ec88784730bb6444c306845321a243cc1d387d1268e073c9bb909f05b6436438f88cd07c2106424389490e821e1c3c690fd221a445433e83bd0c8635240ff90b8919b176c88990f3221e1f4430688cd102624cc358537788e600ec1e587d10c1a13e41ca83e5265622d29a3c5db22264c8442491070092427c27c93468bcf0d949a985e707214dc64a38813116a0e529b0d3731261212622990d121e60e9c2ed91130362074430f8625221a443c10c87d11a163464400871a8a17344c2858d168bb743cc84585db1092114c86882e705c60b7484f90e321b200dc1d381af020e0e3c45888b3116a202c40788131126222c4229341053a0cbc08c484986c6176c229884921a206c49bb80bb25aa09ac88885f326f242e40d5863905c60b7487190d9074e07fc9b89360a6f301a40f75377a116114c868909701620b9c171909f21c600dc1d380c505424dd6417937392ba222a2edc84908a643440d885db06c64dd485c937303de006c03492d5212e0a2c888537588a643440d88289050e444484b80bb25a94dce22990d1036217cc323826b222202ec1459096a6e30bcc17a90b926df07ac0f6801b0be609aa2edd08b08a643440d882e705c60b7484f90e321b200dc1d381af020e0e3c45888b3116a202c4078813112624944229341057e046417982f50bb6178419783332172195c9b6c1ed26d7190c886536983620d8c1314849a6ce431c0d6845321a243cc424935310f60b8c40590e311620e9c1c74849a18e0d944245367a18e114c86892f705064d9c0349096a6cf431c22990d103624bdc14281ef0c8e444249cc82d0189207640e8938a6c34d8414e536592b621c298ac0b308e64c5412c53638dd644529b0c88d03b621d64098874924317a440e8920a6bf4bdc9aec31121f94d6e438895b11114d66300802b03d21804015878302960c8a9abc889053d4d4e84593318166094a997c8732647257443e4453a65e06c4229821f2672431c87e932303a200440f5831121b24cc49a4c36521e54cc699784532672431c10f90fd03624c8c0e8801103de191c888868903d60c4486c908b01660bcc9ab9331213e4d0444b881310fe0962991d331213e18a4889932f08a6087c990861f089a4d2499190e3221a1e3430185eb2672431c9ab9107007e0f2c0d881ed03de)) (q (ReplayFast.packedGroup 6 0xe40e0886b12762524434894d106206dc2f785f90bfe1c74393826b2226004c05787d10e8a207c0664313a116002485481a904de443c3088039001a0704434894d106206dc7828f072716004c01380af04be0334178846908e6441c31383fb07ee18042808783081a14f418990fca717422c00490a9035209bc887861100720704432895b10e221a44a68831036e4b5488890fd05e600248548039001a438c0d48311217207e431c81df271300140625363801242a40d4826f221e1844845803921e60704434894d12660b7c889936322294d0e0db831105a64bcc2fa801b03e5251605d8266927316f43f3400d801242a49a18939221e002485482d922261854006836303520704434894d116a25148794939927206dc00490a903520b5c16c909f222600f430a81c110d22534418908b27164e22468c90711a14e2e05780b3218e09bc9a65389801242a401c80c4a6db4d944325343807a0b5c84f491d83520702357c1fd217100369a18009215206a416c91130c2a0b5c84f803d038221a44a6893321e624e4845800d123a42e435781fd26d94e1631f8600923b06dc18282d3003a07aa357c2d7213e43cc9a18009215206a416c91130c2a00f40e08869129a20c4499886512b621c449c86af123a4e1431b936da6da44329c2c1b7001242a40d4826b004602ec169909705e601640ef491da116431c05980c48d5f422c16b909f21e64d0c00490a903520b648898615007a0704435893b108e21a44a68831126621944ad88710d5e11a406285fb0bda0024854803d036e06a4002800b0166046c86384f509f21a64883911107f618e400a81df05e60b4a357c67f001242a430a80cd0166431c34986ae801b0b5c84f9343001242a40d482d92226185401e81c110d624ec4238869129a20c4433895d124a21944ad8917127206dc0fa823f044e0d0c88690b905a618dc00a80290206046c27a84f9220e24742f6867f07f60fe42348419019a196c00687350bd1247627c910709ea18dc00490a90352185401e81c110d22534418886712ba249448e80cd08d20fd49a4c4190cb14d0e9a18353058e4d2248ec0af016624729b1c0092152185437c870526c54d0e49c82d7213e43cc16c911326861e1c1638009215206a430a803d038221a44a6886b127644541e08361029e211c418938521154e1e207802aa70b04649b8c00b01894d0e38e8009215206a430a803d038221ac49d894926861d029b6c0092152185437a870126c7444488787d127014bc61e584f907c524e68688009215224e40fb90b903ea0c140db820f26d924e68688939270a0d8c18281b7001242a497881eb03e608b4323910d2222182c9b88009215206a4142868904aa21fc4a6886903794bc61b18009215201a484b936310ca256c43d9353218e0a0c05a92f0a70b24e418281b7270e17d49c281eca70f06dc18282d3003a07ac9c2c35326914e0e0db85f30bf207cc00e82d2853b219c9b9829c9b9306dc00d802303e617d41694939a1a206dc85c8939050e4bdc1449097222243f405d8dc8927324e44ad886526c70024854936305b2444a9b4c009215200e48455363835218540de4939a6d24d8c87e893922294e0634086a8a6fb02c40625363801242a40d490b906c64d8c9b8d353218d4da618190fca6c721ec438825504a6177c00281dca6a70dd487e5349873643f297cc869129a22d41c752f18352094a48ec26b218d22562ab853c9067190c0d98009215206a40e086030c22185430b910f2226441c39383d1102f1adc300480b80721a5e0d4860b0381114e03781f086d3012c34b400986d2070c00490c708a61a2488887b38d0e4d8c887445386d2202c112910d0442438c22990d125e218c488890f3074e225416e90fd123a0c441b1881710651eae3d585270f654bc6879836910160894886822121c607d422990d1074e225416e91130c0e1e3487e8311102e0a7432b888d124f2534493491d90160c4440b83690442438c112910d22261e340d886471af6361c0f9801d05a61cac40287aa902f202c00490c708a643440d88816912b114c86883691016088487183a70012431c86c83651066225487e483386d2114c868880b0442438c1d38009218e06b40fa8255106621ea44ac3690396072440582250012431c22990d103620a141419111212e191c03481f3112a366c9b19368912b0e5c52692ed031306240c3802a902f0a1414191111027425c323880f80d207ca405c80b05aa43649b8880f10fe204c44b880b0012114c97b92f906c6205a407c00908a64bdc9a4480b8012114c97b90b9218e06b41b481f521c64d4c40590d905ea076c439880f10fa22548798365123a179412a480b88a6438c86892f126a6002422992f72172431c1b481f521e60b74889937d221e1a1c3e8880b26fd4df61b48453049a1ba49a9836908a6438c00492f72172431c0fa90d122221a249be883326ff06b4438887b03ba001412b537d88a64bc4868482f92ba20ba405c80b11620e529a9c45306d2093485c863912964442357d10f0fa21aba9a4c009218e06b49a49352a6f721fc43a93129013202400752f98012431c16a90f325f243626bbc3a5073d002622990d10012438c6bb92f1874e43ca6bbd37108a643440d890fd1aee42e4978801b0176040484b8b5316b20a2c88886990c8e) (q (ReplayFast.packedGroup 6 0x16bc9f6c7c50fcd4fae45e88c312d6244c42c891103264fa62b885c8a7cf4d8c2bd856f25864ec49e6538fa71e4e5a4a5c94b12d1251e4a68946a7cb0d1c68353e182764f829f1c17d0b8e4ee69dc8908a7634ec442c53e18a9a05f49efd3c703254f76148922ca7b713b42d98508a7b306149ebc5bb031d4f562768508a79b4b142e48d130a7e153427685b727994f4e2dd84cb08ba12129e8c14126d114162768504a79f244c48853cd97de4f2e0938508a7930d1c3d653c7a5a605629e2c13726d102b6207853c815702ac00880aca7870cac1d653c18a2617229dfc74d0eb6180259dc19f16754ef61618380a7771ee41c687d8a74f0b0c1c25363a74e4d8a9d8c96b12114e9e9d38d090e621d7468985a72762342c0d18d150a82066c2e48c7b17de24240be93b9826e25ac42c8192a76f172448493b592d64ece42c896922214ec62d3838d11264d4c4b0851d12c6216c9b48c7aa74f1d7468993b1274e2fbc2b387570eb634645128125033a34549d18d07028e0b0c0ba82e9008a07429d3d363274e342c63d875d1a264ec439885a727660cac683877f0eb64ed49af93aea76b0b0c09b8a2502260ba40e881850026063c2bf85830b0a16c41c48d15258a3414133935512121a64190896b0a7221640cb80d101b612cc68853b38eba344c2d393a71a1631ec09b873125c6044c3db8137030a063c2d88d15258a3414484891112d6244c42c89691186065c3f9828b07614b8e2a384e725c54ec63ae8d130eae0d1c68c8d0727464ebe68a93ad83422cea452c8c711494eae48893a99226230a9d3c3570eba344c0d18d150b3e15042738731144a1d5c3ad8d1927464b14683890b072e1dfc161896307020c74476935509fe074408982e8a74b158c33a87b0a5ef4bdc47653a38f6e4b149cb93a192124e7e4b58968a73b16e436287e8a7370b0c1a3831ea733242496253978eee1fc29cac6df1a094e4e2a685c8a7231fc49c7c969271b25ac45e83aca717168c449935312c214444b1937f921617229b9c40b08a14dae4b18960a6d305f40c953638eae3462477c95511dd4d7e273854109fe4d7697292c4a6a71edc44987f112c24bde4b1896ca5c713fc0ac911391da258c4275111a5be064a887c7d90b92441e9718960a1730b0c18f475989da1d6434a86008ea7066459d47498e921d4c300509f9226218284bc9111226255a783c3ad1aef21644a5c96b1179224e3db87d8837f01040df487b8aae16dc28348718b660f9c28348558672154c0ae48238102204e438895b104517f632586490a79114e0d9864b08a517be2fe85f300c607ba280c957086f244c42a41db9e0621920e0c61d086e19f2006d0fd001a438c00490a903824344105887b03b64bdc28085ef1aee0a720edc893212e21ec85c85010bde21944ad8871001a438c00490a90382434410581b7035202ec87e92d522220a2431c881303b60e94179839a912721ec85c85ef10ca256c438800d21c6002485481c121a2082c0d4828700b2077431c86372222252c886487b8a0217bc432895b10f6070400681b7001242a40d490fd06224e0c6e4889304d6425c86383132222191c0f6894b049d224e03487b3049e07aa409c00d21c6002485481c121a2082c14e85ee901f4dcc43345018a0243f23d9c643101d17be00690e3001242a40e090d1041621f2280c363001a438c00490a90382434410581a906ea431c43e886512b621ec2809111050a1a2412a4501801a438c00490a903824344863820b10fa21944ad887b0f66070400490a9218e06dc0d4825904aa02d497b935f1025070600490a9211600e428090fd035207041b18375218e06ec059886512b621ec12c86870d12443c37791108383140443e886512b621c40e090c70bde44520e0c50121fa07040db8009215206a41318265004602ec2fc869905a64d0c84b911105e642e4149805903b117be87e83bb0a0221f4432895b0df2444434485ef21720c441cc40bf817e166a280d0fd001a438c00490a903f2084c85c8501221921a64498868929314ec0ba4501836e0c44321822b03d90c4e3448291016a095a0e0c1b7038242e428080690626431c78382a712924d740f9494980d23c1c4a4887d10ca256c43d85f503ca191c8888689213e008c071509f836e002485481a905a60d8c12c80af01c53c1e0db935d03d53c16321822b26f1252600690e3036e002485481f504264dac0f74501838242e418990c7212e252414890fd2222191c154850092930c4c86380b5038242e400490a90352252487e831110fa21944ad887b04ae094c34483632222191c28082a5073121f600490a9035221f24a4c00d21c6002485481c1217207d4109910d0c86140487e41c1838243f243ed369037507064a48313218e070488886f92229070600690e3001242a40fc81a90d120a3c31c85ef03b6256c439886512ba21f412b8003038125261dc88b785e60e82419c0e3103f019c29e4747927622da33fc0b5051a095a2f7c28f0c724dfa280c1b7062207b20e0c00d21c6002485481a9038206ec30581f9221a20cc85c43fb8ac619ec3d74313836e002485481a904de43cc887908b0c2200e40e0886910d6253449d8933108e4d4c9b1909f07f60c4c1698023002a00a4081826b023617b433f84f50d5611a4239874687f7002485481a90c22) (ReplayFast.packedGroup 6 0x1f9c3f69474922336c460387531b6652046da85a312225212a48d4290f25520e39d8daf09da5242488d4930b460cec2a68a49149a1724a418911121a36bc489895509da16dc098895710a2141ca4887970f260fbc327851d02ba01cc5ac84e108a2103c99954938aae520c6d754819b66301c3a99493290236a2a49cdb1292a36cc6039441292552566d894951b65524e6d792c5121225aca4954818eda5204a4bc137193152562ab8daf258a24244b58c0729271db464c81372895520e27385a30a9a4b144858911121a258c489895511da255c4289482a92316dc39881310a11520e19d873b09f61e4c3cb83d70a3a193c0ae807329061132512cd9b144a3262a20c5b709da04c4a2047ed8d7e1d843f6548f8b82102c29e548d915a216aa45c07307ae112a21dc43b0a7935ee6898d7aa91304ec6c6548787b236aa479c8f312cd50462df9410a90b36a4a2ed39312222434489895512ae2144a2e548389c22d62a2ec553067601f4329945c86630cc43b787929a1704dc68554818aa60cec03e865302ba14043ca547f826e064aa3ec4bb28b551ee3ab87aca8f3252c1d85477917a0ebaa3ac7c30f821802a39c5990fd5235e4aa88d6a8e34ffc0aa546b8d7e51aaa37c55102b9508e2d79422a8db01f45ad545da8ba0572a35c6b30c0150f63df943ca8d31e544a7896992d625a43f84897929a225a9e4c77f0eae4f22a33c7bf272d4ede9db94658a26144496754638efe0d443d854618a961efc9db545f8ede1e5296bc55b25ad13f627384fca71b4e344a9545d8a3a1e52a2dc3ff08654eb62ac93aca8b306c4175545787b210baa0bc2eb282e0bb268bc76d066e04dc2a98d172895515645082fe9033003c4838818a5af1d8c96b5317836a4c5aa29c6190c01514609b8158a89f1bf43f5544d89ce044c27f544781b635ea479c91311e542fe88c90af03fa42fa470c96b11c14d363e287570fcd057e0da934c82ab057c2898154a8471ffc9e653ad89da4eb2438c4ed10e15026294853b0f594fce2dc87e38d8a1f8a9f2c77d0cc21ea29e5c29907614eb63aa9408a5af13b42da93ca9aef475c10e92d69a331fe49ce4d1792d622f44a7884d07621e5410d815c9a2b23141d84d1383aa0bfa688c4cf0881221e49f88869a1f04ec17e820902b9343636285b90fd5342e3dc89618eda4b3a18ec31d12c1342609b83ad1aee4da259dc553288d1d4e9d687528127024c3c9475396761d4a099c13327e5218622e859a8ea7218468b8d150a961db43a98d090f7e1fc45f789691a3225ac48492c50b9a172468984b50b3a168427681310ec6142468785571a1a12ec688845d0d8a1222683c7c5274d31ee27685b727c91d4e68a88611a2e152c3b68bef0ea634625f7c5a30f6e341a3a9cc7b10c2345c3b68d0b0a961f142de875317de0ce409b944b12d6253c48494230f25512e42c8969032651262bd87f0a88f05642808792863b258c4a8431b863614ec18e52cfa59e064a512c7bf144951162c285870709510e273873b09fd51063b18508a87f0e341d6543d8eda4e42a1dc1931aee0ec2a1cc4a301cd50de4a583aea86b0b0c1a282eca80f1efca0340938cbe2542043c093010e00aaa19c76d26a550c62a5910f8b46443a99bc4ed266d22b64b188aca85f139c1ec84faa85b25ac44f542b92a21e4aa14d39f129d23de4b588f70a3d231e46393d0a84f0adc17d542592d621644b49419a8324b0aa11c5c90e6216843f586c51a1d50869d583b0a83f253c4a9896b12aa2164486941da7d24b0a99ac4ed266950662bd9396a7e313b49f2c1270ab614229c6c95527194f362df84df0aba17529c6c90d0b91231e42c838d2719231646388c4a75324441c693a8a76725c4472c93f11c94ebe2dd86c5272b137424453638ec616d43f34d078fe234169d085c890c34ebc9f8880510c128960be93b290c3170c43085230a4a159c2ac8bef1a264b14484896b10b225a4a0c8d190f6e4e52430c8611a0e1dfc2e193f127ca4d8c3d78c7b0ea62fbc0d3854d026e506468c87b70b46198437893cd276e24240be896b1a1221644b481970fe6341451286df0b823442512c0d10efe4f945128d050dbe3444a0d8539082607bc1618320a8331fe49f8540d89e2166a430c86118f54fc659d93f0a7f31984a0687c10fcd4fc69f2936327e234542af87ad0efe341c9fc8c7aa7e34d8c9f285c3283234249f68d190f6e4fc42d18d07279a1dfc48487ad12d6148c292856710b225a45f7939598f6069c09b87f3032e034436a941b272a3442a0dc4d5096150669f293630f7e31ec430817d1a0e4ecc3bf896b0f5a24242ac92c51a25505e09681d0a82b1dfc3d654138f6e4e5aa08c5ad09b61752a06c66b281a1802a07c51b02ad503635987c30fc5502e3db93f5a7ea4b0aa04c5b50a114f0645e88c312d6244c42c89112782064aa03c909122225ac48988ab12d2230c1b887f3050a0eba9dcd3b92725501648a819310c7231c431540385f622864aa88a0a80305649ffc90d27fb255442853e78efa1dec30053e598f64f949d78861a6c64f9c9cb896912e625ac489890910c24f342b892c2a7f716c49ea53f9a6c64fdc68493ed1a324fc49d753f78f7e4f449fad2cd272d4fce091802aa7db16f49f653f1a6c61edc2d1939727424f32783cf0703254ea69d483aca7df)))) (q (q (ReplayFast.packedGroup 6 0x4f8e60384031b66154c0d08db11b5e167c2e3890d27fa241448480e909ce21f464c813710a20c9c0ac83431b1a1dbc47b805727c6108c3ca53e3980e21440fa8a4b148e20340bd92c2a7030b0c18d514390a2301c193834f2911425602583f6a1130f9c2e2c67b0899100e42881f5180e292c52381a1193236c409b854d228603d407d80ff0a1236bc9c0859f0b8a242448680e911c2235c9fe8157022a045c8408dab27c613846d483d9211242542018430a103292c523846909b2132c6d48dad07fe527c06c80db01aa20244168889018e0a6c8405381980e15344288a4b148e36bc2cf85c51216197c26e8dab27c613846d4807700f60f6427e8151022a0d6c8b59381225d4f8e428835b22fa093c33d93318c3a0fca8bec1cb03924dda8a1d3310a1221f660381a11b62153464c813710a2292c5238daf0b3e1714a4d890d064e235c9fe81570226045408b887d1b5600340768095013e0fd46d483d90862450c8be840388064e069be80b1102220c2006c00d00120ba243ec1f51492293423485bb10fa422e0448095266521f643e908b26df21b49afc835019d4cc60d08db11932142499853438efe1eba9a0c3ff26854cc6603854d10a236bc2cf85c51212242c07488e10cbe4cc46d493411b560f6427e84fb02260544398835b24c64d569a582f0a683301c9988da900f601dc09b8469268213f41eb841d27a636b49a1d447293d4d06603813710a2292c5238151022a0d6c89880cf106220440bd80b103214cc60398c07026e21440fa8a4b148e10642b1867b1af611442268dad07fa0f5ca4f84fd01aa0364406c031022a02044068824a63b102c2245315865e5272987c6d509614c3602180470a0d4bd6032853ca5e716ac2ea52cb829200aa687c32f1a1d1d663a587589a27183c98a48e78796239a42cc7f910b1342e0da92ca92d705f4685496382fa51824aec7771a25256e2a693e292ab167c9af4953836e4bca4a6c5c1283506fe30b81be92830dd49a1493f836a4dba49ec605270119fe0d5867e92770cdc987493184024bd2496c1af2681247e104930c923306b49984917836a4d52489c1a9263907660d581d8858306bc16042bd835e0af215dc1af05750afe0d782be857306bc15c41dd835607720f0c1ab03c1095e0d6825684a706b41294259835a096212ac1ad04a90f861e583e087c70f2c1f141bd835206f227fc4e709fd13ee27384fa837706a40dd48fb922623ea40ac913102920464a68810908b25344224827929a209a47fc95d11fd20364ae880c9197257446548b392ba22ca433c95d10cd241e4ae893091bf24fc46f472192aa1c8228fc9550a3d24164aa895291ab258c46a48dd92c6237247cc96b11f122ae4b588aa917722ec49e4903917624b2469c8bb11a523a648388e8907b241c41e4829920e20a2454c93b1151211e49d88468bd3256c2f4440992b61022404c95b101120e64ad88388e43250439045e9922e17a2480c91f0bd123fe48c85e88afb24142be48fd920215f247dc9030af923e647e857c91ab23fc2be451f91f2147a40ac8fb0a3d102646a8408801f205400748119022003aa31c76d27f31efc0be92cea6f318dc0efc1ab03bd4b1e3b792c6a673159ca31487b89da21ea1f2c03f07c91ece0d987b2862706b41894945836a2512981c1b326f14b860da9302a5ab170497050d9836a4b521f9c3d107e50fe61e883f88e5f13c4397411189e604420e8c1b103a107c60d981f083e706cc0f94263836a098a2eac5bf0ba907be0d981ee83db06cc0f641eb836607aa286c4ed0a19141e276850688cf0f5423343f587a20fd21fbc3d107ed12b62e084ac882f0f4c20b426b836a09aa132c1b504c909a60da826884cf06d413344af8b8212ba255c5c1095512c62e084b08967170425950a9801242a2782c00d21b10b4e0db82d2944b06cc782491184da4ce2428c85103422d62476c0470909227e2b186750f5d214644f8911180e21445ac48598b7a1d5c9fc87aa90a336c45128da928961d4c03e854d0b3e4b14484890b121a25ac4b1895511da2144a4b832f1b1a326442c875300fa04dc0ab8113290e4f146cd5497a92e0572a43c4e7030a0b0c176818f0e6216eca4384faa89736bc284c5590a1128963a98a490ac619d42708a250f6214dc3bf877d08a211246c6808b26420cbc0f891b924ea07f48f24a2589c219d42b187f9294636c42a68db50b461724485896311da24244b585630ea62924273944b065e36343bf87af0e621d6c27f84fb02260f5c226809703a20ba41618a24a897168c64c84e70a9a1724485896311da24244b58563026e512ca428d8d00e61dfc22687af07ae1cc427d5489a9120562338c5bd0ac61d5c3d687ab0fce1df43389474a94736bc284c5b709da04c4284544b8eee512aa50c40d0a7952061ec8430913f36c44889481180e15346da83471b1a04ec193889f0ea5527e0c88579092d35ee20584d108a1227e2d185c9121225ac44f8d7a8a131d74284549d8276526e2a6815d27fe1712a42c54d292a4b123f1d4750fc60fdaa40d4852901526622e8488a90b15646d78c070ea652146d4807d064e15341a38d8d258a04eca4ac8571229524e2b187f90cea1ea2a42c5632903301c3a98327068e51046c68daf258a24244b5889f027635ee3bb8d7a8fdb1fe42de875727ca) (q (ReplayFast.packedGroup 6 0x4942006c00d03322d62a5fc063048d503e04984fea7674ecc3f74435899e36d2219c435086613e4a0754bd8e8e003aa5dc5bd297304c40c754b78a360572a5ac595091552ce0f287830c9952c602380a4a95f017c05254ad92de04ec28f54ab91ca217a056c06701595136398944ca9531b14466939ca94f117c30054a391c24e7ca5154a58f020b1c39754a3892a15dc3f7549d8aaa5102979c55525e5526e300949788c61b8c25554898dc61802483c6810c0a196435589071249521e3db876d0fdd520e1bf859aa8c34e5ca1492c6a8bf010c052544b8af61f52410c82112e9511e2fa8766858b0524162542b81764c5a280cdad0a024b1a428c851272d00360068b58a8371efc34ac76d0fe112a634a84a908cd4b2e199945e9b6b102c2564db38aae51026d8d3e528ea1f9a6d7c461090936b609d833302b936ae3b68bee9b53195c47f89249933011c1fa4c0782964b2a524c6a10e2921464b985c5a13e065a006c1a1001906462af88030ba900360068db1149236ac25e8da9096a214404f8679097236b415985c51b66301c2a6844d07ae35ec2ab8daf232a36d46d585a11932040406885c9026e16f4484890b01d2197c0c884fd26ff05dc9a0c113031d49be9bb86230c4e1faa526c0e912121722524c00d1b6249bc6d484bb1b5a17146d98c07096a11742a68a49149a16ec9e9848907ae1a843628db50b4646542e48daf12160fc49b59341095a1494a4193558f6e1f529a0c0e101be00ac0919332a4df214415985c51b6636c400684b5180e027c33c844d07ae0f9c6d7859f0a9a46546da86c50e2a1b54962890912161db49cf865f0fde13ec2dc87b523371cc43f551958b3e1cec9629143a5ca13ea2e2cdb1001a12d44288677056617146da87f90e361b146d584bd097236a48ca8dac8eb3027c8cd45c59b62168c603854d001a12d442885c51b5a1d6433b91951b5212f46d5845d228601cc07684af0daa1edc2e48909121a4e7c9fe87ef0a3a055a8a1cdb10b4617146d6800d10a219dc8ca8da9097a36ac3ac8c070a9a11744288677232a0acc00684b50b764f4c24486c128960f5c42884f509fa0fe447a804d1042450c127519b8ac619ec6bd47598b82003425a8851149229340898677232a36a425e8dab08ba16ec9e9919b091203b404480950d8212b425792e707f21494208875927b5466e22e88510cee4654159800d096a16ec9e984890d82512c42884f507f207241ad824ea32b027c2b18d7a8b8b301c2a6800d096a214425d84b91b5236ac04f85c521120f5c6d79195233313f48cbc65f26fd4656428809f001a12d433d856308a2103c2e283eb1492293408991938b764cca8c6c5190861462e27e865f1216171a47dc8fb12e546260988766a30f1db4845c7b70fe1420632787ae858b0b140884fe78c4e0fda7b9c45d0955366e2a3873b0b4e13fc971865f0a3a50aa6c6c76f0a8e139c39d85a7258e253c4a888f70cbe107427d4a4ba582203e40782a2948f182c960495b8b8e4b9427f487da6aa14323c4c8191201100e21188f6801b00343c48daf080616dc0988763031e16643f387030fd5100e60384031b66154c64c8137034236c46da85a30b92242447080e9001a138426a8da9268236b240dc80910811e2600680ff01f6301c64c8137034236c42018db30aa621440fa859f0b8e2424485890d01d2238432f93fd0f12055c0898115022e42046d5881b1b62167c6d98db50e7613ec1ec887c8f13301c2018db30aa606846d8859f0b8e242c32f890909ce003464c81370f12054427e84ff0f1623dc20e887d89c236a23c4cc07080636cc2a981a11b62167c2e3890d27fa241464c813702b2044c3c4881b8b7a063c0c2895b1b351e266038db30aa636d439d87398eda1e4a200c73b258d00364288a49149a21f42db8d8d080204c4845800c8803363443e8c07193204dc0d08db1080636cc2a988510f12054419981311fce24242008763100e466a200c1311ee616dc6d981f523324f543c5878d0aae23dc8c9919b1b52015c20087390f9a46341788395044a22d48c3887503bd1ce66d981f51496291c6da87390e660acc37e86f1231246548cb82a30d02248444847899b1a21f46038c99026e06846d884031b66154c42881311fce1e243b1880724e11e2648688d7231616dc27a93d524de14342ab83d71b52206c28c8789085d36366038c99026e06846d884031b66154c193941b02ba36340ac541b980e36cc2a993fd121a17329f1c9090b9946ee3e283849b1b21f408991bb1b520c9c27a8c07193204dc0d08db1080636cc2a98851068636343b7881b1fcf154c2e6481b921224344828795006207d421188f7056613ac7f3811b0546206c44751bb8b6e06846d88c07080636cc2a9855710e24f546d587310b42171c48689052375494622b8494a37721446038343258e363243ecc07193204dc0d08db1080636cc2a9885103ea36bc43e84e70b3e01cc2e389091216243432f890527fa4f8c92884fd09fe05641eb80350e761e2c19988f71b1a0ff402b841d010236a4412844d0896219c45985270a5206ec1ca91bb231a0b6c1128320a4a301cc6d7859f180e154c42881510062494439884fb07ae506c6d484290f2d506e226864f0f2d49460898daf24de1cec27c926324a20bc41ca917d117211a441a80cf2261) (ReplayFast.packedGroup 6 0x581e3239302ac0b00e40dd56038b82580605d95ff80d203aaafec6df20b10be617c90231fb6083c7bf43018282547418055fb8ace1ec217cc2f91fda084c7bd42f9841608647c442f785f2147417b55f9841e085486555f78ac6159c054416382c655ea996c03b07c24cb406355f580664b02af9c06f00d212b2af8c69304de2512af7c6112bd24c9c35555eb8c6257aaaf6c0b32bc957ae30595972bd300e496055e7887e4d2aaf2c689050a0a7c991d32304ad578602c95e0abc70a7c9ba80c8abc318dcaefc287053e57769ad81dc8baf175c2ef86aaabb70204469882aa8f702cc14082568ffb1ff4a3d55d98dbe1fcaaebc5590b6a1d5428255d58dca104425555d3888a187402383f8aba3152425d85c6ab4b1524ad255cf8a921732a51c54907fe12ec36f85cd29462422a02c50f0a3650142e347efab961fbc28885190b8e57364878494ab9725c44b988e5279e125428785c6ab9309fc13246738ce61ebaae3c0470c3a11141fb559b8eda566aae2c1270a0d56deadb91b7234a081485555b7ab6e07e410890baab6f43940fd91dea16b188c31385e6a14742d410782030436428a85ad5b7042a07f485a55b7ab6e4292ae1c1fd037957060cd8962ab7f072c3b082eaab7b05a405151af83fa080c8d755bb86a60a941e3521186ca48424adc54112b554c62a09530ab731a6413255b784124672a65c647299556d62248243089556ce2a585c8893312642b6c56d0b8d56c633c9552ab5f16842e355ad8e36128c38955ab8092013428355a98b6e1412aafc1410ede152caaf95a7aa76172240dc03128fe065c2ba817b02f2014c28f811b079a206aad2c5a30b8d568e423811aab43154c0ac46bb8d761fa2acfc5850b0e0e1aacec7b72b371e4ca1487eeab33119401548718aae21c2348c69108cd565e32c9595920621baa96d52d2585564e20980e1095955fe04f957ea91b52341b751978b3e465aac8c6590102563e414892aab1b12e422b8498ab171b1c3f455898a8a153c62c40938e76024aac3c6a10fb55616039844a8127024c27d53c782824f1c9615583a64a20c2ac0c27525c209faabfc67909c21132abec6c704fd55ee086814caae3152cab853df826e4f7aabcc04b26ed55de2b785c8aaeb1fd4ab9d3a10b8d55c62a2855318dd55be2d284fe8c83190431f853caadb167c27f556b8a82151c2a18c5aaad331c42a68edaaacf04ec0ac5565a0f21f4483d556387b213f2479c8f3112552463db94910fe155863c990970b8d557e2b8856f259d5576152827eaab7097430048a5914a25d2aacc5450e76169ca075557a58e5556a149466a8071ddca01896ea6474c8c44555538816133c228555182824fac1d6554faa1a172243dc3ef025e21eaaa6c7610bcd552e40e86aaa95316bc26d94a8aa930e5c1619444aa8f19843d55531a76254c2aa2c5b90d8a120aa36d46d0ea5550639d8792aa7f158c33a8448aa4b190c0f9551589ba0402a89c013014950561a59414a9fb02ec01554f38bd223224b1c00d0346258aa76c7070ba94e662c185d492c70034a76939929fa258c6078ca31bb204dca924963aa2630345ec8c110b3e258ca8a5399a73253caa9ed2c52a7750944845535a85a2132a7fc4c9095d53f60cf83571312262c42c54f98b7a4d32a78c3d50b3553b6a7a94f92a6a0034a7994ed194e36ac65254ed801a53b4006819f16ce167c006819f258a242c32f94f10e7613fc089953f001a06141cb834105860e1417682e90f8e18a43b3434986920ac41e344018802425c96254f9801a53fc00694f929ea54eca7e800d2a82375c6e985a32a7a54646d15541801a53d4a9d94fd2a8253caaa1c3d7090955060cf859f2a7a54fea8c8b56aa7b20141a5819f072e0f1c158875301562d6c03e9104aa770034a9a953986961dfca9bc805274954d6a7a94fda9fa375c6e98d932a671ddc5f754fd801a067ca798b67274653f2a98c59f0b8d54be29284aaaa5b4ec496255258eda341ca92552b8ffa4d32a94c73b0a01549e962817d2a3e2422a92d3f91b49548e34e80c104cd42e62948527072e42e2a90c17d0329547e07492c2aa3b228c450909f2a3725bca0c551982fa1efc9db55159a0e3012a89c19f29da4b1448480e92a2a341e0c283971a0d4e66a7695132731545e16c8384aa2b53e49e28b56aa274e7c07494f9283253f2a88c6212a1f1a3c300550da12e4b1aa85c19f16cd240648088d107c1542696693c4a327004c8c95507a65a0f82a82c1c9009d540e33d87b0904320840ae5501921a4ff4484942d027605640ae811300e60bb412682b703a60bf2a7fc19f161153f60cf8b54a9f700440f854f9833e2c8aa7bc20d244953d6a7a8c0d0a9a374aa7ac5470a82303aa79c19f16c553c60cf8b64a9df2474469886ea9db067c5b054eb8cee1eaaa74c62307ed105e20b853ca9cf20544ab54e58c4e0fcaa71c461091553864318958a9bf4f3c2e454dd8a6e1142a62c40b0955023604681452989536e22b88f8a9b3165c24454d78c4e0fe2a6ac3ff24a10d7e2b3867706be1ec2a69c59f0a8212f41ec918aa9a303840155197a32e13faa67c5bb27a61174a66c3f90c461222a65c06903e552d6a5a87eaa5b3132496c54c9859e1cbaa63c6730c0153162b3835f02e9530e3159376a9830ba498382f0921f23944874b598972))) (q (ReplayFast.packedGroup 6 0x1cc417582ef064e0d0c1ac8113197a2f842a695669f1f172c2e495d1258a12d425c854b19aa336c66b8cdf013e422268ec58d0b16407c7c783a1070a0abcb1e827504fe4b8468e963d1fc240d482e83a72c8a0d6c80c4d1d927e3f847b08fa3050e347468d93f718f93e3e80f82af1f7a0eecb1e858d0b1609fc13a86931f1e0e141358f83015e4dc601c9001a08e58127dec3bb2c7a3df4b02886d106a21ac3a38039203e031405780b101663d647de80f304fe1a4c800826aa03f16342bf9653031d400680083630b7e0e4c06287cd01623d64b01964b068e201c8094f8f873e0d8c179963d077616342df857f203e0d1c0c782e52cba4dc47c7871f05763c0c45883930f9a597e4038f90a6e300e4b02886510da3c0c41a9371057159767c0904b2c0a1c7cb2dc8651e060aea80fd6192c7a0eec299853505d20bac19096032c12407c7c08f5f00725966b0296578162411eb23886ca03f594cb1e83bb055e09fc82396550e061b2437e83692cb20e9c7bf901f2046595c80e56599ef63fac7f68fe52caf1094af55655a0660e9c7fd56538b7e594609281a6ac8b16fc40382a92af958f62c6857f2c4e58f42c6858b2c8a58641c35645ac7a16342bf96452c96593e16d818eac9716342c585330a6a0e1419083a0ac8b162cb2482712c7a09740e181cf036214ccb25872f2c9a17dcb22564d83de0084300564b8b1615fc3f585330b7e148c16482c3128207b432187af100e4172b24c2e72c49591e41a80c4a08f411c7f983a720555916b1e81cf039a06c42c6858b0a6614d42bf818f02420b8417382db0e5e0e241c2825d04b60e84300802b2c7f07a4190563d838616342df857f2c7a320c6a78d37031e04c4b208d4cac7b58f4b1f564385ba0c82b20c59f2a3158feb1f858d0afe0e7481a818f05c20b6c80c9003074e0d947f0826d1f8958fe0e1963d073a34a42c6857f031e04941708bf306564062b1ec58d0a6614d42bf818f05c20b6c1cf831eac770154b0e5639ac66416486c8f212c1202ec82a8fa32bc23d82b19c28b05123d84b018fa29e8f17b41354f3d8f5e201a78ec2291e33018c45bc64703dd1f4e9808fa287773c643e985c107760a5c45b8f1d006606ec43789032c6609fc7a386930dd23d0430586e70dda18bcb1a8f3cac6f01540ef5635885a1962b19c29704e93c761dd82970fa609d445b83bb1e3258cc7a38ee50dd23d0430581bd10ca4d94b1a96372c123c72b1bc5c10c6e077402880591e2a02ec07556358b824c0478e82871e2a02ecb17563387760a5c3e9827eac631704b17c05f01d558ae1a183a0ac471a2412b4f458c1618c4acb81bc9e7318c432c4f17800a020245bc3bb052e3c643e98275116e0a7c44693251e2d22de144828b1e3a580c78a43bb9e321f4c29885330a6a148c7928f1710ca21bc9b2881d2c4609bc7a28f330c2222dc78e96091e8e1a047a683bb07420c4418382e905d63d142c4857f0e1e1aac79e848908da0da479c48b7ac563c5402c962d1e8e3c847a082ad116e4de2b16c05905265872b15c5c1055e039ab11cf252c463cd2b14c6f920b9588e1dc9619ac320e827a5c06300553c5e0d481bf037606f4019803d0c1618547a08f391dca3c5c7a585032ba5577600295dcac431bf47c8561d8c720772b0cd615073d584e1de8f908d7b1af43004f198fa63c62aefc0592bbd58262e08f298d32584a790c5c10d3218f437347d38fa60d8c29885330a6a148c7998f29073d1ff605d90d88fa71f4c0e185c10a6216fc29187fd1ace32346a0825d1a461b7c06d8f471e2a1b9c073863d01da03d47a08ee508a23cf42168d5a8ffb1f4cb048271038617042c4857f0ffa3c846448c7d1e9a1b7c7a386f71e7a122425c8c869e43162c2c68f21070a3d14798857f2c320e5cb1085c10a6614d4b0e8d4b1a3e354c06d87d11e2a3d2cb0182e3064158762df83a71e9a3cb4b0dc347100d58661d08f29877a3d32790c3751e691ff63fe85c11a7a32045a080f51e2a036c68e47fd8b8234f42c4857f1e7a1224b0d47d3838616342c58f210fa601cc798962502260b6c0b483891e5258741b28c8117e604dc2a6815727fa243409892c51a7d1f4eb0c8f251e42070c2c6858b0a66148c798827b2c463d2c3e996291e5a0e9cb1282db07123ca4b0e83650e3e32046a283911a6e22d43fe88971a86557c15d56299e963cc479081c3039e07342c6858b0afe148c16a82e107123ca478b93d506ca34fc6a284f90da24ddc79c47d38b1a15fc3e9962785c2063a3e9cf312c463d2c3e985350a463cb41d39627024a05d2b13cf4d1e623c842c6858b0a6614d4b1282db07123ca4b0e836519022fcc69b854d077a569c18f8d28ac4b16342bf818eac473cc47728f210b1a162c29a852305c60b7417381751e5a0e247948f1702a20d945f956199e42070c2c6858b0afe09cc7a28f312c320e2479483652c4635143e8961f1e95588e2c6858b0afe58863f5961f85ce063ab0ccf311e8a3b942c585350afe148c16d82dd05aa3c5c3f58f4b02ea5864796561d9e623c842c6858b0b7e0e2479483651a81586e25c8d3aac331f440a88c00ac2b16342c59614ac2f1ec43d68661277d58561618388ac27191c37356119a9e352c25c8d48ac1f0b7418f560d969212e45a3560b9e4258261368f24a64702d414193230535) (q (ReplayFast.packedGroup 6 0x3dd449f9057078a417282bd0591eea40d449f858d0b16415c1c382af16d60e345b650599eea24fc82b8fc5052258a482c50578a6214cc29a852304da09bc7c190571e66184401c905d123a1c3c37c886f20a6416440e84711f431a04355493f9eea3f847ba829d206a24fc7d181ff03ee080c80c8f8320aa0b8c82d87d120ba1bf482b493f9eea24fc7e290351f420a7497c9059062621fc442889711764c0482d87d120ba415c37e870320aa414c24792c8a60307d498096451f060b9416c820f041a3dc48019613020e0d9417982b8a60314cc29a82e305ba0c7c80952f9a06a0a740fa85c10a6614d43f793010c8e415c0f687d120b60b8cb074fa19fc20a0c7e2493f9f421f342df893f25f20d04b0d52f99eea24fc14e858d0a6614d42bf96452c9e0c7a49fcf75053a24fc80950798432086c77c501383ea3f8480c81ff042e0864809493f9f423dd43e685bf127e0f0c4035013ac263e8a49fc29d03ea16342c587a52c4a0b8416b87d3070a24fa7d0cf75053a3da4b2287ef25f23e84afe8ffa9f430d041a2834720d6404c7d0506b8b1a162c9d35013a02632b460b896b1bf1404e1c6904e9f43379c6558deb1a2e30527bac7cd053a16fc83583a12c32594c1a38307100e3da47ba8fb51ff607dc7c84f859f023f7c0fb8fa09eeb41acb0c83a12ca61f342df8347100e3da41cf82c306c60bcc1378f851f220b9480990791eea244c0ed892caca741acb0c839f04ba0e841619652accb599410e82111f11599678482131dd1594e29a853306420a74b1296532cc20abcb2256639e2608447c85661836a1f3414e81f50b1614cc2df8523039e3da41738807294a59743d74fad9f5a1f447d8565d8c865932835c3bd20d5591617c965d2cc23f6c0fc82112c89597617c81f52cc63dea835c29d03ea41ac1da965d052e0be4b3096639efe07fc10b8f771f523ba2b30c1f503ee082c1068f9d1f523be2b2ec3b520d65984b2e83b91ef559861dc8fdaacbb0a740fc8211077259160fa82f91f2e3ea4778563d80c607bab09c1ed03d6190c0318f08abfb07d47c881f7041a3ed478995bb80c607aa835c58d0b163da4835834105aa0e241d1556583fe3e82835c29d20d609cc9b8c1f51ff640cc10b821903fe3c4c83a8fa91f6941ae7b4829d0b1a162c29985351f0a0b741c483a3064240cc83583b91ff53da614e827104da3da47da8f8505c63fec819906b83ea085c10c8f1300c607bc32190749dfb07d47ef9017042e086477e903f1f53018c7c3c64303dd3e16ab2904e9ed3413c7fd81ff2aca0b8c81947ef8fde09dc79096090fa51fbe2e086e926021f4e3e987ef1eee083c7d447ef840607dc7c447d39ef63fb40fe8f968777162c2bf958a853b1fbc14e83bb033e17040738b3d16422d2406d8f6887770a743f783bb03860a941a9827519121f4c7b4c3bd1ed137ce02980808fa702c49b89612853b1fbc1d283bb0b821f4c0e1955d054a0d4cadd82752bfa322497c829d1be63dec7a7829b111620bc3818f87091e3e145b9429d853a3fca6f9c3bb2c0a219c445886d106a00e43e981c30fde0a94aae827506a657f464492f9074a37ca644c0bb20d51f4e2c5858d0fa60e1481a83630fde0e941dd857f071e22d499296052c9e3e0a48cc05300fd1f4e3f787d31232067c59e49198b8224647b0963d19122c8436f82ab20b23f84b0482871f4558f62e080db033e2d2248cc5c101ce02ec15590d925f11f4e3f782ad0fde0e941dd827504f63f8481a8fc51232170414282810fa6416248cc29b11124d142c6857f1f8a24641b2964f200558ce9929604853b3e3414e9604ac5f16342bf94b89f0b02c49be80cb005a00bc01d84691dd23e1404f94e8a0d71704b01962f048937ce9be829b1ea921a69b6962c8fdf1fbc434963d0b1a15fc68e827512823f8481a83a71f1e40624a0c375073d1fbe3f78941054e407a4a0d63d04fe09d434987ef10d206dc2c6857f031e04b4090901f211257f46f98245049e250430c864325f229bc30082c7059637241354df38b8216fc04f808901f641ac015825b073e4be46fb8df31bde12ec82952f9a5f24162afec6e92c12091a97cd6331fc141ae2e085bf0bee2aac5598abd14de1b9c25d86df20d542262c6857f1f1f0b5c0c747efac7a3e3c3f78d1d04fd3e3eb1e82751a3b0abc80f47ef84de58f43f74869ac7a34744348f8f055e1fbe13f85bf1a9e17046a58d1f0dbe55f43648d531a921edc2d1845709721fba7c7cd1d10d22d0a4adc5bf2afa201a434cd1d2c7a0eec80f82a704fe09d434981b510d2256cb228ffb1f22203cb02495b8b8216fc74b8abd06b60bac9df8669048e07943238df7074257f2434cf8f077658f480f82a704fe1a8468e88690f6e168c4ad964506b61bf4175824f0e621d7404f87d512ce4f3c2e492c51f7b1524741495baa32413c7c892f92c0921a67c783bb2c7a407c153827f1a3a1704434951912b63ef474d96450fc20d6c17548699a3a58f41dd859f211259148278f9110d20e52844c35b05d61d5c3ae8ea092b73e3c1dd963d203e0a9c13f8d1d2a323ef4b22835b05d20bac08987310eae1d7475086c912b612e47494fbda09e3e441c8886990d258127c7d63d203e0a9c13f86a11a3a17042df8cdd19b23e3cabe8ce09f1f1edc2d18f8f121624349b593fd0faa) (ReplayFast.packedGroup 6 0x148c16a82e305c24f542f78fa320b63dc4801820104061c7c0838eff20aa574c828803f09f2184c424461b83ea07b40f5864300c63bb498085ef876a0e82081c1e103b60a5c14e858d0afe040c0c783410a6614d42f74391852e0e422f7c2db063e0e461de93708207040c0cc901e82070a740ed8103053224d40f081cf039a06c414b83b70b1616242df857f0c363bf42f783a72c3209c40d396251e5a409cb17939505ce4ddc3f5901d08e63832081c61b126a0bcc0f081cf039a06c40ed8297076e0a740fa8efd0bde0e7cb0c894106c6096c12e9609072222d444b810303d2593438e8fb105761d3c3d2900e820707d40f785f70c8600ac08182b91ffe086480445ef83ea14cc29a831f058e406410c821720aa3bfc2f7965c926b186c45cc5330a6a0c8c19087ef9282586230dc1e104df0b84b1241e183b60a5c14e81e10fa609bc0fb962104fd09be14e81db052e591413783470682078414b895b1f6909be14e81db03c2186c0fb826f07423e8a137c1db053a078430d81f704de3e8a30dc29d03b64bbc7c1826f852e0ed4b2241e183ea07840f681eb0c86018c1378f8904363ba2137c1f5041e0834b0941e1852e59140fa83071f06083c1068d1c83b70edc299853503c21fbc45c92f92c322504190960903b63f6c815826d04de3dfc8138f2d0c221a0401c89351239076e0f092f92c3222e429a85330fde25041909609036a0e7c12e825b06c60edc14e81f50b1a15fc0ed81cd039e09b41388fd71fe63fc430d964d2c3e3ec230dc2f30bee190c0f4802b1fda040c49e82b9112e24ca0edc1db03c24be4b0c88b90a6a14cc3f78941064258240da839f04ba096c1b182f3076e0a74b2282e905d63df47c6826f1f1637b430d85f70c8607a4b328f89008624f4015892f02063c0c15c461b83ea07bcb2680630c3659926f6c5bf0e9e1d34b2f41db917214d429987ef03c24be4b0c8941064206d41cf825d04b60d8c179829d03ea06e410982112c8a0ba4175826f03b659947868ef51dca190c30d86110072593448e871d2cb5076e031804303de17dc321802b20e23d0480481030c2200e415c81db1239347682a8fa91dfd22e60f083a125f11fbe0f08d1d0fde0e847f047ef83c234741db829d0b1616fc2bf83471172201c36387eb1fe20b8c17287ef1ef63db47f9861112261a0449ac86f103a1aa245cc1e11a3a3fea3d2c5c11bf61b7c74d43958c8e07b20f0c1e1077e41e20f0c1e11fbe0f1482741e18f4a0e941db829d03ea07841568f552c8a3f6c6f68ff3072a3fb410e8ef100c607ac7388fb904e23fc449a893c872b0ab46f68ff3053a59143d28f5503c20e941db81f50c8607b40f780631de239c4b0580b1005e0e540628835117139c618988810e8e0e441b28fe106223f5a6f6c2ad1fb61e947aa81e1076e0a740fa85c12c12191c7dc81ed03de58540318ef1043a3fb437883bb078e0c447eb83651ce237b406d8cd283c30ab43d2829d1eaa3f6c7cb82071fda0784149828d1fe63c847dc41e19fb60a747cb82071fda07847f98f210dd209ea0f0c7a51eaa3e5c02c829d2c8a0e941db858d0afe18e40f083131f7209c40c78f971fb6162c29985350afe0b6c1738fd706421fac17a8de483c321fc44088750e8e07841c882f306c60e8c7f047a5853a170406880e705563f6c7848f751f2d0ede3d283b69eeb081482c493f85aa0e121dbcf75127e0a747af8efd076e4b2481a4efd9fbe3bf4ab29016876f3dd449f8f5f053a07d41a09035076e3e147b4c06903d51e967ba893f053a1e9478493a71ed23d440ff81f71eb63d3c1db8f609ed34e9c14e893f1eea1e947848fad0fa640bc7769301076f0b541a0858d0b160edc1d18f69071140be2e080ed01cd3ec62c58533294a1cbc16583a29f5b170407380ed274e0a7449f8f750f4a3c24afe902f0dfa583c7d88fad0fa20804786560f853a59247bb502f853a3dd49b84fb1a05e07fc7d855fd853a24fc7ba87a51e124e9c7bb858d0b160d0416a95fd1ed20e241d18fa304023c4aafec3c30f494e9e14e893f1eea1e947848f97274e57f477881fb040a3dec7ed82e31ff63fdc37e87d11fe157f67ba893f1eaa58c405d827b0dfa3fea9d3cf971fda081c7ed90799ff60edc7f04f0983ea17047848f5501ce01a498181eb0c860d047f68fdb043a41660768ef09e1307d478490591ec6190c0f681ef0682018c7ad82171dcd41660fa821904363d6c77383412b753c260fa85c101ce01a498181eb0c860d040768eed9dda41e478447a5a0b24b243d2905ca6033bfc10d90548f4b416496487a526023dd43e6829d0b7e201c9d38fa3040609ec37e9054a74f07d429985350a4601a498181eb0c860d1c17c960f0f5d3bb610d821720451e9698090590f9a0a742df9603017658c47bb8f6904e2201c3d28fad1dda1e8410b8f9c8f4b07fc10082031df21e947845301a0b24b2497ccf751fc14b267ba87cd053a14cc2df853507420e7cb0c894104b6580cb188321068e201c7b48f771f2e3bc40fd8f7a9eef3ddc0fb82011dd13dde776820d1eed41667ba893f0f9a0a742df8f551ec20e841cf96191282097482c8f5b2c8a592cb3082191ed20bb47b1879d100d4166b0c83a11eea24fc7aa87cd053a16fc1a38307100e3d447b481f71e9d415e1a383209eeb0abc156901e927f))))) (q (q (q (ReplayFast.packedGroup 6 0x104cacc4f258586072c0e48f24912b13b444a449589760ffc24a4fb181d21ee49b4817d0a2e23e27d6c59b095302f4254472785e20ba439387669f470f442db81310a0d3e763ab85e69f2f15342a38af49f23149c1904f8d87a20f542dd84dd09093e2e2ac95a89ebf16dc7af45ab8aaa16ac2824f819f0242fc104821523513e263e5859a9f0b17047b84f83846607427c0d11923fe07ec8e64f5589c23d6a498d0a31eaa24c48d2820d21753dfe0be91109efb14740c94f7b8b3224e21bcc3790b353ddeae482769eeb1f143f44f718b7a0f542778f6d830a1f142cd4f6789923d827b2c4b51ea23d847b1cf63097212f45654f6395be12ec5644f6187a20f54aa24f5f8ab657127adc3d107a602742b2844a9eb31b1c2f34f55a146434c8d881fb23ad3d461e883d32a7d3d3e2b393c89e9b15642db85069e83159c27783d30efe051c29e4f3daa62064a79ac1c3054a093a55acaad07b22ad2799c3392b413c9618d81e303ca062478ad2eb07093c4e0e182ea9dff133c98e436d8a060fe21b5c36d0af60daa3eec669298d1f5e3eb856f0fb93bf69d094669de3036c0ca4ee98ade15ec9dc4ee790c625d43f94dd18aa655549654dcf9aa2353439d8d529503004400980ea94ff29fc54086009a3b1b7c6e74c8985b60e1251dc6df1d3128e632686008207040c137800c92b7036c36f8f64926b1b7c6e8491f836e06d41c443018eee0c0245cc69f0c0121260d5891e8fa71c7c42445ef80c6028a2bfd3eb076114ce2d0951887231504ad342f9848a1d4a137c26f05f20e941c885332c4a3ba42c6858b0afe0b6c1cf83892c0622e41d0457f8bde040c49a875319125862299cf5b1ebe0e9c7aa4391874a407c13782f9020603cc07c8f611eb63b9c51c8f4f042228ea137c2f907223d841c8858d0b1615fc1378f8f070909be1378391074a040c29885330b7e14d42918f33206a3e0c4ad901f00723bfc0798fe1041a41743a981bb06b642244358867100e400c3a3888b0f9a0a7c1c9963906ca3f121c8c58d0afe589c17c83a50b820e443e983b71e9d1f4e1d282f90722040c3e98d1d1dce58ac3a981fb1ea20c1c1d047d3874a0be41c885c1076f03cc073439187223c543e98f2487233bf41c88f5512b63bc478981f5076e07ec77c8f969e63190c0f643918072040c2c6857f0fa60e443a981bb06862194436839d1e0620d41b180c5031e422400582e51eb23d9c796c71f057d0e46107820d03ee3d8c77383911ea13c4e081962b0ea53bf67a78f7b0fa71f4c1d0495b8b7e05c407681a68fa7040c2df830706860d143a981a701da3dda17cc3a50b1a162c2df857f05f2256c3e98807068e1e8477e818f1e1b0b5c784c3a107093bf61ce858d0afe3bf40c747d392b60be41d2858d0afe1f4c0c782e51dfb0b8429885330a6a148c799905b1f0602c430a80390e391f4e1d0858b0afe16340c782e50fd60b84081830706861c1437e87d30ea5256e4ad82f89df3190c18381ec92b716342bf818f05c2256c7c84d1d8b7e05c407c81a692b73d342c6857f12b60b940c7495b807202c468e907a87230c1c0f042f985f2256c1c84e71904e21fa4adc2f9074a256c80f810314770acc3a94a398b1a162cb1282db073e0e24488964a92b70e9408181f50722407c07c962512b606c417382db282e187c8198f13043a41d24add6632065021e51d8a39010d1fbe30f8efc85f31fbc4ad80d1074a3c240588e7105f23be437e8625203e040c2c6857f1fda3c3407d80451fd6074404f818f2c5e0b9c1fc8ff71e623f9277ccef901a2256c3f78e710c4a3c2405883a5203e040c2c6857f074e3cb481f8f0d01f6011481d81d1013e063cb1782e707f2412c81c8f318c0e11bc212932c9e1b3c3480f4f2d81a2256c3f786fd1ce13be6068895b0fde39c41d2901f02061bf477c4f2190e620bc0644ef99fb6189406890231df23c3638181009df301140e881f5044657847ce42f981a2256c3f78e711e123be47bf80390dfa0be4b2c4ef981a2256c3f78e711e123be47c08fdf0072082cb2c4ef981620e9c7bd80390dfa0be48004e71874a3be47384f099e5a3c941d38f309df3407c0818ef90e12187c0808efd84763bd277cc58d0afe587c2c585330b7e15fc29187eb1e793bd602281d09ce30e9477a8e7083c308bc0f04e71874a407c0818e7101f60e7c1d281031df21c54b22964b045e1d4a77cc58b0b1a0e24b04964a9ce3040449a8709049e1d4a3f7c95b074a040c2c6858b203e03e43f7839f0712592c488870b056639c277ac39f1ddb0b0c1d04e718ea659947388f7e92b73cd44ad8ee99fc240641d390349dcb3b94436495b874a407c4ad905c9dcb20a403f4e719df20854811495b81fe03e44ad81b900721c2c82990191dfe4154b328053085a58140408ded905221b268ec6150e39256e1d2870501f2040c4ad82b30e161d4cb2496651efd256e2c5857f0fd614cc2df8523100e1c2c3d74941a74630fa49ac93512823dec1088ef09283085c1058ee8926b3f6c7bf820d1df11e9645a889705751c76823891c8c3700ec9be45ef81da407a1dbcf7b1de208547f641f18c8607c21c8d655209d0a7636387ea83c3190c03181f083b71a1c12b41038206186c1d0829d076e076c0f085ef0721186e14e83b703b6078408185ef052e404a2f7c61b0afe) (q (ReplayFast.packedGroup 6 0x6142de81370aa64164426934102b13bb61c48eed070d509e0e1800ca5c75884ab28e589577165c0c74ab7ac423a94b428e2d284e39643b785a915762adc09b85531bee595474e84e72a521cec9719017258e253c074942d11ee4b0c17f805702f60754406431d8ede154c963831d129e15eca8f47658eca4cd2a13c76f026e588423493d129c22174a139682ad0b5884752855308d259fc161876d29225a0e398873b1d3a5a06098939505dd59feb108ea52c4225ac72c567d909a4ff4074942d1182065c17f8287076159ee40c8876acf30ce409b85530eda1edc3f8905912de25cc4a7884d213e1e4c42a81590e76206a3afc75f0d7e1faab3bc4d1088123ee3df88fb283559d686c964f0307060c2cd567380fa0572b38c339217d58860cd96209f1317fc2fd83d51f1159be25986f7095959b61ec8e64acd7017c071566987b22e42a61c04d2985599e1fa83f32696011c30e824eaccb0f6403e910aacc3194cb305663a16a0fcab30c76d0f7e51a2b2fc2b704a20dcab2ed51d05f5596e3c9894f01d24e7ca24947eacb3070c1785655830a594e09894bf8b6e063a048d4bf0122093a0f6c1eb03da01b42fe564f818209aab26c1b1036a09d2b25c1b7059a4d62a70d2c729c24f42b24cda52aca303ab22c5270a520c82b1cd4290d2958c615b82eaac5f1514a21562b8a4e14a418f47258e4a1f2ab14c1371675589602f80a2a74f091c9d3824eac43068ca3053378b6e0b8c99b561ba7a230c29aad3c712be4d52291c5230b35540622b84b90dbe572c3fa5461aa02557ca30554f897256baa30d54f2a020ccc2a994612a7f044c83c5501aa024c04a9f819f161954fea8093012a7e582c0cf8d07163d0c7618e8792ac33152c5f754d181be5342b0ac7b50d29582e2a58daaaad3096c1c3553f833e55a2a80d54f2a0254fc0cf8b891a0e2f4aa9fd4610262044c0cf8bcb2a6316a42a99443278e23aaa80c19f2bf15186a8096092a7e5404b05954f28c20ccc2a981410ede5474a8d82ff120a4ff4b098fdf258e05741a98731041254c46b95461866605043b7846928261edc4b7946111421cc439d82fb056e0bbc0cf8bcb272b16dc99bd3372729582e9fb960aaa372174a8d561386661dbc48288a1258e0becb07c731056e0bb2b05c19f173154fea80953f2c13067c59a56038b6e166aa9fd5012a7e553e0cf8b1a912b17042058894aa7f5404a9f819f2a9d57e6ab28b98aa9f553cab2c13728c5553eab28b98aa7f067c5c45501aa7e553caaf819f160a067c2a595012b5e12f45965501921a241496387311fbe193c199876f0a9654045968653164157162db850caa9f54fcaaf95c5033e553aa13c8a1284d553e2a5954f2bf24b1c3988b39100216f43f395fd8b32063aafcc5a1271957862d085c8aa9f152c2d0954f0e621cec99b8b32aa030ac41a99500a97f52fc12755c5833e2c12ae1c1cd04fd1236293848cab7b3cd40e194bfa97e0292162c181058956263989142aa7f54fc0cf9588ab531db434a918725961efc62255a3ab46003aacec4b9178556262d0854b0b9224249cf95652ad2506c59455698b42152c2e48909273e1db4a8c92cb161d55961cb9544aaab54645875545830a0b0ca22818eaa7f067c3b685a10a961724484939f164e4b2c586553190024fb2a63c6232af152ae03180a688d74dac32f85a90a8a1cec27d846b0109450e25e83d92286171aa1dc5b71a154f5648493c7a73e461a43ec87d27a911ae23587d490fb155c43e53a780c607ca9cad34b0a194dc60d882e8a63b11542565301a5924be6484939f25df1db496552d38b7a04c43b1887ca5973ba43f852c98b424e4a93bd451232b4ffc9c9518b8d42466a8bec13727f142fe1c68d08a173004400980e2a14715742669372a113174c92c507ba956125a82cc0e9273e4162783cf070af64e420adc1c302761dbc48288a102b64b1c17d81130e620adc1775079827605649e3884d0af64e7c9cb507582fa50ea82ec76f026e0ce44a7895112ae03a4a16936b086e51fc17d8f330af60adc08987d50e620bba82dc76d076250ec45e857b12d1416634a857b28fd4156a3c941aa0a74a6c2e9928ea0a304dc9e292d310a9412e074939f032a15ec34a503f8aa60ce43ca431d863a1f5281dc3430386091281cc3d309de14f281ad17d049d40ce7af855b1fce4072817d26924ee11cc89b502b8592050c0885027830611940615023836e06cc190501f88a2112c3cbc61d26ed021627385a511a9020e041800101091e463c885110f2d28265048a0b005528865108a23005540760939334a0330e3480c4db589a236d280cc76d0b4a1cec9a950178b520f6404950138e62403e2d8855502624f52804d1871719400e2d2956282b704ec3b78553120a4ff44508fdf02b60bfc327807303a6070c1245001836659327ffc1b32cb93d161078f449ff7080caf04ff78eda56727f9c7ff295114062a985008953160c25448518282214279ac3531e693fc602195bc9fdb084cafc4feb8c16570a7f2d5712ad13f862a091949fbf154c9654dad8b764e52390c5531b5913a6274872088130f34204436d8c4e0db20b1c06102c53f6e2a9958884c702ec1314daf868242e20dfc5bb1b5d06a60d481be9faf15042cf918a9f8b1edc9db4fb986de22bc456909f12da3dfa7dac4b1095e) (ReplayFast.packedGroup 6 0x67420354b9a8363942a50c3d9291552761ac96589a2b0e9c91d48f59a2a23d2a45c5450b4a13eaa25c5b7024e063aa1ac0a12b614d560929434a48f1e0ca5049ef8132023cacc434d8b6e156c0939033261a0d3247dc62307e50d360a3834d02e9202622b83ff096e036c24b4407801e101c2de89ef024a4b5c5e584e70b4a2024a25876d11f64b4422a845701a210d45e24809880e20244f7800f25ae2f2c2d281250b7a2ecc1ec944b0a8a506c9fb896d1712197c1a284fb0e620bc45b181c3169a0cdcb30501d828e02841a692e893df06640074809ac42491c0074407801e053c4f7901d284e15940cc8bd3137e270c5e585a90eda1edc8c385450e7625b44b7897112e64d5432f846b120a239484f84fb09fe05e40bd878f07ae00fc23681190c9e210477f8809178a04fc20380d9293d509e0cc8bb2a03b588400792470b6e156c093901d0e6206645e985a928660e34a2549ef801e1064a1389ef03322f4a4f7c54f001e16a48c3896d0cbe06644f78bcaa84f16dc09394270332512e7228b98a84f11a4a13817d03322f4ca058b88a84f156c2db9033261a049ca11c147068a05d2923c199174d1d863b0874f0c0127c628e819691bf134c979400fac42003c1b989f10342491c46f942316254c7606d8b0a91e321d441848df962e12dc2a784570b621ffca4e8b1909ce16941ec88fb161e1f149f6873109f61fa447886a111be11d247dc17d11f527c60d0924706e616c43ff84d325e6175458c85210a4a139c2d2931d161e1f1461889f0a63b1db40be92d111f6034498e524786e6491c0d08b1ea81f044c17853098aba13342ea52fda5fa1e4a233c69d08cd491e0d0924706e64c2458c81a10b5216c480c9187161e25b40c2865f268258ba9fdc18529714e1e1618f12a61316a492383730342461c4b6936b201e0e7439893bb161d491e1b981a1162141762aa93faa07f070c1b04af387a64e1a4a8cb4b0e762d421cec18507390dce1b98951030a04dc2d89059109a2bca618c7ff2b152ade4b2951a92a330c41b9895128460ccc0d08b7f06760c9c0d08333207e2e945d582c32a62044c55b503f834204c45bf82c3156f0ba4a138b4292a330c455b94230aba40fc2d281a109be1db409b89510e762eaa4a8c4e70aa625443c983fd29cd40fe0d08ba4956f403c3988ab69e0f096c13d4c3186e606141ce85b103422e940c7811318622e7a722c185031d30c62d285532ac64164475439d82620e724f8c1850b6216fc02d8eec873b16c40c7437393e20dccab294230342527419c813708d21db468b9059129e213481f885517222d043ff84292cc649a41ce92a496771db4783439d86860e724a8c5530f2625444ab865f086e13eca45815c904b20bc41249f193e255940d08b9c93e327c41b94aff91820ec257ec339156f154c3b6965a93e3068419c90bf133659e24f7c73b285d27b646a885a86e7068409b9463171d0c061a19268801f58841808c4f13e627bc1b98185001e31dc3e28ab72caa5a0c637812d0b4a27b4193832d066e30c45fe82c32b7e3c4c1c4874f04ba096c3008c070f06079419049edacaa31bcb4181132ae216f43b6940f0e62024e36392da80b74c24685400f86e60c044f889ed2c42313c2d48c0f2caa55c463784e70e762bf4618876f065a05043c9940f0126253c01f80e911ee064c0cb805b02f205ec007884702312bf639d82c30eda461c4b6896f0cbe2414b17879302260c9c19b82e903862ff2578c76f065a1e4a55bc301181d0dce1808c4102fa5884627941b12e6427c6078ab718ee586c6278c2106e60cdc5fe81c316360a9cabe4373989e3104a0d8975118a25cc84f896f120a25b445687bf0eda05f49b492d127964154289828317fa1e4c1b9834303861cc4b184ab7a83625b49b588ad0f7e11a42d4838d277640641b7873118de0adcb404a3788ae02124b2c339120a4ff44508fdf258e3ccc42a82fb05fe1c7c0838a3682b7044c0ad8964953720a4040430186022adc5788a9a95e74d047994af18672547a54dc301156e592419c813728c6345c82d8d41052e070cabe4a37857e4cfc424496586c2584a477c4e102011d960988764863b1614afe4301ac42069c55b8a3715360d8c55b8b3b067204dc1809655054e0c7457f8afd1c9a385c76e876f02b659f442e88c11e664b0c0cb83ad022a045c0bd80d7297a0e4a18ec30103862a6c153827f0d42595455b8b3b0672154c2d4831d1bc638443b7905d2a810c762d4830103862a6c153827f0d42595455b8b3b067204dc477876f02b60c74b3e885d0e763ccc42a92c3032e2bc4579803102f205ec06b95a291df16a435085531c8a1cec477924709f523be47588ef01d22594a25947ea48f0f5c1ec957f1c712a2617886210e4d0c0655b8b3b2a5206ac0d7830115112cee55b962115362cec51bcd171ae628dcb3c4b3b8f0e201c1618339026e0d0c92381af2a52070c78982e90e62044c3b68b3aaa5359e46ed4a9b95362ada971c2991ae52a6e09b9463153659e473d4ab7aa52588455b83331c5a0cec6a7832725c6069cb1082c32b7e154c2349683022604c4abc8e9d0b4a416447595632afe3a12b41c1852cff16f40c75529ac422adc1998e2d0676353c1938ea52cfe0b0c2d4918712da197c006965503863a7417481132c5d2ade9718ab72a3f))) (q (ReplayFast.packedGroup 6 0x56c3c58199066230d462996210ede0cb49f583b1052e2c3c62293d110ba304c48288a10d9209fc3ca82ff0386080c6004b0f8a964fec63992c506df2424a5e890c866316ec19886850a9654c4485865f0b460dbc6138e4527f6044cb178c2e8663152ca98890901d216ec2348c2902821dbc19893d1189a4fec61b478b8b8615b40d381250b76152c3c58bab171a0cb4a0f82fb0e620adc63d82ef16ce1b249eb81cf039a165cb58848909ae0fe23c5c56d0f162c3c1b7868516f92c3e2a59531121203a45bf93d1171d1e2e2e1856d034e188609293d882b715b42e1814f02b6069a20dc6c92c61056e3b6815a880f1cecb51415b8c4216ec20d878b029e36fc20381370a961e1c58785c9258a15c473b8e491f6241d49f0885d1bae0a5c0ad4b0f829e242448680e927fa3ec49bf8b0e9b7f38c475095271cb91e2e20d86210b7604c4438878b031e053c20381370a9605dc2cb8dad0d923ec442e80e9120a4ff4484879502ba17342168dbe9f634b0c7d88e228f17152c7188e5d1d124f4442e80e9120a4ff44848fdf0e4210b42e6441b8c4204dc234854b2a62106c48480e90f1647e4b3886851c3d1e2e09885bb031e05dc9dc462189ba16ec234854b27f6391408992d90b4654c493b862112160ce4199878b0cbe5a8c71552d98a962c3c42693fd01d224342e492c50ae24b0c7244b0f826e3ccca2883331c61188609b854b083649dc19c83331c5515b62e1819f033651843108b150c421db40cd819f25b220049ce87c5130225f4587856d25a24c7458b5543a58a30faa73d3cf0b994b660cf819b0c421db42a58bef163d3c9626b87148c43170c0cd9461033e04dc31096b5033e170c0cd94612abe18847928d0717053c9609b85c328c25ad42e194611e4a04dc3b68bc108362eec1cb81312a893c96aaf8b828c4316ec792819f0c424b62a0ec67908914b663b6854b0b862fbca0e46218eda152c5f7819f25b25abc0cf89d1139a4b641cb854b179e0d049628621121a2d449ec93fd0676539aa7fc45d29fd4b6609b876d0a962fbcaa1441b8a9654c448689051216197c484873b0f1e1e4c19d841a8663152ca98890d120a242c32f89090e760cc2430c5c110c10cc6198841b0f1d1ad62e0845d0992575496c86c10d6a5032792c8010d8a4e74b4785e68c430b0c18d8185070a16ec79281e505d64bac310968ead6f557c61756b5a8c62e4ab59d41b187d5ac62dd96b0a8e716ec368947327ad5ac62cb848aabb715c49675543a8c62e72a21c5bb0226550c27e40578e7a139c09b854b28a2055c7eb833b0f1600d447b841d00ae576c1f04fe1a5f24b1220dc5a30a96139ca218fe111ee00fc3048635083619641f088cb91962492459c8b310e55abe2dd93fa858b048416256ad8b761b3c13f862b091523b6476818e898b117426294c48adb16f4362845d09924b64aea939d216a51d224bc85f01d22394484856d092d5aae2e095d528195aa60688196ad1f165424484d70b321654b47818ead4f132422e95d50b82102ca4b940d0d820fa496c540d8c024baca06449990be03a4472890909315a96208894cad4716ecb5144958aee1252b51c4fb09fe0f5c08994bf957612129b1c13126c61664a5f51f9a78a395a166c2cd0221472688691c903f647e2b4dd69b12d95a86208853caa031684a8046dd8dba1e22b4fd4631ca95a76a318e50ad3722b41b856998c464ddab4bc185123d5a56aaf8c28ad2704dc19d94631a6d5a460078e8ead1f122c1b6c04b06d9533e20a8070a7bf4f041d7535b8b72533a815c79312af253c8158956a32b4f7ca2885712329076614f935b03b15a3622e93ae96b30ffcae7890911c22d62b45c00f1ac15a26a6f88c2a71b1db4a3487950ade4e32a34c76d28d1533e36292da8d9b529436687ea8997132ca67418781a259da08fc11f030d5a162a59684a97b03a4a16890529795a1e0a08196ad0b22f4461902ba73e4f3c815568187be1e22b3ec2012c7559e69cf80e90d2a15ec0c95661836e06d41c0565b8d920abc13f44b787fe12dc21856498b86003a153c1c3054e09fa97bd18725ee56c2476c5bb0b2e23b497356318b2e36b281ac09f0cf255fc1599034903f01ac40f53b98b464ee293bc5a324ed550609b94631ca5405e2a295408a9f153c80b5621826e050461a54cd8e623c4a815d5770d29061e0c3902aa83b2f4caaf8b8ca6d3123c636533fa99a12124a1cfeb26da4de23a2c5e91285176e3a285db0cb13ec60be92c3278a30d2421c4dd090d1a161b7854b2a622454462890d120a2424a1680e90ede0cb40a082fb283e4b0c17f87950762065c399817900b218dc1018287057e4cfc0ee436fa83a152ca988915118a242c9b58909115603a42d1817d071a1ee49dd8fb126d20dc40ca83af06de1f6c3998685027a02d414188430579586e12d8388ab9b003c58a55ab8c2e2472986c06901c50fbe1f7930d2b56013aa6ac4b729a94fa62a5876d026e4164774890927d24b3aadfc54b2a6156c62d3962eab470f9c7af55998a56166aab1c5a72775507619688c6a7574eaca9842fb8ede050417d88a3279e427ca0e541fa83e2bc2ab0c6c9091154c62d185c8aa5315dc1ff84bb2b99547e2a59560a9cf044ca2848439086095aa5ec76f065a050417f879507623fec0cb4407865a0ce461a400f801e) (q (ReplayFast.packedGroup 6 0xd34b0589fb0226152c092813107e21cf42cf890912162434074939f0cbe4ff4ab684fd1f62184c39a83cb13ee319c1ef876d20961fd434a857b0f7a064c09f813d184a034c36e49fb8a964b0c484812520b2314a1acc125026231321a6c359069a582c0cc805727d2319c2998c4493f314a41924359ac160d641a6819900ae152c17d93e913f627e46338c25186a16843b696852a020b1416185c9283e31b44848c01273e412c1a187f501a20ba436a81c9273b13547da52ef868640760e182e896f70d0c12746a38d461a943c44359869a066402b856d0a964b0c484939f06b24bbc62943598ada015c9ce434d80ae15b42e181a727c2582c5bd854b178216842e48915118a507c5a8890b0cbe0d6417d8b8d203a2edc1a68bcf29421cc4b2c8b66a83f0cdc9e553e197564e762a593d525854dc63318600a63b0cb41d852d1aabe389a961d5310b921684749499b8da209f2467c565291d210627794f08bd30e9c91c4265a5862f220adc5a30fb5049ea73897280af015c968812704ca06640ad86c50b76049497c85e90e621946afe87ea8bd30494362876d0b76152c2f485c9258a17342b784b50fe225bc4828793066e194425d9499178519465d8901d169517a63b6814f08d2152c484890b121a03a49cf865f120a1a54a0d87f50f261e3c2bd87bb0f7a0cdc3188193027a233c3288b9712aa140c1e5803f023221044cd85e8919f053c98e89550a0600fc30488cea63b398c80e8d3ea5f30494b4152d1824e09940cc854b0eda2fbc9688909273e506c3108b9ca5b3049472252d1a58a2f3a961c0db16f5049e13292d704ca0664093815a939b0d1417441279ebe0f5c1e88c7b0c4e1cc4093855b028e152c3b68bef25864b442e485cd0ae215bc25a84bb0fe227345e4897308ba575484f819501a253fc3a89488a5a3152c3b68bef12122434074939f2096241446b86950fea03443c9857b0daa0c9c0c994ff02ea146c039843109762f22961c54b0eda2fbcad18bb6958b5a0c9f681130e6255b239ec54b2a624b141f8456b82264f62132c5c30ada069c2a5873d2a624b1413283f1275e11742a585c90ade15c496293e918d21a544b9909f25b206521f8d3e918e509962e1856d034e15ac2a5873d0b9a54c42e1856d034e056cb578f8d09ba4fa43b68c4513f24b4406882c5026221c496184bb18da4f4c22e959329fe0fc46d692e70dc600ac364826501851cf62e1856d034e137402b85bb0a962424485890d273e197c9fe931d0e7a4ebc36285950b2e117424383d725f22b149a08fb0a6d3152c9f48ac5958a5aca97cc54b2d06044c3f58fb10e6255b4634904b25b3036c60f473d92124e7c97c91870e7a4e7c9f4876d20961fd406886d529fe31b4a518c248e7b15b42dd85c3034e137496c931d121a24249cf890b1f1a061439e9187273e4fa43b6904b13f21fd4b5393688e7b1e1c2e1856d100e4ff402b91470cbe4e7c2dd84690a9639140898fb1230e31ccab68fd720961cf4058932ca63b170c2b681a70ad624242dd93fb25f34e7cad452d9a7aa4b0e9f48c5ea3f3312c09b969ea337311c09b969c9d13506c5464323873e0c8a587d41b1a6d176ea0d8e56883f1374362848706da1faa02bc56d0a96015c0cc841f0bb52b163f587310a05107e20f896192124e7ca0d441f80ae04940cc85bb0ada107a342c1b726e1176ea9892c517564b5c5d2441f9c8a2e3a203c08f25d10dbe22e84ae80af170c2b681a70a96107c02b85c9258a15c42b78c4d026e258202bc56d0b86069c20f836f00ae13742ed4057883e106448693fd1216197c48484690a9613743428113025a466c265859f080e13fc27e83d7090e1b146298e9b0976015a1b7c56d0b86069c20f8ac506c60dbc26c85db9216197c2dd854b1d12167c20385db0d8a4ebc58796a28bb7242407485da9d13242407493c518992b162b685c3034e107c48693fd1216197c2e1856d034e056c2a584dd0d0a044c8cd859f080e13fc27e873107ae121c36286c10d923a2472e8c53158a55fc1619451064e505a8cdc909273e4bbc626468589ba16ec7228e57080e397455d93ae880f167c32f854b080d107e2a5841f2a621a142b5956518a51a162dd93fb0ad6397220fc909273e506c20f45dba78a314a2b5d3af0b2e52ea20fc5bb27f64be461b436f921203a472893c5188d0bee2a5941f065a0bec38f814127d60ec4342876f06de172496285cd0ae215ac961885d120a228428f879505fe107c30386350406176a883c76328e53ec609b8f329c571ee42d195311b7f441c3ed4b0f8b2a466a467c3e10232211c46745038b3e13ea198c4f309e20b4a0adc5bb0ada152c2e1815b0d8a0cc4281941f0e621fac2ca8599275e069c09293d68a07056c2818199275e16542cb86c50b7652ec3f5818f0e62044c9f48955185d212e9d785970b2a1b142dd96830fd60b7c784450382b615b42e181a70a064b5c3c5cb7d2c822e1a281c5c30ada069c0ad85bb0d8a1f143f5873125ae053c2a5876d132e264c5c3859f258a2554484890b121a03a49cf865f120a1a543fa84fb0f1e15ec3dd87bd0c6200fc3048193124204f442581188663557c0ad86c50b7615b42a58331033213749d78c29090e165409b850328c63862281d6830fd6044c2818731232e38aa198c56d16fd056e2dd856d0a96) (ReplayFast.packedGroup 6 0x1b440e8805b0fba14843d749959dd2153409b8abf158237e474f859f258a4edc484890b121a05ec0bc80e9273e197c9fe81970fe21fccab684fd02ae035c3ba87710db2184c01a878886935abc3e28d190a9a04dc71783492b4d23e603c96af0b7604f42e181a71a0e54ac58e81370a9a0d24ad38b8a869315c42b7859f1c8e1ddc967407980f20d223afc55927b501e60cf85bb1c8a01e46298359182e1edc2a092c512122fbc074939f0a3a065c3f995d901a21b54a7f8c4a87e313f4a2183d70b1e16542438eed0d92016a03cc4dd026e15342dd8e450226067c9fd875f121a4ff40ab80731216197c484939f01d223e44ab80791d4237ec2cf944308ba3ba4aec8e9a80f3153409b85a30f6e2654aec93b725961fcc0cb817b02f21dd436a86d901a2035ca7f8e9515622abc6a5956d00f20fc24cac0731bea347c27e807d07ae37bc33a844c92af137415996a9020123e63af890b0cbe24249cf813d1d4e37e474f85a30f6e5764a21845d1d311ef62a692768ebf4b14a988ea08d6701ec08b815686931acc2e181a7072e061409e83411b5e0b0c1c2831b0f6a16543e487c706925abc5bc8b1d17aa2f349ec854d0b464b14484890b273e197caec944309922f1a1a4c341100a1dfca0a83490f621d6c7ff46b38b86069c0c285bb027a1acc40283570a121d7c48492c5179e1a1458c475f81d24e7c3de88f908ba13243c7878b0ebe50644ca48f997922e149d18bc28f7b4e7c0749419171a2da43ddc7b72bb11e3e3e486e30bb51e2e010802707a6038c256475fabaa5aac9df866b8cd61eaa36ec137032d1ace58e8bd50cdb19b45c546858a9a54c2336c5a30a9a569a2edc5c108ba1324acc8f7287e31cdc39f878887bf152c4ab43dd825a063a1a6c3432069064e19c833717f104fe934842924e904f60c980d30b7a015c1a6813d0332049496b8147068a1a141ee92e9011e026409f85a12a32267c99943dda5ae04fc2a585a10b92242c32f88dd121254645cb83dd097a2e421eed39f0d2a1ed42bb96690db904fe5dd859f2a322e4a09ec34d0326034c02b854b07e2176c2d085c912124e7cb0a81930b8615b402b80d3069a069c1f8854b0bb616842e48909273e1acc33685bd0a9616842e4890b0cbe2374484939f27d21db4a8c86950fea412c3dd87bd2cf227644ee85770daa034409f813d2cee30f425c86dd07be0f7439ec0d50db61e2236ed48b231611d2359c54b00ae064c069834d07e2176c2d085c912124e7cb0a85db0a9616842e48909273e19b4485865f11ba16f49f495190d2a30e42bb84bd07b211d435093688cdb4fa4b5945db8dba167c9f4951918750fc62de9363026236cca20876325a6149429393950a1a0bbc1e881b7058e0c1418e87eb0ebe1acc37586fd14710d360c9834d01a6015c1f8819925ae0bec3c543f18a960bec2ed85a10b9224249cf90592836309a0c9c0d325f2170c2b681a701a61f140c2834d020616f402b854b03260b14776866d2d06044c096926f0e7a16842e4890d27fa3ec41f8854b0b421724485865f058a06143e2891f1ee216f4270878f158a55bc39892db294a1b1c35986bf0dfa180402d840d0a4211221f8c1850f8a19b448f81031ee216f42a585a10b92242c32f8909273e1e3ca69956f18321cc43b687f520960fc4a8086d501a23ed462b478f8a9616842e48909273e307c3b687f52096540436a80d1273a31a239ec1850f8a3bb4336891f02063dc42de854b0dba167c96289091216243448a939f0cbe4ff44628ac509fe3ec43988c1b25b652943b687f52096507c36386b30d7e1c14300828b05262fe402d81e51f291b769f48c608cdb0614a5d4193869a0bec06985bd00ae152c2ed85a10b92242c486865f27fa064c08981311f6219b4ab7873125b61b1c601466da7d25ada2edd3e918590d361a6856d01a6015c3368125063a4b5c36e85a10e7a0d140a3854b0b9224249cf8a8f1d1204942de85db25d2023c04c93328e7b557ca8c8e188bb7176c2a58fe129711b7672996411d1919b61a680d300ae15b42a585c3034e1cf42d085c9121224349cf93fd0dba1ed42ca8599063a52ec08985db29a6139c8cd866d01da027c6da91f908ae23e40be8c372d265142336c73d0a9616842e48909273e1664a5d85db1216197c18e811309fa0f5ca69919b151e3a24270844d0cda198ca3a46dd8b8615b40d3834d01a616f402b8c6d13f64b0c04b85bd18da4b0c096854b0e7a16842e48909273e176c48689051216197c36e878f07ae0134a4587310fce1fac17882ef0e0a1bf41a1830512622c3a961c54b0e7a16842e48909273e176c7f0919a93f715b42a585c300ae0d3439e85a10b9224249cf80d318da176c5478e891216197c0d385bd1fc2466c961808b2666044c4fd956ea58715b41a6854b01a616f42e180570e7a16842e48909273e31b42ed926f1fc2466c48689050f1e069a547d41b151d1e3e270878f08993f862d0914313f71cc44fd4c6d8b7a1d8c4fdc7eb0d8e00324fbc66d26e11e3e327878f0e62513c3f3478f8eda1e3a39ed54118911b7696893012d290d3606992f906990fc63e292db0e061f9a1a6c56d00ae170c0d381930262044c1a683591892305c96294d30eda54044848c4718964e7c82584d108161fd4068930e869b4c047f08e8c83275a0c069c56d00ae)))) (q (q (ReplayFast.packedGroup 6 0x242448a942d273e231417f87f507620a245ba47e9970e015c5dd85a10b7a5284599959d097a0bec9fb95a717622f345cb853f0ff219d43e287e92aa63bfc04c9698a943172ca9d8b3280af015c5b0549f8abe523e3fd93c8a917068c5e5548982760ccc0ac538f86564e3aa32c76d06724e4202bd465179a3fcc02b8bcaa8cb1fe4a32405780ae2cca558cab117f22422a32c6d11f39518e3ff8db50d8a2eec2e189bd13722ccc0078bcd28c3157c3f6544f93ba51daa21c75b0c321eaa9bdc4b92b5e36b448449018796240233fd37b0cfd51063219302917313bc278858f0b2222e2a02cb19169601f45d853fb8c3a0fe29f5c46d084e0f829f0c43d07e54f6e0a38565248d4ece3438258a73b1b242435395a64e24729c1c445258521a643492c0a6e318e40fb95dea6d309c43f7535f8e3e0af26f6c0351bda0202987c0b50626037441e8882a60307e496052e990f222140ee800504ad4b96195943ea5a70cacab352d181b65a1a961c61d0cf941ee06d8195280a41ea93bc7772cb949d60838118a4df07ec10691daa3f343e4214928aa33711ccaf74ded9bda06a28c5c75305323612825c5bb08ba1324ab0500380a63ffe01780809fc3181431b96349f8b08f40b880a287df155c1f74f7da4a60bd49244f7392c23dca7bac51d12d13dce2a585cc9dbf1edc3f992cd28fd3b5639d8afc9d43154c19c87928cd71df43bd86010e9219aa74fc55f0b62175274dc4ab095e104c0714e8d803607ba744c5670f593926355935f126d391e10795e89c8702c40644e1380b20a1c0ee4dfb80c6088c0544de5a35a46dc101919e882f17f420b4dc98eee0bfa6dac5bd1ee936b62d094da92cb24249cf941b122a2314a16890d06721db409d82ff0fea0ec414489648af7065c0ca851b0a3a15e42bd93b3093907ae18381ea9b1b00bc30284731adf10a41f041eb844207aa6b5c6931289349e0a3877f06a2408a558c17d0f7e51942e6450fa73e03a4558449b8ff24e9224cc85f09322394287849a9a33007c01280e28953165c25445038a82140a689c781299131ce2a1900298db1a74b274c6986220dd46e4938304d510ce2a88432985f04ec6c6409b8b463f12043c09b010d239e0d68d1290f700d4473487187ce21ec4388557037e044c0918af32b0a055a449c5711125307e3658c1497f305f49cf80e90f7e4442587c13d16c92b1696286df13d11ad622e87c5123e1b14264878f0d6a1fac31396aa958302ec9864995a84a265255fc6c909152ac60ca81970af64b7a03cc62100f12abe36484d70911125e484849711c2527a547c6770f6125a64b488bc94734b144f4c90913bb03a49cf87f30fea15ec7be49d9917a230c9f5939f279e55dc96f49959212172a4abc6670f61213e9ff8156859f0b3cb25484b8f6e1f6a3ddc3491c9d0fc606d819680f30fc403c46cb8f6e57642e289730a264f3ca9845c58b8a5762262c54d065655421f8c5c3074a069c0c285bb020639141f887c50d8a4ebc42592db0b1e0b0c17383892cb6016a1f8c5c3074a069c2dd93fb09ba131436587bb18e6167c1f847bb8b860e940d384c50d9616ec9fd84dd027a168c42782c307e231c41a3877f0f764e942a48c5887e315041f892c48d9716ec722812d0242044c9fd8f8d09ba0e940c281370a9a27644ee82c30d960d1c3bf93a509964cfc2ca8461123e00ac60383211dd24654031833512ad1b2e2a685bb27f604f43658edf27260fc697285bb1c8a044c081818507e113162dd85c3074a069c722811327f6040c26e8185098a265463985410b3e4b14485865f07e126562e183a5034e131440385bb27f6213c16183470f76144c2888541183e27a44ca87b70fe231a42e2c97301b617123ddc5a30b860e940d385bb27f6391426e95311216197c3dd85951b5a510c3648c0c8f7754c4485865f12124e7c2d185bb0b86069c722811327f6040c26e8185123e3bb44ca87bb2ada13f4a21873107ae163c175848704e2016a3ddcc1f0f7631a24fdc7b70fe5213e2e181a70b764fec1d09661132a213c2a08c1f185e31a43db80db10a1213e2d185bb0b86069c722811327f6040c26e81852a622424485939f0cbe0fc4a098c2e898b0e942e188070b763914096811327f6137409b854d13b227741a3877f13f61ed42ca8dad090a4cfc37586fd07ae158c26287af0e62213c0ac8157066a01cc4ab484f909a213c9cf865f0a063b54aec8e1293f727642a681370b7639140898185123e26547749195066a255c039815706b321349fe80e9121a0d624abc5bb27f627ec48492c51daa384c6b795d9259a255a4fdc0e9273e255c69395d91ad527762a685bb1c8a044c9fd83a5074259847749195132a0cac7248e431bca4b149d095d893b3153409b85bb1c8a044c26e953124ee2424486833501d24ff40ab807312ae065c0688101055e1d4a4cac5bb1c8a04b49fd8f8d030a5a9c26548f9865e2572366c19f00191b2e2d1859f1dbd1ae69e7909f06b34e4c2b8947e8693153409b87772b4e3ba4aed407980f204f447c819f02063dc4b4181850f8a247c2dd834906b231442a0859f0eae569c96d8c290d961b4416183470efe1b34a0b838903ca016c297832086935a0c096811302063dc4b5781850f8a247c2dd854d06920b0c1c49195064e26543ab877f25b6529417586cb0d72) (q (ReplayFast.packedGroup 6 0x1f8a6edc97111ca53526ebc32b065a30424c4cd990e42170c0d087ff131252a4ac549899312262ca304ab78ede05049fb8ab695ff2bfc0ae4d9983422c8a6c4c451089a0fac57947c183f2488a3a7c74f0f81329e1ec923e982706840ce8b08951f1dfc1a78a8e96cf1dfc33b834f0f6129a60898fb0926b068c00647218e42564c6ed472194d2304ca85800d126a377409e8ca6880704ec3b78fdf08061c82534c19916cd27660a0951d1b9124d649a8d892b26376c2a68ca713b23ba435c83b10a1225cc6eb87f3258a0a2c533c50f121124d66538a6714d20c9c1958d99066a1d4cac98ddb1dd21ae44b98509058a1fcc6eb86d5258a242428780d11b1224d45b384d50eb253fc7da82b32cce02540969504ab2706845b34a8f8abe200c547558bab0a2d72a1ec38d287956160078b64aaef06cc0d88246a68f14dc3bd949a882f4d1c20b556f96ba12f45ad556d845e3ea2ab4c77d0cc21ec2a88c77d0ef61c6ca88871891f304ec47c5567a19642dc0fb90a69adf00d46b75551804200a40a69038aa9b477c10791d0a8df01f4a3751d3a3a645841469202a343083c8d05493860e0e529f2c04b07e9444e8898c728fc716f42ac95d70eaa4eb49f287a90c3a524c09787e29b63575c3aa85b5216a36c2a9dd4d11f694ffe26794c4a5a74ffc96940b981724bc674d80e6917712b4373483f8c6219644919365051e2122370c639091e037437088bb107d00fe01f92f0aa1b015431b820903bd059e030816701453cb60838f2c9f0701147c154e9808e53a2a81c02f08de35baa6fc46f1759232e465865c8fa7041c3e940d38f9a034aa6dd03307e9145e28b8515259d53362ae84cd273253127bfc96d10b61efc7bf54bd8ac61dfc1a79502a0ab0ce482a54b59002562aa3bcbf9071a51da40dc7bf0fe515de2bb881aa947167ca5c53ab871a4eac1d754918a8a522e39d876d29213e567ec8fd505ea3e52a41cfdd0fa23fd23e0c7c1294951c6a8695b2a32f1cec8cb437d86fa520a3afc75d0ebd518e2b3835d02e90ea614c83a8a8671cc4281505b826e0ce482d52bf82624cd257fd3fd15fd1d162d084b90e891b462dc86d129694ad60db81b3063535be3048d6e8bc3002c00282f5057a17840ef51a3a56a468c10491c8a56b06e410a91c8a23b447495f84292569484e3b687f4a18f484c21490c6a82b04f40075381a53a483414791eca6db169c39d9432a35f51c42e44fb98eae3e761ad94ea9e670e346d34f15803e0094072438b836e06d41c54ba19656003c5d04daf88524cb26c2d1af23a92f3e0a292f4979b11cc996471d8c221c725e5c73b19992f0e0a3839896a72d4c6c2405b830a0dec02d4bbb8aa24b4a5a9c1a116a52ec6a058e16974b49548e181f923d92e1e01581892ad11afe35f954c82e71b8ca62416582e6059429e4b4b82de2d2a5bac0332c6e4db49604b4b808608f4077962496671844af44b198a9a2fba4dec147063d015e59987e9179a015c5d2813d291526e612d802a8fd32d2c02b8ba5137a26e43f48805072e0d5c9c0877f058636bca0a87b10eb606143218f148fd32e1c3f48b1916ea2f2c1a48b32972f08ac7c34b4b96962f2c5bac05703462e925a5cb970fd22c64599817d2a324ee42d094cd179d26ee3df817d1f7126de0be93b88fd3015c0cd8ba48e8b1b7c22b95cb2bb110d636387f91f39015e3a2843500ae528c3f48b968e8b10d402b8bcb0b42533221ac057179626dc4dd8bcf16ea10d45cb94bd071a582c3a28bcd16320d4402b8bcb179e2dd49c58731137626dc3a28b190b461dfc2b387af0cee19d45a58bb1053215245b0d689075d27be28894de8e8b1edc2d1854d28ca17245f7890912161dd43b8939f26d61fcc3ed87d90db218343a1c7450e8510d65998bcf086a2e1c1618b6116ea015c5e585a3074a1b2c5e1904b13de17245f789090ed21db428789dd179a034436a8d11034e0d1c09281470ace0ba40ba832103860734a5549ef8a7e152c2a68549179a2c645d893550cea3bfcaa9875b01324dda21acbcf00ae1edc5e585a3137a26e43bb941317de25cc29f854b0a9a15249e78bcd16322ec42e5811f024a19d49ec8b3317762144ace80d12aa627bc21a481b8a32127202bcf33179e206c59985c327ee2e1c02b8bbb001e527c5e64f3390362ccc79985b1179a1ee40ce8b19278a218c4ba953b16e93cce40d8b332ce2536a40dcb33136e2e5ca318bcf2aa22f343b69187033a25bc4b98b1927fa427c2a9813710aa206c7995551972e518c5e787b716662dd42d88191033a134c58c8bc32a8304dc2e2553babb22f0c2698190aa570d6c0e187dd048d53c603a87888ff71fec2d7934ca9cf277445e54db833a2c62a66c0571775532616194cca7371dfc9cd41ef80de07baa5ecb87071a2f2c2d192e5163252f4a6d943f075e0cb41948bcd1696539c5d885490b92532448454e7852e19ec050824f03862d82a6dc8bd299303a49e88b32a5cb168c2a6968925c952f65e58327287e230c9e795312b7e15345e6835d16311fa65e594b9179a1fa44de89b929770d1c42c54b98a963414a0d54a38fd22f2c4de89b929462c64599834510b204f45e653c1917a27649e0939f28931444a2454a3979616f459993e9179a52863fc934c8fd32f2c02b8bbb0b422e1c3bb87e91632153409d832b0b92) (ReplayFast.packedGroup 6 0x3545648a850b42265206ac3df15963d8c24c95cf12125094535407b95960f247b2854d026e29bc06a81f509321b6c36b8ee90b9a1ae41ac8909121624344b9850f276a237446b92cb01b2124c248857102f21dc4539897b14ea2a1c23a807b085e0f6c39e40d5826e15341e484990db61b5c77485cd0d720d64484890b121a25cc28793b511ba235c96580d901aa124c248857102f21dc47cb8a33146225e423a8a8700f61e241ed842e9f2f0cd40ae807d14e53e2610c821321493d967b28a6f893229ba7b2d5930932275a5accf891f2e2d647b24f97959612645394f89959628545ac8a1293d327a4ae74a778a9253544708a76958b1fa45624f65893229d279ec6df140d3bc61ec8a7288eb36a4304860508e92b164d783df097226144c8849981b61b7c24c857a8fd327d47c689911f1a26141ef83d11de22744aeb8ac50fd13bc67c6898507be1b2c4c849f5943e27d44e5814d1546068403c8afa93eb272c0cc8ae707be272c0d08afb13ea1534aa78a1f121204dc07483f114f92bbe27c918e95d7040c7b849618dbe45e20a6c96102992b6e273854126f525864b0813d15b52b760cf89c4940312e44c28f8d142925864b0819f130925860a6896115de0f7c56d8a0115ba0f447af94a300ad2b761ef8aef12c2053456d8a011302053456d93e915b62bbc0a683df12c22614500c3d11f1a3d54abf813d13a628542a5954f122a231448480e906724f141d88a010532281a56dc14d12c22b7456d8aeb1f1a16d2575cadd12c22b6c4e24add92c206747aa89c495b706841e8801907a600842ae8aeb09be3cf20a6c14d15b62bec4b08add13ea2be457b92c5121203a49e28a1e95bb3d544e54adb829a06844e545b5943a003c572450d826216d41e887630a1925864b081a10b620f441ea8adb09b6121256dc14d139626bc2e1800f130925860a6896115b62b5c09e8a1292c32b7477883df0b42115c25d814d12c2287c0be907b14f925862a489612a9d3bc61ef8add1de226bc1ef8add1de22afc4c54ef1897615247c68a7527c603a450a817d1de13d3e09895c495bb3d3c56e8ae49eb713749ce4f4f829a2bec0078a1c9e7b028c2254aef934a2bbc0d08abc95df05345774af98aae3e8a577cac3027a283a576c5551f452afe2dd83d107aa2afa575c3d107a6157426f941c95d315048a14517826e0aae2e28a7a829b05341558517141d29de484954e8a2f2bac0a682ab13be2ba428b8abc85570aac0cf899094b316a42d28a768a2f05f42a693b928fe03a44848a590b990aae28b85f70bf61b9c1b1802704d60f7c36f802101d62bb4155917922be0ee48b9916506ca0a048b3831122b50aae2fd8363004e09ac06d82ab241e0ef490d42ab851a0a0c50282ab246e4764188922d06ca4872576c5fb004e09ac2fb802103e60e8c8bc91f3051a483a28bc98515d22714575898102fa04dc9dc851713a12bae0cd8199029a2692574c14d034606560d089a4829b06540a68ae903422602574c19d03292b767c689c4832b06540a689f3156706644e24a978a86147a0cac3df032a2a5c1e88ab31446575c50c92c512124e7c00c8029004e00843fc94671e9e2822559c3df032a2acc54bc7b90b462a5c0be93b6952f0064014802700422a5c484939f28ce564c5044a978b4657442e58a13096a3d6c4c24195829a0f7c4e98add0b460654ae88a970b9506560be890901d2065406d89d695bb05344e98ab394b22ac254bc9e3096a3d4252cc3df097612d47b28f5115b9145e1e895d700ae3d9479e414d87be29641c687b9271e053428b8a97026e05f42e293b914f52a5e3dc8a1d0a9a2acca98451789de29643e683630b7e0f7c2d88f8902ee1ee457484570b522a5c7bf851711a92ba65748a58829b0064014802700420534504876922f92ba656f8a15217e0cd45478a3295bf157c4019410959713847a84a5994b2288c3df8a5907be0f44aeb8a19152e28749628ab392124e7caec8a06952f06844c24a8787fe12eca3e815d0862182419a8da894b34f1407489090a1229647cb8a87258a17347b28af8950f2c0421a8a6494b3157c2df93c510c625d40a787bf150e5544a478a5894ef0f4453b4a878ed21fc253bcb012bae2bd20a6c14f003200a40138021029a40e453b8a0925ca287253bc38d02fa34249dc832b151529660d089d0946b5004a9848418b7e16c40c28840942f1dfc81c49b587b2442a1efc3df034226d21efc3df142d279e19c876d202d0f7e53b83df15de5494559959913ce2bac2a6953112124e7ca098a8727d22bb41a38bf9152e0b0c287947315d228e448a88c50b460f4414589b507623e3419a8adf146a2964abf8f132b122b2aa39d59913ce2bac50b93e90a122bb21efd5a3152e2bac1ef8ae90b3e546450b43dfaa4a2accad18a972b32279c575854d07a2575c57683390eda52e41ef87930b421cc452c8adf026251caad1d525156656761378f70ab3306644da559384de3d02ac5c5bf1ee1465e2a59196a07316fc2af9038aa4b067c4da458b8b22162c29e547d8a9251f2993c6810c221aa499395f4902f1b0c40b551d8b5e1752370c6810dc1542e1368f82aa0b1a1ca3d4db19b620f44aeb54a9aa6214448454db18ab236c2a30c54d2a65505ea2c9416a3b706ac31c89209fbf082c8ed4ddd848a549412747e38ff2))) (q (ReplayFast.packedGroup 6 0x25c60ce806b077203cc05c839f07424ce45d4813d0c425a42443d4c526e61194b3542958b764cfa0b6ca6d1d3501ae07983b9076e0a5c068839f074201ac0b681a70b8616c42ea85250a4e14a4161832103a64c3405e930509561ed436a960705522d4c14a888712e21fca1bbd0b906ee29e256ecadd228a4ac423892b296b3109ca6f416d87720e841cf82c302d92bae2e0852b094e166a0b6c3b9073e0e84035816d0606051c0798ae9824a2b2256ecadd257211bc8a44add88da11cc8a34ac9a17205d4536966a82db0c0c0a380f32172149c0b68a79864229b49864303830a051c0798585031a0e2405d8a31261a3e440ba406b87720e841cf83b70b8203cc181830b14f2069c0c2816b1c8a16042c28165071201ac05d80e2950f06143e28db52be20e2253cc3b901e616c42ea85250a420e7c0c28327074202e41db85c1052e0d0c15a904b14f21b547d687b5129529e638884ab2be229ca4a5c3b112961fca05cc0f3076e0ee4380870d0e161bd453e8a79144a193c14b80b925e653342d88e9f073e0e842ea81850a4e14a429f82c306420c9c0c7811300ae2a1c56492ff176a23d647a8c7295932ea4559d2f717552a1e5438e9125ee3a4a543d2ff177d02e607983b90172160c543839e94eb44c453a9134950f4b640d340b9877203cc0d3870d09521bd485c83b709563a6c03580250172049499940b9876e1bd438680f31d3602ec1dc80b90b0a29fe776839e94fb117453dc5bb091129e66da839e94eb11b48974a738b2a3bb2536c01b004a009c9994a078c722dd24f5c3790ff91b86344828f0dc126463bf83a08dc358ec997825686f30dec1bc45c780b20a4c05886e087b71e049c242ab80f60aac26a899085570aac53d85fb0bfe17dc2f885c707b629f47a88a73097a264453a8ab313d629fa1edc5c7055629ec2fd85ff0bee17c45368a7f1ec229d425e899107b64fa45034a6d855629ec2a5807b07a60f5425586d5150d171e1558a7b00f617042fd85ff0bee17c45648a7f1ec229d42d08a7914fa152c2e38909273e506c5364a798bfe17c42fd85f7159229fc7b08a7507a2575c3fc8f5114f23bc49584ac9855629ec03d83d307aa12ac36a84ad01a22b1453e8f5114e65694484850f140d2b162d1854b2ae6521a559c2ab14f62acc53e8f5114e612f47c68a7495670aac53d85a300f60f541e984ab0daa0f44a438973279e4e4c1ed93d3097a29d2543d5312742521a542c4d30b620642536cf7114d929be0e193a694d73e1403d471d85224c3a35ac0390e3916e62dc86b494b3152c9c64919805e2462519c553291128c605d966a94471fe46d84a178c1e4faa507c0f91f8928262d08ae892f3009c4bc4a018b4229620b9c46302e500fe309803e93eb01146fd478b845a3be2254c3d50f15119e2c784a88183030423349eb9ece01ea39ec6d70e79275e09d9612854b0a94ade49d5a56a4d6220fc5b9083d274634c96748d6b3d9c35a49a58b0a5a3a048c01101211ace2a386b2931715348ca497b828249da4bcc0252325239e34388e68f171e2c03d49618262441a4adc54d28a116be2d78c30921f04c499b484182fa168c1c693de8fd31f1c68947c18b7616dc9bb47858c224b022b6c56d2b062cca2b6c03908e20322283c5070ada35dc10c8217217515b628390b723a2086c8ef45078a0e15b4100820321c915b628390cb0412488a283c1ff040e081486944998a0e12646f281ff040e46c2283c5072a9a082c10991d68a0f467c8ce8219234912660fb81fd0f8111d630895f487bf0a24143918484df33e4680873b19fd09566708cdb0e76337a0cac2850d120d9412a414d8d121fca03dc14d04de01ec0d18474829b12640a681951579053624c826f00f605340078ae515663e340d3414d893209bc03d800f033a0684137814d10821ed403d87870a0e2bb42d885bf07be17fc2fb898b0ada1e14aa889af0b9e0f441ea84848adb17fc3c385f10ece2744161856d0fd204dc76a85c514f11fa6a4889ea8adb0c9c19c83371e26275228bc6c71b69141e283851704de01ec48787e90ada2712487c19f0fd304f455e46db8b5e1f146184517874a2bac0a64507ab16053223ac56d15b905360a6849908ea2a7a24cc26f027a01ea24ac73b1fed124e3b7813b11ed124628282e70a0d0eee36f87f484df01ec1378a1d0a96053450683df0776288c2d18a010b8e24249cf8f3d290d0eee1dd880115d50eee7b883bb140909be0a68a0d04de562c511426f95da01ec0d18a0f029a28341ef8a190e7615143e685ff0f0e17c43b388410f6a09bc79e959a84df0064014802700420cb419c8a0926aa274a03dc07b0342261403d81a1092209bc4d24491834601ea23ac1a1133d09be03d89f504de285c09a814d07be11d44cf958b13a21edc2e2899088eb068403d426f80f609bc155c1a1132109be1ef80db074a00842fb802701d60f7c2fd86e70742258203dc07b04de2b7455e426f80f628740a68a9f13ea0f7c2fd80270bee0084155826f160211d47b8426f8f6e09bc7a0851713e50aae50e8a8b0282567458087b7055511d653d80eb0dce256a1edc9d71eaa29ca1e4c4b90b42144428c85c7121e494206ac6df092a576203dcac50fd227d41ef8acb1ec62d6479e83df13ea1fa45628acb1ec62d640cf807b0fd227d45628acb1ec6) (q (ReplayFast.packedGroup 6 0x12fc0de42bd8b02148438294ec82333f347e881bd052e0a6c7df85930b223f4c3d083c1001a0b9416c8fc11ed63eec1c4803d122621944358f03108e04644c4838d1e6624b493a855315e22564462931c82330a5c7df8fd3078200347e882e505b23eec7b581070f4213b408c814f29ea046c1d888c1118624149e792c51bb24bf4578876b05790cf62c98581031d0be6a1092c4837b3edc14d8fbf05f23f2c107875306b63f047e985910b020cf47e781bd1fa20edc37587ea876f3f4c39087d10dd63f320decfc11fa613b414d8fbf05f23f2c107875306a6003419e860b037a21bc481881d10d6211c4328f030b261644278852b0a421cc41db87210ece201c1c6862705ca0b642e98fc72b6a3dac7dd8389008236742638da6876f1cc47e78fd30f9a1f847e686a90dee177c3418fc90cb2195c215959a867b0be47e5820f0c163f0414d8fbf0ea60d4c00681bd10de240c40e886b108e21947818fd30c623d1432b83b70e620b9416c8f6b1f7600f419e84c7820e1c841c69275023624b46178500876f3f047df85930b2213b42c08fd1076e1c841c6873b1b463e3c1c443b79fa616442c087eb083213b4362870311f63f242128fc6867b1f343f0893d1f990be67e9829b1f7e0be47c981f70ea6090c77780330de23f3c144967d10e6219c0dd42f985363efc1168753041a3bbc0f083071f850a6e0dc82f91f2606cc7e084c71f6e0e9c10585230c860edc43588671152222c14d833d1ea60a2c7e78fc30bb609dc2dc45db89e213bc30c950e8b7300341de8fd2867b3f047db83a709da1ecc179833d029e09d44b143b7898e3edc10583b68a47131c7db820b1f820e9c7e5860b101e06f2263cfd3098e1be47e744c785f23e4c2c7852b0daa3f4c2dc84c7144a4c0c7e5862f04261c3c25580e701de148a263cfd3098e1c2c7e544c78a56163c36a84b31ea616e47e9870f1f92123c26345b99fa60be47c981f5045208ac7e586310a473bbc0198a4710de240c30586590e1e10b47e444c784261d4c1578b48897f1c147e9438388523572181c2291f510be60fc84ed097e21b441482f90c2e18543058fc71fa23f2cae98f1f1dde00e402a808100fe10640a8836d1ed50be678f84bf06063f1c020886b11523f0c0fc81b905f23f042918fd1098e0bcc1c184ed067e0cf43c6814f1f96258c13a870104f9131e0fc84bf10da21949b28f0310d60c0c7e380411f82148c27984f1106a131c7dd82d306c63f443a3838f07260e9c3e88fb71fa61c147e6452383f212fc43293651e0621b441a83031f8e01042638fbb0b26160416f818e87070e941d38fb7004a03e47a9886907063f3c377827c898f178406242f9897e0c0c7e3804110da20a441a8fc303f2074c1938eef00aa020477784271f9201040dc84ed05f203fc01280571ea60f6472142f984ea0be2181c86f120621b4414883503f206e42768f1f00720c0c2638eef00aa020420c83f508d2033a263c4ed2ba63f2c31b85232692163c2768581098d148e7e0859109da160421f83f529ae11fc7e88fcd04fa13363f587d10e410c0e023804b1dde3dac02a8302898f4cfc1fa44bf83f20edeb028f1e87070ad41208fcb0c1607e44348fcf0df23f4a1bbc5210a450c0e0fd803302a23b94980416d87c20e0c25f416b891e02e6b168877107a0372035c42d2bd500961db802500d602e407983b902da069c26685d102d505b61db802500d602e4079870f0aca05ae37c888682cb11cc82f4025804a01ac1db83b902ca05ac1cf8807030a16e20b5c3b708ba0ddc03584c70e0a12220b2cadf07720ddc07981a70ace05941cc8bc306a22ba20b2c3b901e6069c2b3899100d602e418183510f5e059438289a482cb061407983b708ba42e42e0816b02ca50e414a4165830a0edc1bb85da804b0ee41d0837700d603cc53c83b7150e29fc2e985d1033a2b241ce87050df21ffc47a859506f6575474d816d004a044c97581650e422d9497b8dc3282a328247ac06b030a1be4161837701e629e485c83b70b820ee414b80d115d6247c77684ab0176548c136858f180e3914154853d02261da418582eb0e622acc5d48b1d16ea1b746758cf319f6323c19a88f496eb03a445e83b1066a2d3a559cfdb15664bf40c98337067250545eb4ab396ea30c45598cda98635054b14833b1a912dd65f09415189105b685c816c9593200c0354a7f80d603cc1dc81a714fe201c2b38351024a051c1bb80f3159129fe0798a872d060ee4b2844a188e2418a1bbc3b901e6161c2c2858300d60edc38786f91d3602ec53f430387720e82035c3b900d60e820b2c1cf04f901ae1db806b09a605920b5c4ed2c05059618183b901e6069c03583b709421704185816b02ca16041bb4303877203cc0358b75034e051c1cf8185076e127c2e083030b3614845744b75876e01ac07983b90b0a134c0d3812506ed2a1e1dc839e94f3008401380e292e3150ca174861822631ca181c2c306050dde1dc8e45073d01ae1dc80f300d625c40d38e9f17520ee4079806b073e0e8453c8b2b077203cc4b881a70b62175429f85290a4e1484979806b17560ee4079839f030a0e840d385b1076e03448c38973282a427c0cb8137189a312497b948b10c2044c193837692e303cc1dc80b900d60e7c1d09339175206744b88cdd2c16338453cc2c3150d) (ReplayFast.packedGroup 6 0x7fc7d48f928023164c2c0818f007a3de40d881190272054c7df81df04f60af40de8fcf02a600f47bc8139008a00440d88125033e08c41138f531f260d9e1498b3c857b3efc0a9803d1ef2004408c8fb70a5a14847e58219067a0b9c15e8fd083bf04647db803d1ef21fbc3a982191f95054e09c8011007a3de42c9858103860d4c111823b031e3f2c7c98fbf007a3de4296852f0a420b9c16d8fd10f5e3eec190878d05ea365a09cc011074a00f47bc8139038616e47e141399dde04647db8011074a00f47bc852d0a42054c13d81391f7e085c19e82e71fa2077c7e582bd8f5e1e340cf8b4e83bf04647db821702323edc01e8f7903621ba40ef8fcf1f2612fc144889883e312fc14482011131077e27884ef0c86205a0a9c1191f6e00f47bc87530436080410b8fcb1f263efc30f8643068253ec0e8401182323edc7e0803d1ef2054c00881cd008a07243a9800d1dde086c10083a71f963e4c7df8fc3060e07c20a9c1191f6e3f0401e8f790362164c2c884ed03be0cf416d82e11f760e247df83a7001a070c15e82271dde085c5fa8d37168635340a983670342353c641859f149a51fa113c5930b1e13bc2798226857b3efc7dd81191f6e14b42978f9306420a6e0ff82f51a5508c60769624844f018c01580a301da030a0efc1250679046601e8f7903be070c09c803d1ef2077c1398fcd1f823c7c2c8858f0b02089c7e887eb0fa204645a880ff1f9212242388d64823300f47bc8fbf02323bbc0d88205043a3e4c7e586430c3e0af2113c03d1ef2164c2c0961e83bf00f47bc85930b02587c08c803d1ef21644276852b0b0214847e8833d044e07d410f8231046a3e4c7df8fcb0c0e1e340ef94c31252114423f8fc1099a3f320efcfcb0c6e3bbc02a803d1ef23f1c214865b12464d940ef82f505b63eea113c03d1ef201247e88eef0a5614b4290932105c207447e38fbf0c3e3f2c3d7844f0f1a08741c141bb8332015a08cc33d007a3de408c805f046603bc7f8411982723efc01e8f790466164429685810a420cf41738fd102323e0c3f785eb0c4a3f2c3d78fc10fd63f343c687d1037635d208cc03d1ef20cf41738fd1027201140d885930b22163c27784ed09e6160413980c31f821fac7e6802b0fa2018c08c8f931f9a3c7c7df803d1ef2163c296852f0b023f1c245847305b60c847dd82f51c8106ee103963d1f2504e601e8f7905c20cf208cd4c3125210fc244403d8b26164414d8fbf0272089c7e5803d1ed605bc02182d70712046411e8b4b076e3d4c7c981fd00b23fac432936526f20bcc7e183b3073500f601e82271f96182c09c829b1f7e05c408c823d01f202ac20c83bf1f2607f431b959703750efe09c80f905363efc0b8823d01560efc113852b0a420edc023844909be069a08cc119037209d2182c6371c250b660239698845b182c0fe86370cb1089e113822d1ed5089e113813909da574c7e3861700820a6c7df824302de02ac20c8447123a3f2443688d107c211bc78f423f82e202aa116c1130679089e0dc8119027203e413a41398b1e14ac2c085211dde089c1168fc905b204e430c861d1f9a120c7e3844b08da109c5d64139844e3bbc11f81fb1f26190c0d981391f6e0af638082798dea22e211fc2d9045a3f2477782791ea6014c295858f095a04e47db829b1f7e089c11f82bd006606ec5a48b4d10da12ec54d42d9823204e41578fb684f304e47db80f31dde089c09c8fb7144a3e4c0fd8033037621bc40e886d11a208b47e485910b1e13c427784ed0a561c0437a8fcd1f9e12ac34f8611142e3e8478a89f71f8e11a4998422d844e04e43868fb6844f3f2c14d8fbf1dde00cc09c8fb70c1608540dd886d105221bc48182271f921c3c7e94227885a020402980551ea63e4c11393030c5e196209cceef00660a6c7df820d037621944379365120608b47e481391f9e12fc7c98fc30f163f2c30583c082733bbc1168fc9006608340dd8867111621bc481886d11d220a414d8fbf09ca09e47e5860b085a115c32c865d054637cc04080830a9a18dc31a86331ea604e47c988f72996253c4268909060a3a84ad09531258a1f4c7dd42799dde08b47e48033041a06ec436882909da18f413c85db0366005c7c980550102106421393fb1f8d09e614b8119037209e2116ceef052e10ac16c8fcb0de63bbc14b842b05b23f2c1168fce88573bbc1068297023206e413c842b0dfe3f2a215c11903723c7c13c86ed2bd63f3a16cc11903720b6413c42bd857a3bbc7db842b093908b6019820d0376219c445886526ca0a6c7df84bf1f2608b4321829f05164c0c7a944bf851259f224ec033041a06ec437890310da23a441485c30b1e139427685810a423f242ea84571f96127420c84271f8e18741f986fd0911127614d8fbf006608340dd886d105237cc0408f5300aa3e4c116944088af0834019860b085a37cc32c865d0982020404184c30c6218d4319855308ae04e428f88e309390af615e8eee8857174c7e942d989da10642148fc708fe23ea15ec033057a3f3430882d91f9608540dd886f12063f4c37c870f1f9e3f241e0c6312c690b662c085210e161c342ea41bd8c7a176a08cc2d91fa6046439881bd0b22160438287ea876f13bc27981b300c600ac2c9858f014603bc06142d982320b647e687210fa23f0208cc11905b3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f46b368e729f9f4a6c47d928a9f9b16a44254fcb977e0f645da4fc9a1f2470c4fa91ec93db05f44f647e598da1f927e3cc6317d23f160078c749f870e7c9414fc197f2257a7dfc20123552ec65d88de2877b0ef41da8fbe877b49541de924e9f7f0f0c9414387a5d60e1a7ddc96f114225727dcc80516cd3d962678f6511290f1e1568805078d3ede0e182a90491130e94e84c322e93ed63b7832d0f293eb633e87149bf70b0c6fd4f9789aa3e3a7c9c1c92a750e567b483949e4b1b2479243a9866e0ea21c3d55b070d3e461d692fb1d41269636489a49f1f24b47da48b98ff222e27c2c6051f411d1e1d2874694db004c536456d816215b27bcc2091fc12946b268a508c4f00cc313463588e618d2397c7c70e5d391e0768a3083d701a40f549798c16391a2c4c01b12f105ce267817288cf162423340f781ee50e2201c55308051cf606c873c854b0d4c152483f841220fa7b8c77d268d124e2a984929ed701cc8d149078c62241a7b3c7831ec92bce57984509ecb14dc3c0949a9ec704ec0ae4f6184fe09d435b826a9eab0cd46b14cef8dc60974677493f8b821e0cb5048e981da1d221c5c38b127e19bc4744bc387a60f545e14f538296078c1904f51a9a259da7a2c07b09aa24b2720ce410a1d3cf63fc8fb89bb71b7c6ed95d887931b7c1e495009e671dfc1a387ae9e3f0cd41d448db89a62f1a2d6c5ad11b53c561a194c89dfb0f64945459986864e1a14ec5870b320a726f2cde505d5221e16193bd063658ac443825d0bfa400277cc25d04b6180401587832c7d3bc61b882850fe53bbe2b294349dcb04a40e682e89d9712f4a2b4ec9a7ce585a3bdc77d0ef6205a763c7f90eae10d416186bf282d29be1548a6e9d8b1974ac780828f5314a429d87a89d570cd49e54e898cea158c77f4e43869e53aa2bbc6df077615dcaec4e41851627724dec77f137938fe6eb832096eb0cac5ba4e078d7a121c24483e9294d37ee0e18f131bcb51341744dd78a7a07be2fe81ee9b873bf49624db18312051c161811f064200acb1e825b0c96162c1c448f38296301c0c4961a89ff23cc27f4d7783ca091a35ec6cf0d7935d65bc8299169d354632f8c72849745849ee9202803f114c3a94017803e06cc00b81b10496091c15980a49a2710b44f74673868e4efc3f486730c0133ee3e686db1311236e26d956090af215c46d4cef88c61a7a630c731210129be33b8a6e989b16542cb83848fcf160c2ca87e6878b0f1491783b925050f161de83c48e870e343a14c3386a21dfc7444c3198da122a617c5850b2a12121e2c3c5244d07860f0849895e3425c5784bff8c3e18a43d746c589ba1b125e1c4b300f52266a8887aa8d8b1b143fc93af0e364fcc22f8898927f093449f824896eb15341d6938f0ade5a22571c17d291a4f12570c19f00ad1f4e6778bc31c7e2dd47638ae315c21f4c76594bb027a3b223e9cbc31c7e0b145ba8ec715c62b8404d960b02ee3b2470386cb00ae3b1426a87d32a62242428789dd01a21b547da84af025a160c0c747d38a9215347558c610cea02743e94bc396ea3b1c1a481bb18c12dd60d080568e871edca3285a30a9a4e2ca988bef1212242c3b88775273e4dac3f9884b0c1a1a043a14aeba72e0caca3c4ae981820de2564c3170632105a559c30f061a105a54dc6e52d492a1e14c922e94ff12f4ae74453a1f2470c10a9294872b0e54229894c949b11c453a4a338a9a46ba50bc587071127be02a86372b2125c629285270c992566905828b22b924f63e283888e930f543a441f98b06161c06141e192b224f40f081f9244a07dc8f241f983f23f7a4acd1b92366085c0ff90b303c246aa4a7c93d237246cc10b90b2927b24f4876820b21a924f610894f6907b20f4447492d87a60f54255807a92470b249b348f58d321b9a478c4ab2856548c25648e98cca18022d2c5a512e1238e38b863d0e351d261e9874900f5234e09b948491731d5caa348a9850e473a3a4c4d5095919ae2b395690e9219ac74448998cc21d22443c52f0a5a0c7a435c5eb288d21a68cb8056908f17f4b1e48138ed625ba203c145080d1cbe165872e901f203c10882172361203e911820d236d1f86796884905f91f4e2b28d7a8f674e7c9e794a88ed74ff44eb811314651d1e31993110e8d115e22b8dd71b2d1d1e19a832918651ad62de92da8d531d84a3a89388d2f16ac84a905c8d07154446b93fd296e10c232dc05f094603c407246358c1e00ec1f040e581760392319c63317ea4c445ff46338c6634ac1998d508c670cac9888d3280ff01fc409963a8c4f182c10a92c08193032441893250d2d1786344828f04ad176e2ac83f88ba716cca4c45b98f6e2142291cfe52ae215042a38c748a0306c43158929248e1802277c07d2909133600a80a6898f0a4c8f644c3a99647b2113c7bf075a4e444f788c282cb089c0b29068898318449ca86aa894318749f0449d85160a7a241d375053d10ae215906e88af0ce46eb8c02885741dc3c6902487831a0423986aa877f02c435a43b3836a13c427783b2876f1f4483943b38d26514a182c20306090e6e11094928707080c4788304857b1814355422788de12820efc2232c79054e3e88efa82730a14b114119850a1a2498d8256807b234c41b80ce802300f47bc85930b02589c0a9813902323edc7df82bd0022) (q (ReplayFast.packedGroup 6 0x470c0fe856c877b10941de44c384224a6c2619295175a1094945804729b602ac1548b5c898708441afc6f52b8e4a74945803b0c1e0ad6067933b1f41007e89e90f9056a4a6c380870704564a54948842d06be0abc159801f077b11bc1dcc60926590d7e87c870725221c0494a842d0dde4a745d6846f25164d2c8e184532bd50ad687c82b525221c3437d835f2539007e945934b003d0eae30284731b5d0d7e94a86310c0a43e400b835f25164d2c8e1845308ea4c9caf5886f2b4a240c48493c70cad0d7e34086310c0a00bc23984291b1a2b1c4688901126e24ac35386590caa1db42d1821d0e66547a15ac471056a2eb41578db6856b11c4017842d084e4a5494586f526964a748e186810c223922115c0b30162224c906421188e211bc94d94e92515053623884732522047621f928a80d74a7432d917480b7054408e4017802e068400b819d00b616c49e680ab21f201ac0a6922f04221d4a0a6c1a3056901ae00b819d00b616c40a693cd015643e40c2806b245e084411582752c3e4d2c2d5928b280a2d1c1ec8b44845716c49e6819d015643e410881a3168608ac9414211a09a413c1068201042e086c8e191ed24aa4a5479886430c3e0c34187867d0abe375a035c19d0b624f3405590f904221c1c377870104e64a4494e9295227a470c229806a842306742d893cd015606141b1929b06be0eac90683b921f2470c22981fb042247b492a8f310f164ef21d5d29b21f209b48e184530c221c341d5929115ba21ec945435fa53606742d893cd015643e41b1835f241a09f41dcd34b227a239c945435fa53616c49e6818504da470c89e818f0c2211d4436886f11a220741af92951b1a4a2c1ce93e486bf4a6c38686f507562b747d0929c80b7005c02d814c816b4d2c945405b86be16c4826904f016a016c94140b586be02d4917920d16a6130c5918b5d151e56121afc0b5098e48bc2d893cd03ea068c1af84d307724bcc47d928b077a09c48e186170082292a263c0b5250608ac1dec1c304e908ae36d85b1279a0674826904f15d2134c89e92f325223a7c27f8057165e2efc58a8ed5178102d694182a90b620d8c826904f004a016c8ba920d016a4a6c38386ef2522175494e8525091e0a442588b72816b02d40fa8b5327660a3443f91ed264a08ac10f8229252a470c87c86052be90ee60e1827e875718741d4d095031d078e17981f500a2052c0f1841323da01c41208233252a250c8e1435f81ce3bf48ba4017829a131c1de92831fa60ea44c883ab297a2d9c1a78e430cee0d7c00b85290ab2539494585170cee0d3c161874d064207941dc45179b7637141ec8dd287730acc15381c3102e23a412743ab87561ec4917918b0a2e44f41a39255274a066477883b90b3235cc6ad87b71bb614246b384ff09aa4a423d8d04d209e0abc1a39255274a06641dc8599137616dc2ac805b0f621bd49c083171bad26ee07f929109fe44f22cccd61066a318a27fc47108de3f3a1dccd23066a30821d5cd4f068e4e947428199189e01f487c850919320ee21d4cfd307524a0c1de89bb078a0eac159922f150e06646118b3b1d9a376428b82c30b324074b2a8ee10e62044c76d85230b5213fa543c327060e47b414494e707590eae1e289bb1ae22a1c6b889bb052e0eac92a8335066e31d21d5c9bb064e0c1c1d591ed117a03a41a28c2320b2513c36e82931c2931d60cc8c7487534a0c1de8cf1196a33747e983a91b5233fa1d4c76d0752323465185171a0216a478a935287531db414c8337075248bc92a88bd060e4e7c8f6908b24260a3c6808293241a36d4449d5f122e9131e0a6819f077b413482783bd034e4a0c59a83a1028e3f847ef43bd877a0e5c94143bd877a4a0a1e2ce09001e38521dec3c5166a066c91783b51fbe0ef433b94eb2aee1cc426384c3241a224c8ba80e71c8e56b405d824f176309c40af48938516036c94e89c5178a1b9437193be898f378ca12895f29f22ec44498e16877b417c33a8563077a45d485c80e70462554a1e2c297209a413c1e281a7250600948ba8fd3028e2cd47fb8fdf174e26442b3944f06be375c2634ff7966a0f140d392831fa6051c826904f1c12003c70a8fe193220d442b3835f058638fa7e9c3a125050ef69179283209a413c1cb83bd03da47b414381ff1a450f1614b83c49fa34d949ab4fc99ff647b27e2c28923d93f0e8fc9294829b05347e14b3b826e0ce459d4fb996de01f459e4efd96562db406d8ba29de31dfc1a39255274a085c0ff820b1f9136a665a8ca3055e48bc14c8c8d297a0d3c5b394eb19d21564a728efc9ae35a2c6b849bb9d1e003c75143b99d1e3fdc742414d829a3bc21a5c5091ce505367e981a30f0e4a0c1d19539069649540cd819f078a0ee481c81f51c863ee433b87310ab24a54b33928b177a3f440be8609079626ec5fc87bf035e23ac7e293c522fa216c43187710eea22b44ba8da9029a0dc27e2cc5b0b4a31ba778c1a32c123f140be819b078a308c7f093c51c2a216c43187bf115a25d4778505f815643e458d8bb300fa2d3281cc0ab21f2085c5a64efd9dfa33e280bd5cd16393fde77e8e9c9f8b39ac0078e7898473f146314c1b9836003c6114fe59e3a47b27f0d4151cd6559463144c385020a0c14284c2817f1a4c63680bf04d53f7e5e88fdba82a2ef27e9c1a32c11) (ReplayFast.packedGroup 6 0x1c6c315950b241a04c422bc0b30d0e4644355803726790d7e94a929b252244f48e1845723da1c6c826904f06be45d4077822926063da4b1281470bf9115e0fe822d2b2a2cca1afc0390c0a15b415a81fd1fca4a7205ad29b002e4a2c1e8801f083244f487c802f016a06c4026862b29861f0422b922f08ea45d41af9291087a4a5410d860513de13fa1afd0f9227a007c00b928b253602d41af94c288af005c945913d003e02d4315804d0f82530c0d890f907a21064826904f08ae4a4421e92950c0a11d48ba86fb253a138c906883f09ff47b403481312665138e13680bb1a1511d600b928b298644f4017805b26f9115e00b928b227a007c05a94c321f20d7e0178471019e016e418884509ea243c098925500b6464205ad0f9005e10648e180b5245e083423a821190da20d44148f17018902d68e18419016a4a4421e929508a61becaf5929c816b470c30890f9005e11c415a80cf253a20c499292c10dea114a00bc01f016a1064108835f227a48bc263929b09c6111c94a8609096a00ec1e5801708ae48340d680b3265a1684376929d0d1218c409c887f124e4cac48d8f390caa0f8c3b882190e6a547a22bc4470872189402281b10d2609c436984cf0dda07446d98f3d00f6028411b86a924aa52cc22b896289c748bc89e929108de00ec25080cf0bb218244169295268a4da411f920c898f106401e435f842202d41af929b09871894259c2731f050d7e10880b5003e106489e814d06bd0ef605883bc86bf18d446889370c1e4cb47d080b301624a74906917504da50aa108c0b5227a007c20c91c30c2e084494d835f245e12849488447252a25e4107886f120612ca250c03b08de541c067435fa27a007c108929b0456470c30b8419265a11bc38392908423470c30b803b083253bc31a40b5a27a007c20c80b5245e43e401e929b042200ec1af84a1252a086c30484c310624df40629175000a02cc040920d105609c4a1589031e724a72261c21b124e12ce79c86ed2539128689e801f016a48bc20c90f904220d7c01e86ff25350d7e20c803d253618940d8803b07ae4a44226846f019e20c4416932b268a0f842ec8613253e08fc906869304e21b4c3318a530ec108fe059947b04ae47b41418643044a4c0c8ba403d807600f2108d13d245e00ec8e1820d035237b443680052c8d02d600f80b50e0e0f5c380844c816b44f401d801f08324a6c01ec473007a18d2032d175004a4a0a00fd13d003e48bc03280b525164d2c64c80472b8e470c8199295007225e4436883526fa08fc8ba929101e252ba05ac065003e48bc89e80b506be011410892910dfe1bb494a929d094220b441a9345111e12cc8ba805f0986131607880a6898707d41118fc5053d12ce31283130516483414f827103ea0742250c631008a00ec9be917500be03c405381f5044647b414480c52bba0a7a108c03b042208fc418882d26564d1425092950c1210941f044a18dd24da494e849fa41a02cc09c435f816a44f401d8065003e48bc00b85c3209a413c8e18617056221b4437883512064df411f9175252203c437f86ed09c64a5494e849f041e3ce406795ed07b2483402b92e1250616dc1bc42b1a386185c01d891c847f084406740b5a27a019400f80b5252208fc07d929b0c1e48bc01d80170b86138c158917526fa20dc40e83c1253a1bcc372929503be3f22158c04500be56b411d80a6847f02d4948913d003e019413f80fb253611cc5ae41e384463c6205ad13d253611cc307801f245e00ec0328017209a413c15a80cf253a20c44169325265620e431a84bb084a4a5431e80b503c6011411d819913ea02a48f6805100be45d4058828701b9078e91791c3035207d40fb963d23d902d625a8a512ade26bc5dc827f008a08ec30f80ab0cfa029c2b38f71179d019600f922f227a43e40178065016a4a440f1928b2696470c10680f522ea595c11f41e3816a4a4487c801f245e44f4158929b0dfe1bb494a81e325390ac6948802f0c1e11cc0678831106e4cac40e8d6f07824a54379929c816b019489e90f9005e007c9178017033e066405a928b2696470c106823f10da20d441480cf018a12f40028ffe847f58148e140b5a45e109c2378e7f19c6315409e84c51d5e38cc05a92950436232ca8140b58cee3bc46aa4065803e48bc89e90f9002e41348278065016a4a4437f86ed252a4a7410d95ed241a078c94588fb0c4616dc84a831d031e061405f41e3843657b490686930852182479c89251256219c41489792006470c8ba8271128902d689e904d209e2d64945934b11f6188c2db90952ade391418e80bf04e9019689e90f9005e007c91780170b864134827929b00ca4a4427180b525164d2c8e1827f041a11d4436883526fa03148ba80af016656b4906943b094102d687c802f07ae11cc3078bad019e47e441b9295103a1bcc1e0929c80cb44f494d84712ade2eb413f84270169007e89e801f00ca1c04383822b252a4a44a7483bd2515019600f913d002e170c94d835f252203f438686fb09c64a5494e868100ca470c11f928b008e536c7f380ab295e52c415482b1047a078c006925529d6115a032c233008a02ac053806500be12cc2c1859702d2063a11fd13d2336084c0fa823f24a90d7e94d84b50422130c077917501620d7c94a87111e3a47b41de928b2696))) (q (ReplayFast.packedGroup 6 0x2cc01780cc81cb039494e416fa27a047601c932881cb005c2348f8512664c948e1880b2279019694d929d00d6005c23480650c3e08d489e80e521f2542c90680b31f5247b411785e081cb01ac89e929d002e11a401780e5046a187c340891104da47b40e88753264206ac31c8049040a4a2c8c892550796183c17182d5253e492c1f2871f29e5019694d929d00d6005c23491c3227a00e403280e5a41a02cc066882d268a0c4c0ed9175144a4e02032d1c3002e01ac94e929b00ca43e489e8039048211a418191ed01ca45d405885c7019a4a4441880fd088e4c940558b33174a05bc489919081cb03bc5184065a386184494e913d00ca03948f6406580d607ecafa886526ca58b403240e5a38601ac51283bf22e901ae917811d252a08fc072806b041a005c234913d04c6483428b80b3019620d4447829f04060864134c39b23d9098e312804504e250ac0e8917504463f2211fd1c3245e047494a801708d20a8a08ec0e50dd201aa072c11d253a039438c806b041a48bc00b846926d24834344913d047e02cc117c36f11050396917801708d2470c15e91c3245e4a74072917504c64dc48f640e5a45e4a7400b846901ca47b40fb8289227a00e424180ce81cb0394106420f9e4258b208ec06b023a083400b913d08fe4a2c01d922f08d2083c94e86f3252a08bc90680b3019a20c443a81e323da0c148ba80f1287108be106811d041e4a74379929500d618940228017227a11fc945803b245e09c432d81d122ea088c9be838323d9083e035811d0c4a08340228017227a11fc945803b090211ec9178469209a413c08c920d0d2609c40e881f5044647b4941828906f209a405795e2823302cc08c411d80d6005c89e847f251600ec1068469056221b441a937d019a45d40598e4724190396117944080d70834917801708d24a6c035830f252a181408e913d056a4a740f191ed040618dc7fd820f22ea483402f80ed14fa039215ac6051f0a0ad449b800306df20d4065411da5360c3c94a8605245e01ac106801708d2047494e81e323da080c31b820f241a196c7fd9174823b4a6c00b820d00d60c3c89e811d245e4a542348f85126e207441a889106de47b41018289053d0dbe022801708d2088c1b791750162032a08ec20d098e0472187c06b0362083400b861f0fde08ec13d830f0c7a1bcc34c848707a2574c9c186010e961d7c2ac93e705c21eb2187d29d0e2e4a6c917913d041a01ac11d8045002e11a4223830f23da18e41b791750162577c06581ff106e495440e82e31f42183494f436f80be1312187c44700c61374053406ba45e005c23491c300d60af694a82a3a27a00e49b78978841f1a1c140954b25d101ae94d806b23861844106801708d244f413f84870072574c06782b50b6620dc94e8489103a11843558687262e4832035d29b245e470c00b8469227a09fc01c806b23da098c94a820f12f257bc43686810d0e20d494e920d019a02bc98b406b807248bc308820d002e11a40fb878510ca21b44379345106a2074a82806a84c755b4106406ba6fa3e84035920c841b098c10690f9245e005c23482bd252244f401780cf106220b441a8927104e4d14447830f06de4a5410d842d0cba0a8c7ff847501060ce402a917524aa47b4110960686df098c00b820d21f20af489e802f08d2033c41693450dd20c3e89e922f253a127c94e929104e235ac8ba810106de123c5af42bd802e11a423f928b227a00d40678831265635bc37f929484c7083487c922f002e11a494d913d005e033c418882d106e20d449388752656209c9a2881d111e0af490682632522121c2eb8717061e4a54302821b2c690c3e89e802f002e11a40678837103a20b44188875104e4d1415e920d0bae4134827830f23da01541008e13010245d420c87fd2caa24a2187c1b10c560f4434c863d0c0201341128f311d1a301c1ed826b1bae07043d1872e857b1a1c11f82bd2529098e2348263253a413482786f3252a181410d8d6f0bae0a8c945865708f211f418791ed1c2645d44f59282861f0c3c8ba891906720e6e941839b24a90c3e323869909461b9a131cfa1097e3e14307860d23da4a54945929f0c860894026843d25861d74a6b425786f2098a106d0f9245e005c23491c30066083489e80cf2c6620c2108c033208e189a0a6c60f179902d601a86091be6563c79c405b860e4a0a00fc30f0a79005e89e801f0832005c94580b50c46016c16c95c7252a13fc108920d016612cc917814d2bca4a7428b829f111a2224493934504ae17642ef8658829b08640a6451785060a048ba91ed0446581a27fd1c3002e4a2c02d95c7252a182c89e8039003e02d416c85b7008e188c1e88419209e13fc917820f12f257ac436886f253a20d4481868f26fa0314116865922ea02bc05991ed0c5e017c233920d03664364973940c89ff182c89e80390456031441893252582084c0fe925523da018c50742118d2609c46d986d2829b243c92a405ba1f244f400b928b029a530c01780b500b6031405780b3176248320a6d13d21f200bc05a801f0832470c0a6922f041a08448e19605227911d6017937d104a37ca0a6c14d21f10d7e801958f0cb1053689e822b238600bc0628831264a189c3809294816b005c945801f083244f494d80b5088610fc02395c7029a4a54302835f2986) (q (ReplayFast.packedGroup 6 0x1e1ab8006802f15340c293d7022628d2003c007033e2e2cadf8909273e4022003c19f06a622940c28363064e0f0c0038b4f064e0d8c1a98185114a0f0c4438007827615341d2876f027a1004adf8909121a50b448293fd258e1e54ad0815d022600c49eb8017071e1f3c45a88b1112e21143d18f2d0236343c17e84eb000e041464381d70926100c6d68408914f100402b48a5833e2292443cb79110e2cda452c355163a04f458248998282500ca09489391f22294a09488782823eeca09487bab4e2e32437cb27001e2e0a3ddc7bb18f1219e37b8f292be622da432d661170d215e2a68137292a4e4a427c54d026e213c9c94849a77a096c8359661039a073c6038886907f569c6cb44cd803a1332414c4cf105120e616d8274905b011402182f090532014a9b867511311b6e1cb86da867f06dc0d88de480eb23fc3c488a700ea0cfa412d53317b9202e3ad82f08fc31524a99436d92520db4175479b836e516221dc79b08751f7607d84488d8b1b1c15784dd04d21b123d9c2ef207e0bb23d8c5ed039e1b0c7bb47a3912e21d43f047858e62503a31ec5a30c7916ae19a85aa8ec300bc9be405b8436016a3afc7c919dd1c1e1a38706819f088c067474b86a226f239ac1b51df119ce3bf86728a030f442804733841227ba335c7f90cd51c1e79e8ec68e0307ec50346fb8e5e1f743d740998aca0262379cd0528cd1b6e0a3939a8d63191c38c44998dfa1262356c8051f391aa62848be68d4f257c3d989668d1f1b542574687917a4f04074939f0ae215bc888467f8a12015a33ec5411f7919763ae85591e65196e3a694a48cab139c2d388d48c7b36fcadf4611a25618449224129967259245ea4099868a051c094809902e918e699888fb0e3518d619796728c4f0cbc03e88f92a6a057230bc13707b20cd403e84b78aa2215c25b461188e648fa2f9d5651cd917be3bf814706a20c822efd0231e96032a262c4c518f117668b485c724b9174e3df8370816f02dcaf245b3900631422d5c14f12760cbc717459997422ea22b6c7bf2d35145e2738a9689ff404c5f344c78be617d43e544c598ce003c5f643ed87da3d92261c4610b5912ce3bb94ad2825128ea1b941a893f50a47504483927618ca240d013199911f684c909103fa423a23dca3b1bf111d666c86df1959115e5da807d1639114e216842924c50fde80b8b0483df14e40f743e5883219f21e0c0e7261a02f4255423f847e0f02186c2711ad50a561ee8294803f0c3400f4211816208421e0d28d21e610a494243b98b7652fa1d5c01b2a250e6e2de8f6c870716ec476424b8c1e0a2c1e09361054102d605a824a86df0894223804529550c3e0228063019e4f6c05343038d5a176435842bd804a4a02158c06125e905be0b791d285473e0c3f786290f550a0e2ac8563125109a62c288cc84cb161ca6c42639be20754713425781ce50e4a4c42419f722c2a11fc23f250e10b4878423f884a109c87a423584ca32e2117c0b1075508ae9a585d3125103de31580f6841f16249ec826a841b1424a6141db8c8a1b9a01fd32b007d05be0b7915d050245520b7c2831151057e3fe869918da22ea08ec37f0e5a0b4a067c0450bdd032e60383208007032c00180ce81ef013428483f881df029c0558567179d039643a806a819b412481b84f91edd02d64ac8285050645ca035c2892c39019620c83f680b710a405a401780d6016c377805b00d6005c234929b019a4a54302913d00ca039407790f91e3a47b4103925501ee121c315950b05c2115c90640f780b61bec03540ef81ca019402d80cd252a082410e826881cb019400b806b00b64a6c06692950c0a11a407290f91e3a08cc02291ed0c6e1bec243862b2a164834343867f0d5645d449980ef00be249c9a480a681cb4a6c0669295227a181401780e523da03dc689929081ef033494a80e523da18dc00b806b00b64a6c89e802f00ca11a4826904f01ee45d405883ab018e4a2c418847908fa21d4989920d250609b41bc95b881ef01ac07b805a81cb005c035805b2536033494a913d005e01943028469043e581c4889175241a4df4343954b106d0196066929500b601ac8e1806508a607f47f240cd80b61bd40354065802e44f494d846900724dbc599405b80d6005c234929d00ca016c26190f901ca4a5406691ed041244f4115802f023a45d4af893811e4258ea08ec02f041d0336072929500d6019402d84c304e6005c234821f264244f494591f904560ee2064c05301b9016e8e1801708d2039494a860b0192483402d91ed03fa44f408e95832bd1016e0af90f9253a0334035801708d208a43a9821324aa44f408e882d268a0c4c8ba805b1ed1057e00b84690c4e05bc43640c981ca033403291c3252a005c234815f227a02bc01c80c882df20d40b740e580ca1c0403540cd80ca1b2400b4065a53a4a6c035801708d2019494a8f85125e24cc9a2932b01ca033487c81db23da083490685e1016644f2106c2332a1609b4314862b0ea64a7c945820707ca4954170919083b70114119904d209e2444031920d062645d407793032c4a029cadd81470aca17f2066c0e5253a005c2348f85126e20d4499932b124e24bc9b2806b209a413c6b7928b019a47b41048f79109258b4948938122ea11e423e826d04ae4a0a066c06b002e11a4488920d227a) (ReplayFast.packedGroup 6 0x1fe4606854d17f224242e684b52a320d5c2ce813d1baa297452d8757068e19c47bd87e7052913e6570800c89d706ec606449787fe12ec2a48137092e573a037c06f003d124e0da955a88b71cd449e44599ed6472435790a88803335c09e8e90878f34746c343c38fba113a1d5c5510c690e8e43582ea872f168c3db86a70fa90e466a8885a83c30784add894e86ab330c65a889319190cce63580db1841001e0cf8006855b3d4403d84d112590a964e28999130a015c1ab8390802b2e241568b34800f005421a81a3000d066ea3a86ba800f066c0038bd0848f12d4438400783362cdc00380151a0e16f45cd88011eb252d44d283548337066c00a8007048e001c00a813d1a0e0e8c152859f12c2015a152c3a30b422cba123cd07163657e459a4007800e091c59340078346091c59b8007048e0a9459a876b12de243434a82c18ade56ca152c839048f0a9412384ea854b0a9412384f8854b091c0cd82a503460ab69fb8b98854b068c58d83530aa60ccca9f93d8848f04f45c5819b027a0d2458e40758ade4fd200ac1a300ea005459c40179e0e301a00ac01500ea2cd200ac0170b46005403a82a52a72066c2848247160a15342e4890d11ae15345978b2d00ae2c845f784bd07b201f48c64017802a0ab4364827f04f616ec03a8017166e54e41cb80f718610a9603a8017166d091e00a9539055a001c33b86ad038655dc15282470e9a557400c81e5102d01d61608bd305820f0c5cc817d07561edc09b814f002a005c5e889c3137e0bcc00383a5078e2ef42d482ad100a54e45d98bf9278a4fe442688eb10c614543ba87710afa116c22c85090f62015c1f986b30b4a31cc1ec87310e7e044c08a92691c8601d40558492878f0b045bb83ab07862e64a8487b72bb2412c5e243c38582005c1cb8bd087571004160c01705822f541cb8b9d2a32167c33f42c18582168c284805707864e4c1cb8909273e03a400a87b72a322dac36587f30dba2e5415688052a721ec4145904b17220fcc65383aa872f00540038397078d0f0e1e180150c4e0b141cb86db030a4e6caa493bd1302052c1ee89b88c4f349c4be43c383365552160c5a305824e4c485865f0a9a005c00a8007139654645cd8397030a55141618131070a015c3e38dfb109237921d5d3c517250b0600b819b1639005e00b8bd3002e04f459c4017802e0d4c2d1813d074600541cb9545022604c44344017802e2cd400b819b05822c6c466886312ea461a160c015058a16ec0038397030a4ef416183dd04ba096c1c28c4d0f8e0ab455f96ad13a9005e2d1801705810e8ea5c8b28802f595400b85a3058352e43d140178a9654c4485865f27b2044cad88056802b068c00a8b8d002a2e2400a8017000e0e9445382ad100a0f1c1d1854d17de1dc41b185a30b9224249cf87b70fe603a45938b6927721b741458179052248bc9028375243e4d441604091822e0454408401590261eec00b8007055a14240a78015166a015c5a685470c4d005600383c7100a0ab4537867703860f0c79a8091002a09d41d5945f12a64072313cb771382271409d88f90c4e228c5d9909f10522ddc9688bc4902710043ddc7bb10262ce241cc19b1609209641c8e448f0b16943c294d29027005c28480570b3e150443d87bb802e19b628488a4814b086488d4015803a00540528ddc802f005c5e8819b002e1eec58e866d166d046e40993d6802f005c5c4801717a6046c00387b70ef9046e20080179196209408d813d1672001c09880171652506c4eb896e802f04c42d1813b066616dc00b887d0e6251c208dc54b0336046a465c13d164d229e0cd8b0c904b20945e88825171220945e988251196229a466d3c51731232e199876f00ae2cd439d9559001e53840898bbd11774f645cc48a788022096412819b17161eec452d3a300ad20960cd8523104a04f44528dab198922964538b38904b066c291876d104a2fbc61a48258336148c08dc11b027a209208dc11b17d9204e36482648f771eec68147e58fca09aa3e7c9ed27890b46975818900560e14168838687a70f4c1ea807b14f259ba087c2f1021e0baa3e1cb07169e2c84ab28b408efb204c34a43ef8e620bb21e1c77d0ac6255a1a0c0ab04623fc41f74007868216f4a5a88010f860ab400386c70786179a1abc5a10b3e1f4a1aac533177d0d4e7ed8b348683067c1a9834106ae2d421a0c357000e0d4c1aa834103461f3c5eb8c7f28c232323e7c7cf1a624fdc6a047cf8b465464694834917e50d5e0cf83570f9e2f543e78b390346221e09e8bd28f9f068c3e788bb0346066c443813d114922ee59b8bd11153168ca8c4887864e0d0444348a592d62c6a443cb27160a555c6e894910e62194c02b92bf0aae2cb23e7c00703462e645cd87a3827a2ca23cace79199e003c73544f983462f42275c1a3171111fe00981cd1ec10f0e1718f76876b48449264007876a0f0c00387c5030a545a1e1c00707864fb2204c47f081249bc7df44958a8a1252003c1a3000d124e88f910b09f2428223fc409216607dc8604409a1aa49bc8d9440388fe09fa003c19f0682001c1a98b4d0806001c5bb8bd311262e22201c0070803066c58d41d79a023b3c0078ee0820b35c464640078682001c082819f1719041608280070692067c59c4105800e041208dd55f18f104160cf8355163d)))) (q (q (ReplayFast.packedGroup 6 0x3460195a717b1003606a84cb09d60034113818716a909860e5880a844f15042cf85c9122a231448693fd12124e7ca1687770afa1fd20c3c26103ea089c06a84cb0a82167c2e4890d11ae24249cf80e9148629046c58c95027a01e4287883f259651fc6c887690a3215e40bd817906b6061c15681510566363c1a6c4bd29010ace27a9034855b132c4aa94d30e620fec6c741878a82167c2e4890d27fa242c46e895b10ae045c029880d102212f41ec8831030d098606a84cb0a82167c2e48915118a2424275800d0ea60cd41308b55192a143c09b8857076203442778073052e23bc6c74261866a15042cf85c9122a2314484942d027637241d882012909089e06a84cb0a82167c2e48909273e5464a338c9481ab132c2a0859f0b92242c9b58909273e13ac00685c3034e0354a8c87bf283628145018bd90fe6329436a8227069e098442c8677056613543908715071a561a113c4cb09d600342cf95190a821724484939f283632945018a050ea60cd4113838d29761c8206ac4cb0b8613ac0d380d5192e301409e8da7068e0b146bc84eb001a132c2a0859f0b92242428780d114721b5409b8a45122a2314485865f01d239041f883b11b420cd426a8d1129fe1d4c7c78d9d1b3e07243c24187818a11da06ac4cb0a82167c2e48909273e13ac2e181a701aa16741a682ad1472143c36a8186855b13441628a0307361b5415694c5025a160c722439b89a20e6c3f9434d899603542ce85410b3e1724484939f069a327c649826107761edc3b4876d0e4232941a3849a869b132c2e184eb034e03542ce82c30a82167c2e4890b0cbe13d409e8a3900f20f1c1a38de5298619d41a385630efe040c1e185390a560d3471f4261993e576464940d58996170c27581a704c22f6427580d5193e280c50282c3058a132c2a0859f0b92242c32f8909273e00341f786d509aa0e6c34a92df194a13bc1a387531f2637921cdc103030a1ed43db8eed0e42548c1cd852b11e10fbe26585410b3e1724484939f24261fcc65287b70a29035626585410b3e1724484939f11c203546494261858613ac26585c3027a01e40d382611822302c1a394d314120cfe08983ee84c3132c2a0859f0b922424275800d0a1e034451c86d505860b14485865f026e13bc3a9834304c20cfc6f283c703923e5a277c33509dd0986383872109961504161859f0b92242c32f83471bca0cfc48480e928fe05e40bd939f25961dc43ba8769121a4ff409b86b314721b5428780d117860b147a981c90056098433983f10dae03646bf8a3d147e1aba339c4cb1472360436c80d70d7509865e192d5204e149420882610ce51aee2658a5714aa3704357c7890e7e28222cec2c3058a132c2a0859f0b922454462890b0cbe242407484eb001a170c5278c09034e326c09e8a390a1e04dc6de86d501a20d1c6f2859d0ea607246be83f11f2e36e22cec335279635f2275c4f5074a5702265c4cb126a13ac2ce84cb03422d922cec4cb0d5e1aea231c4af0962118c29b8411277e1672357c55f0b62067440181a1279a1abc5b3875301562c24a368335068e43b2357cb0916aa26243db85b127ea50940bb884d031e044c5dd8b5a89d71abc19c84cb1312524427546bb9b32132a357cc1309971abc2658b628d5f06645b146ad85e21fbc79944cb99461b3460783a509961c843568da50d5e37640078afd1b8a1cc49ad46af874a132c39086ad0c763692356cc0f14c22994ab293f71bb252ec6ca463b8b7a5282265c00d1946303c52f8a630f6e132c0fa863b1b2a0cac4ec885115d60a1c02e8ab7052a14246ec463b8d5a132a31ac5090529132e3db8ca3001a303c3a98d17066a376485f8da50c76365428481a70c6a37348c584cb09aa252c2b18675081635ec36a80ed096118ee68b8dd9066a1edc09b89d9284a2bac42682010a1205742a3829480bb1edc2a384e70656276425990792816214402e863b022a045c0bd967b1c251ab65b18199033e328c607800d0d5e1c8435d8dd92ce21ab46d246bb96c61abc3908509052a067c0068199181e328c0fa86351b9a1d6435d80b71b491aee28484ca816f1edc2d384e702fa3dfca3b838d0f9e3b7c45680b70ba51abe35786351b991abe65186af1bb2003cb468dc48d5f298453294ba8d5b328c006800f1b8a16ec96c8e45181e044c338d059109a3ec231acca316a615ee06d86df0af615de42f886311ca25d42bb44cb96a604dc3db85c51b9a0b0c1a382c5052a1dfc0c284d5099604b4722831d0ce2160c776891711e214e419044cb852a18d42658dc48ce3391417485bb0392371431aca6114ca534426a8a9b1f1e1b5437189dd277e23ac44f82ed10c236ea2b6c56d2835189e1ab95188b3b0d6c37d457d8a9a54cc09d832b16ea3724a3383b102ba0e4c45984be8aa75764966857a89d713ac14a44f9a30e2bf44b7873127fa29a482e44eb833a06840d18b2316120034807873115f90a5602b82950342374a14acca1052a364c1a484ea852b04f46ea829509f21456383872089f313e42a98c0d0a9a54c44848a5b0a1e277406886d5058a14543a98d830d96015c6e584d505663e3c04a81008a2b245446283350a29154e14a813d1baa1dfc2b3814706a20b0c09293550642508c174875b04463bd228ad3cb1b050a560dd8da3027a375460689b70e42) (q (ReplayFast.packedGroup 6 0x32049c09300191b4e772800c8da337ec00646cfa93a00322cec59d001915f62be800c8af315e4006453f8a7e003228ac515001916b62d6800c89a3134400646cd9eb60032153c2a700191b2e368800c886b10d400646c9acb60032363c961001916be2d7800c8d8b40ec00646c39e26003235ed57d00191aee985800c84e709cc00641c5838a00320e6c1cd001909c6138800c84db09b4006425d84ba003212fc25f0019070e0e1800c8d6f1adc00642af855e0032154c2a9001909fe13f800c8d671b3c00641c7838e003234bc6c30019073e0e7800c84eb09d4006425b84b600320cdc19b001919ce3aa95d7216a1a5a0dbc1b7036204941ae82e880bb04dc3db8547065650944ec8aeb00ba213433946afa03a003205bc38d1a120cd405b46ad9daa13e402b43d3a8861d5c1e989388ce708040ae466b9336003231ac105191e0d5ca8c8d428c030b0c175456d8a4a14e429b8e3e88c705f42b640198032118a0cdc0190335124e00c84928bff006470340178032005a22dc01908b50b4600c82d08bf7006443245f780321b122efc0190bbd0fb600c83ec870700641c140cb8032032a2f8c0191d910e1e00c83868b6b00647b3438b80320e2a2cec0190e6915f600c8db08af300643bd453f80321af228ac01911e5143600c866a89d700649f343db80320f6a268c019102d132e00c946a899300643f144a98032534224dc019297510d600c952a880b00644fb43fb803250321f7c0192d550b3e00c82ce87ab00646034189803206221e9c01928e90f4600c87ec878f00649df4133803204ca1e1c01926650eee00c92e687370064975435980324bb217fc0190c0100ae00c802a85ef0b6c1c042d3916e1c52159ccf9001e3b6a156c5fd064109de2b387ae83df07bc22841d58d8e00320e8d64d0019069613b800c833f23049fe88bd273e03a4a3f944928a10376a96890902f603a4043c0dd2d0d01ee00c81b529f9009e2a68137065600861ac815c803301ec003802107a23d7c0d2802100322be40134019855a021c010801915da067a013cf450daa0ab4043802115da067c09e8a13158a12f401341a595da069a043c08700f62c0c01083d11f4616dc576853f15f6168c0988f4f0e62001c561953112164dac9dd8e45154501ee28680218042068401081d500f500a6364800c804f021c57380d3142900860e881a505660064159960b03a1006600c8029004e008409e8a20856707440438af71396021c7a286d51472287a156c07b0557412c00641d1938a3e340cf41a580f606940e881d589a612a20e8ca6b010e074450f8a19141a528c50e41d1834a07444e281a514d62ac44cf41d1896a12a20d2cf8d14d6021c0d08199033e148c1ab85c912120694551813d141906969cf808717f2506c50f419f810e16d457d408780f62a1404382d303a9021e04381d1033e27cc0d28abc833f0754043807b03a213542e083d11f1a067c7a08f5f034a0e845568ab5097a4a820cfc1d1010e067c4ef41d5810e0744565819f1555021e0e88f450daa2b2c1e8808715ae284c1598a3913c63d7c569408785a60e940e8808705563d1436a8f8d03a90aae1d282d300f6074404385491e8a1b542e08a01097a27a4aba89d30eee3d0450541d587a2279450a8f5f14721f4a043c07b03a20aac7a286d509aa17041e88029004e17dc01089f3143a3d047af8f8d05ee2a2c15681f307422bd457281410fee139c1ec854312e647bc950881503aa108404390fa85a707443a480d11e8a1b542a882d3143a1b7443189750fe60bde3db87bf160229ac54f42d383a23d1436a80190052009c01082b31f1a285450085c912124e7c3f987b70f7e28845358a0c83a3074403d8a85138907460e889850567153435c8ee912e61fcc36a892d178612d40688a670b990a9621a800c83a307444c042a38f6e3b9a133c42521fd074603d85c11e8217fc01481d114d60b4c15941d1833a074455f83d11ebe01ec2e08f4105490746092835d07a201ec1ea81d10b76132424241d18bf617c436981d10bf6009c133827c83a317c42fd86d3003217c40e886770bf6009c13383d304f60a8c2b389492bf509ee13d800c85670d74092875705d90ab63bb8a8a800f001c006427d84fa003214ac54b15e256fa143c75b17fe0bc20eed3a92a6106ae96992c4830f06ac0d782f681bb014c08a8031285a139c09d8091103220ec44d80dd050e061c17f40dd90ee014ca1680dd052a23dc17f840503b90a5644d88770ee61de415f82f703bb08040ee418785ee1dcc15f40d58d0e0eb2006c0d5001a0a542658509161e2c8c06ac00d052a132c06a8509194a061cb058720830f035400682950a12329426596551b66325c64d94b91ee6168425d8c9d2d1a327a06ac4cb055a035439085a32a32061c1598da681ab0ab406a800d052a132c9d6813d1b4e54642d087631b8e0c7468642b389964fa426582b3033204f460842b3855a0354006829509964eb439085a32a32066460242ad801a595414a4187801a18d206ac00d02620a52006c0d5001a066426585410b3e1724485865f164604f4a8c8345024a2d941568b570eb60b0c0c38de4855b051c9aa8345024a369c2b386ad28c5061e1a282c3028e1dfca3183211dea07940ef40d5801a066426585410b3e2d54ad38b22801b132c2a0859f01aa) (ReplayFast.packedGroup 6 0x205c1b082e500562bcc179813100a201bc1fc860305a2090416b837f046a46921bfc37f03f6423488691190b8e445a0fdc1fb09f10dfe8fe90bb23fe1a0401984c0848309041bc84f91f02085485e82b520fd0de60fe89428483039c1b98235211e10b48a64235846a0a4c7c084f8846b090411a90ad0fa242c21b9d121234e0ad48d442d181ce0b4416b837308fa0854104914a86e71b046a3430ba29645448478209120d0b5e8ac909923021c048a742d1968a3bf422c8f810762123c45e8c571d6a416467242cf8b5a117c261802904fa09fc13582ab09b6068407394110df21c2c08d84870096163c0d18adf1fe611a42df80ab1fe2018c158841907d20b4416782d706c20c2c62642cf859e0baa168c72323110b3e13e826b06ea0b3c0e391b505a244cc93983bf22d90b4615c822d2b2a3faa15cd12523c20ad48f141c78c661d1c24181c684b33eac7d787d11f3d09162c8858f0fee0edc81e41c78b5616ca0afc441099a3e3a071c15f09a602ec0e38c6d034242e4b3584a70556038c2ae9655203d038e2d881c718da134c0af80bb1c8a09640d08ac12cd616542d782ab08ce1a742cb8a85074a06d4071871704e20ae43628f0d04890ae61d2819d081213e2071c1a101c6019c85c966b094e0aac233858f150a0e9426985bf0ba220cc15c83a1127e16d43c084d10bca09fa15cc1a10b2a165c0ce8c4d0e560e741c582b884b3057c26980bb0b62071c63681a1217259ac1558a85033a0aa40128c4d04b2175438590a3073a0ae61d2881307ea0b0c1b94259950a0e94269819d02be02ec15481c718da0094626881303422b0485c966b055615742aa848d07ea0dca0e3c5bf09a6057c05d85b105562a140ce81c705a21ff415c818503420de4271930d05521be42cd818f2cd642e497993090baa0dfc1fa87ef04b20b941b9c7470ee50b460d092f08573134c0af85b1036a1a643fe818507de08ae34b8494838f134caea85b1036a148429584f10baa525c25584d105fe1be424a415f8572104c29284d3036a16c42ea815f0df2071a0afc4d3057214942d885d5082606d40af86eb038f12bc2cb84651032063a0afc2b90a4a134c2d885d50822104c0af83a5036a071c37884af08ca31b411581c50cde3e3c16882c5074108ae0af82b9038e16c420584d30a4a17543788a850822205413f41c789a614942d885d505560684542819d0822102c209852b0a6e14e41d285bf0e2a12940e38867015608ac0c283790b360dfc19283610a0e13e2115c19d0342102c05586990b6214ac29b8539074a16fcae4839f13a21cb411583250e8e0d843b941c78d32071c0e195c8838f06d40e283bb0b6216fc1fd81c704fd0ae60af84d325ba12b425885830daa1b9415c85d50df21bac1b941c5838a09fa1b9c4d30b06165c636819106e6163c0da83dd0ac21bbe0e1827e8ac306840ce85610ea21bbc45e939f24261fcc3db8d028ddf0e943774751874a277445e86efa79613e22b0c4d3033a16fc19387470586005c71f85b5092b073c13f4373833a06841b9900f0eca1d4424943738b860dca15cc5d105710dce24a8638857315842aa855d09a612b42c1819109621b542cb92dd02be0e942e181a105721bbc909896f120a0fdc02b833913ce20a41b98bc08ddf015c5df8bb507b24a941ee83f4892b2de41d28339092a0dcc7068ed50fa5125665c8495196518e660d8bda8573134c25692dd0b0606442b081a10b860fdc269815f25ba12b42588583032215742aa81a10daa165c15c82970dde0aa40c7811327ca2b7431c83391ea918e61d8894b033e1edc67a42b9874a0e842aa855d0b8618e415c8825166e20a602b84951671209602b8825001e12545e0482580ae20945df8bb51aea0f6418042b9867220941d382b92515209691f82b99f96015a0afc4d30ffe547415c85250dca33ec0af4819825a04840154817858a0d8240ac5e504e23eb2409c2c306c11b066428d5d20b62fda22ec45d0d820fba27ccb5116862c1c5908b4f09f2254457e480d824204b403d480588221994a594773a25a437c92c8b5924ad17963128772857312c425785252731096626981b504ba511462683ef0d2e18b413f870b0dea54bc2ea400ba68a3c0c15c82bb0016179412c480180aa208c25f47f7a0e241bc2cd47ef8a4e27e23f6c2c300191f9e16189cc8f97396c72c813d198d09de3bf8276869f20bc3b040eb869e35da011c023003a03aa396c72d0f951f8e10191a081531064054416d884a00ec304816c8fbb57dc9a1416d88de05b23e7c64d09a11ece214842521c5082e10590d2835311bc3d981a88943109430484a08f77411c96047b1901e1ec410a91ac8f67560c00147b18436203a3bdc7f916cd1de615987d28223044401547738c3e1c523b5c60908521cca3afd35d0a05167612886a104f50c7e3bf8347063e0b0c1bd865b0a2a167218fc2c3063e4ef412d83d48eb74b143e9474b873e1d2a3acc76d0a9640aa006d2ef0019124e249800c8bff17fc0064017802e003222dc45b00191d56557800c8ea7209400642d185a2003208dc11b001911fe23f800c8e9b56040064749ab860032201c403001917ee2fd800c8e6b1ecc00647218f62003220dc41b001917de2fb800c8987130c00646fb8ebe0032371cfb700190a7614e800c870f0e1c00646db9e4a))) (q (ReplayFast.packedGroup 6 0x4a920c9cf3d015506463bb851f2a3504a62d893cd0342067403785c3163e0fdc5898b05150a157c3bd8673162e2c3402b83ff0eee050428b951a815702dc0d0819d00de170c0558b1f07ee25f40cf40ab804a02dc094819d0b624f340d080ab00de2ce45978b2d164201f435f936307e626d402b4129832204a4012819d0b624f340d080ab016e01bc2e1819316a22d1c4c3800f169e067e2af83d0832702dc01285b1279a068419a8d17032651fc0bb828d07624d040cf428d804a06842d893cd016e345c0c993c50dba0cd409b85bf052e0a342a8807d28de3c44876884d10a62774a1288d90daa123c88a945b0b9e193c1018713218207545598b8c851b2ed45db94a11721064e19a813710ba4ff4a378bb5054a2eda0c8c025033a16c49e681a1016e01bc2698a8525e60644055805703262d3c5ea8fcb2cc6115c88541939a2e50545a34191804a134c979819d0b624f340d080ab016e01bc59c8b2f165a015c59096632cc904a60d08129178e2cc468b8b48825300942d881a1016e157c0948bc916622e14a5093f7172904a69e48bc881c7502c2ba84b2816f038c0d08a850f6e067403780b716e22cbc58a9541177102de01281a101c62a1407385b1279a1e1c168855f0f6e067403785bf0322376c5988b17136226cc2848057025202dc1ec805d22fe4a948338b95170a2b2457491f7051a485a0c8cb0b164a263c4c6850900ae01745b48b67068e2cf40558fb905ad04a647d94c327ca0fd41f9827d002639147a340e38f6e00942d893cd0342067403785c307ee038c3b686ad06722c945978b2d1bb6153c59888df00ad038e012819d034201bc2e183f70f6e16c49e683a505a22efc59b89c706fe134c07192f30baa015c29280b7059e525c5cd817706da3bb41ee88eb0b2a1f1c1fa85a507de12acaea873107161a5c0e786f50c59009640181a1004a038c2e181930322003c09487b700de06741bf419182521edc01280e30342200c0c9830b19ee06446ed8cb6861704a43db802501c606845988417164904a60d088030ffe04a40c94025874a0c540c28eed03420c542ca87c7004a0edc26995d506163464268827a86170edc2698595004a0c2c25743b78b86064c1db800f0f6a068440187ff00de2cc420b819d0b86003cb1c83be882f1db42e18193001e068440187ff00de1a5436f896f120a06741fb83391d42404c41443bf8eda170c31c8cb913ce3a848098cb2876f06743da81a1100601bc2e183b709a60dfa1dbc8030342170c03787b506fe0c540d080250f8e1f242ca81850b6257541df84af0dd606940d883b6877f575468c83b787de0e2e26881cf034900960ce82970f6a0684401806f0b86009434a8975118a0ec419c83f6804b1c3c3da819d0df21c140d08803062a01bc2e1802506fe0e042ca85b11d3629b416d827c804b1c3c0ce86f90b2a1ed40d0880300de170c01284af06ff0fdc5e38b372a822de218ac1a1033a064c3ff880300de0c545cd837f00de200c3ff8193033a0c545fc8f7f02fa257c456838b071a51dc7e685d3073b0a5c2ce438b8ffe200c5ea437f80de200c3ff8193033a2cdc18ac5c3001e1db418a84c517be16a41c6901909fe4d4a18ac5c3001e0ce418a943d16710c5619c85c3001e334c18a949109010ad615a827486f303041be43738b0a285a1b6c0e913ba1b74a3f86d501a205dc53984ae862b1db424f91868327067403783150fa61ffc401819319e633d45f28367867252420c9c06f062a1f4c3ff88030b860d9c0d0836d03260dcc2f984c486e73b549b6838d18750db65e08ed529220cb4616419383420b0c5e092f72922044c19386af03250d9e037880303422efa18ac7ff100601bc0ce85c3073a403c39881a1177e1db418a8afd07ed0c5667a8be519960ce41c68f9086171bac13d419185a216c426f8191166d0b460ce8bb5150a0b4459642d7866a43b2168c7b716262ebc09b85c516dd0b3e3db8edf28fe1b5442d84ab08aa021215cc4830e8e18cc2d58c50856b1c1413e406f833a01bc120c029046b0aa437741fb800e2ea20f7c6cd12521b220edc029090d01be037855d0aaa136c2e882ab0b5a00a408d845f090e012c9fd83f90e2217ac37341c78c861ac2037c1a315be136c2df81a128220aac2d680290986046c2c785950b2e117c243806f03620b6c17382e10262048440c892903f6074c07381ef1b120ac40ed86db04da0e241cf831b038e44b492f85d9211107ee26d8029090e01bc08d8131125206c4261881902420b8417385ad08be165c2ca858f055650440d18adf08d216fc0f78d8900c6018415881db0572071ca52850083df06c4385840504f6529413583a1191101be26d811b0052121c02585ad08be130c15594110342068c56f8ff308d209fc13e870b0df206d4073826b059e07bc0fd881706c201bc01582f300a2090411a91e7224e47a415a91ea8483448c8de91c1056a46fa11ac37906fe45ba0fdc27d036a068411a8241057207ec84990e721d2420c2e390e285730ae48ef42418096071c098812105862bcc1b64235846a0dcc8d241ef8b1e16fc0f681ef15920f546268315082d08d60e982350482423c8a9914d085a0c2a120c241215a41f485485c7215d090610484f8846b074cadb914f06ce4732037c1a101ce09f40da827f052e012c2c785bf064e) (q (ReplayFast.packedGroup 6 0x42e23684731e763cfc2238ee28213406c01e8f2a802303f419e82db05ce0b8420c81b10b2213c427285810f9a1fac26582710c5e00440d6814d202a3f6480d902d1ffa3cac1e586130e3e0d94059803b072622d445888972656251c48d934500160afc1f187410d1a1a2c1298109021613dc3b788fd050251520a6c591067a0b6c17385810fd606c427884cb03860b840a6852d0a5e0c8400381950cce08120cac0070a5a14843d78204829b164419e82e70b021fac13881b109e2132c024852b0a42190c0f840f181fa070c003833d05b60b9c17084ed0a5a14bc0a6832101e20044138904120ee3fbc81283a7113e373c10c821720de3ea478540f18a5a14bc19e82e105b6053419082f301fa070c1738049083206c41288273040e405481690251ffa1c7c1b280f1057606f498f902911020652139cff51fc63f747ea8fef0c260d940058f23119200ec1f0846f1ff21c0c7f44207867a0b6c128852d0a5e0b840a6832103860b9c0248419036214ac2908273208207c4128852d0a5e0c842c9858f09e606f432193030186177c10342738a5a0bcc0038049036213b429083a704f2404480582730f5e401c10c8dce84e70944296852f0642164c2c784f3037a190c80693030d12030c2ef827284f30e9c1b2800b269d053613c814d002109e607e81c3000e0cf416d82e104e241047f7902520160e9c13c829b1f5509e629585211e6256ec22740f18a561484227844901e2108a0a6c1b107fe0cf402482e105ce0b6c0e180fd029a094429585211e6207c2139cef31eae085c9914207a06e3cbc77d90451eba00ec0598217027239c46f941f1889e1124078842a829b001c2968521029a1ebc0f88205824a0ae20f8c52d0a421ebc2c8859304a20e2427690151fb240b48108ffd1f360d941018d3f1a8a1cec6a1414d84a209ec00381bd03e2111c0a68f2b1fb2406c8168ffd1f3640a405983cb0c261c7c34491db110a04e20a6c205029a081c1398f1a829b16442c9825107123f547ca8365029909ce2c8859304a20e241d382071f323e947d3836508de394a103c3a7050207fc68f42059fba40547978f9f208a07fcaf641f1840e07c47ee8f2f1f3e3bec1029044840f3cac7ec8f9b1dee40a4102c0b304021b820f8c00703e216442c9825107120d9410283a71f2a0532102cd371c323e5417a82171dd507c67ea8ef31f3240341d381f0829b34a470c8335024a309a07ec1cf03860cf416d82e705c20ffc20c81b10b261644296852f0b0209b4139801107121fac07e820706420534820902520163d0c7d5836505ea38746948165040a111c78542078c8609e20a6c207206e053479742078a5a14bc190820707ba1f4422b814d1e4e110478d4457a00a3e94220c36505ea388a1eed065029a3d22103cf2b029a406a07ec33d05ce16442c082730fd6164c16d826d071200440e182e107fe106407e820707b903f629585210892113c07e833d0857070c211c0631fe1081e29685210f5e081c211814d1e923c9c7958f3f082e0d943c68e7c884714b429783210a421ebc832901b200a3e9483087d105ea1e3472742078a5a14843d790372092405481e8f2f1f3e11cc3c682071ac50f7619e82e1204a0b6c8058fab05ea14b4297832105ce14ac290844f0f5e10ac837823307ba34ca210c3a7043234da20ec41708e641943e89036882f3cbc3e88f4881e3164c2c784f3011603c4202c0c300550536059814c87ff135c2c7858109090fde6378be7027a31c210ec21d1f110cee6438be5067633ca1f6c42d0f66498a1eed025040e3eaa1e9d253040e47a21dfc5250a5201c21dbd29321ee087492943ab8e1a1bfc13f438b86a2066a049c73101250e1e2a692d30d09066e2b385bd0ff21434ab485ed0bf2066a1b6d4990f1e1172060c0c10d2206921a0c33528dd05ce0b984ed0aae225449f878107da101477f41278976049caec423180e60cd41d888bd1182230c9cf93fd279e055408982310a2614743f8908b0ade172405583412d0634021a0c7bf199d08c6039833502aa044c0fa885502ba51bc28887f5211602ac2a68547029e0e1c36a823106da1b7c7088e17275a3852118d3ff1a22160c02f80ed04620d040238e891db50e1e75f8ec1275a3ae21bfc3a5034d0db67698ed9275a3b5a1a1c5491d950c56157847e861f14c42b6430bab920692075c66901d50c0601a876a85af04ec1d54041808256aa168c6b70df509861ad8260859f1d5c3fc85e711721e6c1e9428d868a15f20f2c3430da1067e0f2830e832759841c340e391f6530c13f405d8a8e038c1958899079a06bc02e419181b61b7c2a941298dca2012055c0ab016e00942d893cd034201bc2e1812903262f0459c8bb7001e04dc2a88bd5150a2a3c5e48b8d07fe06442ba857327e9064e01280ab0b624f340d0806f0b86064c5968bad001e3cf45da4193804a06840c9936300ad064e0c98025016e02ac09485b1279a0684037819f051a0f647e58afd2aca1cc49f78b92851b00940d080b7015604a40c984e70b624f3403784f52cc6067c14685c325160b3c19c830110dd0b3e5c5834324d20e9c154923e851b04dc2a880250656546c0c8890527fa0ffc0ae841d084610847da88db2561067e01285b1279a01bc27a9663032602dc055812903420e945978b3707b20ce493483430742) (ReplayFast.packedGroup 6 0x16e1809289045a43dc218929b25261c3c37b922b252e016c07a917085030c04944822d21ee00c40349171050210c494d92930e1e1bdc211922a850308b4018806905010c061168031054e0c0421792930882510408043018836138494d934b060110be3278031054e10bc8b89607055e1c52217c22d01a20a061578100845b03e407d822d0062018c1538f870e2908b60188063054e22da018c41b23d200c487b822d2512571c15792932456080c31b95df085d08b68f4803121ee08b407c9293006243dc915842f0406182431b803121ee0c1443c89030cb2109407d928e845b08b421891e908360abc915913b01034a3c1eb846f00764a6c378929701ca07fc92982e301023d3c3e940e58512578c14f800501ca2232040c2e305c22bbc94c403180620804104922b006711049494031883600c4040841900664a249a58281252610b4947842ba5360c06387827e8503106c9a5822da5361c2c13f40338602109c9498431251d00c601a803300624a248df918f0262530a040c055010220ac481842b252608b43998281237e181c94c82e305ba3df2215c42b08831c2c94d442ba456200421544318e124a6a217c0ed22e110ae94b86f12535108e02d929688371b24366841b0386108c215929302ca574a215c423055e48ac26e864f0e2a03b48b88ffb1e3247a2211c2af245644ec00384dd251e4a6c87b9515005e107421192930e2a10b4b0391e905020bcc1d09280884710743789441252e47a41448fd1097d1076100821b23d251049494417a5ae015a200c3a7219d0ffe34982fe87c7332473393e9187108161028b4687c306d42558f8f082601ea146c7b10519093e154824e87bb439c870847321050f3e01c87ba879b0d1c1e382c705d50dfe57f8f7507610d9629394dc86b31cbc17f434fa1ca109c93242bf857e4712133c26721fa4a8421492a684cf099c87d842d2545099e2138266868748d42129230864b314c6708e3106923a92191cbf51906353c1a48d2a860706141ac41f183e23a9217ac25f05fd0afe8f881f724690aee69b8bf51aa626dc641429b94ea11bc5269266851b43947f690a684e709cc181427786a209da140c0551046543203ac9950ae201d213cc60f08e61aac139d33b0005098e7e38c65027a2f9212cc5bb0915094e1318d48848f0f54192420784ea02fc13f41a5836206d40d241ad848e015c2848ba9040e06b2123c245174e15042cf824716fe569c5954247848a069c1228ba70b3e094c1238b8e84a704940a68252848b09645428ba30cfe09cc0ce824484e72eac3db8b2b03222db212cc19d035b2ea405b8b2b0f0e06b49f48ba684a72ea4103c19d040d091e5d39519165509161228b8f048e2cac9fb949f16fd091e5d3859f048a2e3c05b854713421bcc24d8b7e848b1fec0d34207974e04f45954205968a12f45a641f1827a33820dec5bd0fd506b603785c3015616620cac4011d1d042e18e9318816f042c58f80071622026405b8b1a82cb04c49eb4153800e069a085c2a5163a001c5888b0b01562c6cb42941f160e036615481c30d79026608580990b46054ca8c80d301b22e6c3368b7c82a72c9ca99960b0a8219fc59b40d9824a4f64069809b02f205ec0a98b8b0a12015c9628a391212143c5c18b8b0a12015c962890d11ae242c32f854117de1dd43b885190ed20d742b386a70b4603645c08a0918c20d0a06cc0d10daa264c3db803d113e34443988b850faa13ec36b80d90d4a5a020a9d3a301e3595402b409981e204940a6850900ae4b14485865f06a21a9c0a986bb01320734398956316522e4404d878502ee4f5c5c9415381e204940a687b70a12015c9628909273e1fcc36a814728c6159c1a8877f050e0b141d281031a4e1a9c0a982c702ca0c8a0b9c59305620eea0b2c5a300c60eec015818f063a16042c185fd05fe097c0fc869f01a21a84287884b071a2ca20a9c1250e9605362b3877f028e518c69382c30fce17bc111804500c60a32078d60b028e168c3db87cd166e271ca8c8125068a2e6c3f3935500f20b0c3148731177e2de43698191178e03c402b8767141213c439188cf176903c60a38173206500f601e898301e20f2c0a689c90a12015c2cf8541258a569ca8c890b132e267432f943326a905364c1813d0079042e2e1837e81e325fc07889b3130600f41a489970a9a25dc9f486b91dd227244b9877f0fe61b54085810912124b14a9880570992273a085c03d0a9a178c1e585dd079a0f3c0688d1129fe26ac4d684bd0b424b24485890d11ba235c23b842f086201f432b834f124903c64c180f1007a260c24b89ab0212260c09b803d0a9a25dc426890925924b142e689ad048e015a084c0e90db903f60e1878481e3036c4c7403d938600f405589a2807b068c4e140118b0213b400894c30b1e1d52008c41907fe0cf417082e7000e070c07e801101e2042401e8fe32906042c2398f2282173a4c6b28335024a319a01ec419067a0b84173801101e2042435085930b02042c01e8219042e07fc12282590c86077c0a98f0e807b042c00880f10386001c19e82e707fe00f420e8d48807b042c20c833d05c20b9c00880f102120e9c81b803d082d042e20c83ff067a0b840e1801101e20424003841902160e9c81b803d1e5d042e3508e931aa6086410b810b1e6e4184780844702c9))))) (q (q (q (ReplayFast.packedGroup 6 0xd1c176415f826e053c56a81130a1204840968eb9095255ac0808f8f00e61b540ab89dd109901e60c280790b762b540cc8c5b09ba0db40798e01026e050e1f880db0aed041e0a1810719d1050e0798b2d03322f8c3428909273e1edcaec8cae82230664596410783422cb2079cbaf01e6068475940f399ca041c0798e60820f044462b93e906923ad471a81070e0e3ada083cdfd000e044462b8e8127d23ad434385091d621a14485865f0b4615341a48e35068e0b0c6f28eab0386355a079c0f3020d04460cc8bae820f14cc75440f399ca04f475a80791cc259042848eb081cb05042a6832b0afd0356295830e814f1bf437f80a6819f43c42399084808b011413f40c985de1e8417440c7800e079c0f483608173480421491f6814f4a2c87c8427252102861dd81108107028469880831a6604f463f4083814234c40418d350b7a289c3fc8a231a5e167c9a68c7f2a3234a2051c6870761020e0418d310143068459f40839a3631fc0698d3301062fc434289090a1234bc59f8e410101020e0cc8b3e8103001c63f8685121203a415786dd1472346c1d080db052634b41ca91d480ff48d48668429246101ee003839880bf498c936847314e9016e5db8bb32a662e0202ac4610305014e183831105d1014620a853d00da193201bd6b127ad00ce3d2838e8063068c0194001800200c41d28036806300c401fc007035900de018803381560912000c007000100be04c8b38800300fc94d8001252e00bc37b928e805f00c40d3802f2536000494b86f90de24a4c0198205038a536c819928900ae10945968a39176500ce000929725361bc49498031034e053c20c8033006e2d341a980a11d8a43da01bc419029e00c4b0680a121ee3b1409e8b3109722cba019c1a71dde06b45a68b21027a02645a787f916a100be0188469005e00cc2dd913b000620c49928827007e00dc8df81a7036210640a7808321ee05a4022808f078500fe019929b00024a5c01881a7007e086c10c816721ed00ce000929700664a6a017d29b00024a5c017803f8df248aa01bc039148d00be94d8001252e00bc019c6f1252500be017917100024a5c01885bb04ad00be14b846900024a5c89d827f04f6000c34c883110ea4cac18291e90c8e083c0ef818b21ee35bc944816512510006029803300624104821802f21ee011400091e90446033ca5593030aca067c0f64001806600bc87b803700620004136823324120a3c59e4001a27600dc9158289053e22344458875105e01ac0009388805f44ec01f928f006e00cc017805523d20144915880101ca1064213846926964a22028c03304da0144904405580a600fc01986d500620154915821f2606192c1e0405580a600c414b807e80a744ec01f928f006e00cc36a803122e202c424780b923d2015487b80530e3a4824136922b05160a7c41e80c880ab06c4022822302bd00fe079922b006e00c4040803f23d201fc02f403f81e648ac03d9253006e001c0188081168600fc87b913b005e0a2402a805b06560762040d29b0e1203cc915807b007e43dc01b8031049a01fc8b8828b245644ec017829f26ea4df203fcac104f501ee01f90f701e648ac019807b047208848f48289097e4d94444807e80f712d4829803700622d3401b8031000e2d0c19380d5164100fe079827b00f600fc8f4407b80660114079922b006e00c482090430446018c06794ab06de159420c843f25264a243048f391206224424e917100f6050c423403fa2760204439882f1c8e45c4058803e810300dcb168e4722e1017e8b8828b167900fe01f803280a300dc37080b3227500fe0628003007611a4af39288806f00fc8b88037006644ec136920900a20c4c44188350162123c06280010e390146079928e806f48ac0fa805f21ee00dc929821903fe4a4c7d491e8806f00cc02f90f7008a00fc8b8913b03ea00c417082d5231e492408381af006e00f4058937d10622114408927500a2053c051405fa456085c10d820124a64a4c8f4878b250100fe0fa803f21ee017c20e922a80bf110401f90f700664a4c1db820923d207ac940403f83ea00cc0189041208605ac89d8033007e02040fa803104da4824059928f008a589402f80a723d21784441883502e20f4c9498445251200ec0634081a27600c40fa80452c4a017c05385652082410c915827b00f6050c42391e904064a4c2229289090e020201fd13b006207d401980452c4a017c05385652082410c2238439252600fc91582190406494c8f4801f1ed100fe0fa803300624104821826d241202cc01f816ba606067c7b4403f806607d4018826d2412017c02280a7087e4a242239293083247a41e985e105c62d2c43f9299007e463a0b3c17124a500ce0b3922b057a00ca0b3c29704fd00ce8df827f04fa10ac01940f38e1e4a6a019c1b522e244ec05886d500624a3c247803321ee1104949816d2512011c0b39253042603cc8f4822902bf057c5a44167808e00c48209043047a059c0af8b4903fa47a442384432955031e23780c6806745c4947913b0066182c3188215085a0d7a05cc059052602e2079c059052605aa03fd22b2526080c14f405b84020154144807e806308b491580f300620a9c140822d245622dc94b830100b62e5c9499289251e45c4247816d227508b602d828100620a9c7c3829705a5) (q (ReplayFast.packedGroup 6 0x77e0038de683b3001c6f841c9800e347a0e2c0071be906ee0038df6836f001c6ef41af800e305a0d6c00719bd069e0038cdc8347001c65e419f800e336a0cdc007198d06460038cac8307001c670417f800e2f820b6c00706c105ae00383a082bf001c717415b800e3a8a0acc0071cb9050e0038e2c825308ec12182f10cee090c11d930705d1049e0038eec822f07d498189308223158c2ed401189da0044494409d813a0062083c3c71e6503ce171964281d7113400c409b8b2e161c3aa85970b0e122c24489290e1e100a042c5b71b661d8c7a7829d075101e62a484bb024e54a42e640359f861c0c11f4019806a0a940888079015602149628143020e03ac03c80ab010a153401a8019066a026c0ee8cc88137056404d8079006a14240f780eb066a1edc0558085258a24349fe8909273e03a42cf8019052e4f1451c93b70a1e4b2c4ad885715222a4c72f817901a21dc408b80730252040439e84d501e5050e03c80ab006a00642848085028633b2083c90900f202ac01a80190136041c6648e411bd1041e3db890b26d624249cf815900f202ac042809b052e00d45fc881b071a321408386d502b619dc26a8a4882b303ac03c80ab010a153401a80190a12026c4d48b9100ae269c01e87bf258a167c484890b0de622ac9cf936b1702206c3f8849b0eea1dc45db838d2ac6056c306868116de2484a038285113a05fc9af836a822301e405580350032142404280eb1cc62b4456687431d7903ae01a807901560214284801901d6044461c964118b104460758079015600d400c8509010a06642b381b707a20562075c11117c5026e03c809b01560212071c5470b4e079204dc03500f2026c2e18018813700d428480790136067404280e30146066407581598132050e73496411d7903ae01a81b7064e066a071c09b199203ac0718ce681d7142401a40e380f206740428035036e15042cf93ab0de633b41c58cbe8137001c01a8079013628445f18cc9015602140d3854d27560abc6768a230ff217dc0ea8ce301c6184204dc007006a01e40558085034e028c193809b2c82210428482cf1d79026e15781d100f202ac042803518720d2419a8e1b1a720a9c0e180938d2e1adc075805b879a0bfa01ac05b00f2024c055814f00f2021401a83e319d626dcb2095191d863aec2d086c71d5d024e03c80930156021401a8c5d1cce05f4b20809b1d764b5c761409380f22f8c675819d0069016e03c805b0342024a02dc05b033a2c4c02d85c300f22cb45da800f0ce215ac5d6405b800e01e402d81a682531a9439f839680f3001c5cf800719aa001c6f7812900f2021455481990a12311c741867d026e167c0a18e510b92569c7748909121638940c880e913ba197c1a382c3058a03cc0cb86d51bca13540688f8f095e12c40e4858f061d050e0038079010a04a428496411d0504a60038079010a04f4743411585464f1203cc00703422e7a02dc08525f204542a080790332016a03cc035029a01e208ad655037500d601a8199010a04f45964035810a04f401a8143199100d6a0d8973279e0214adf94b9258a168401a8c5f18b231543b18d0d0b2a4ebc5894035810a52e42d0941b12e64f3c96295bf213e25bc482876d278a3a843988ced19ce338c14e81648033057c042850900320b0c1a382c5029a00d462f89e117c631642d187b71472150496286d51212242c287865f01a237940e68c19032203cc7cb8098806b153401a8ced1d7a1a1c2cf92c51216197c0f28d5f1d56381201ac34705861edc3428915118a00d46738acf1bfe064475580f31ab20b4409483c70d8500d6342890d27fa242c32f8909273e1edc2d1854d068e0b0c08a87310e7e1cdc176811317de4b7c4fd84fd02ae05643ba83cb006a0cd40f28c851a42026c36c817902d504563428915118a242c9b5865f12124e7c3db85a30a9a25543af87d5022a045c1e5860f03ca2fbc96f89fb0eea1dc4340816b190a3aac657416b8d0a245446289090136143c0bd816b1a4228bc06b878882d70cd4755948514e253c20a6c125029905a633b816786b602060e1824e803302140af81670a1205a471e8c2b1c6e378465f86851212143c0688a390daa1a1c3db8a8303223aac72080f31702006404041698eee05ac0b4953282d733b41a48c5e82d32c642a08c5882cf06642848057258a2424074939f1702504ca0c8cec803313544a685250031057e0a185bd294201e20a1c78701262cb403c813d0109024e04280790eda04f4b058ced0b7a050c67185a103322f8cad9890d120a024c75041438f8a107cb41407980f206645da407999d62ed40428c5d1dd2050c1a48e3b066a3574701819101e60c9c35c897305860b143f986d50a9a2b6403c84d51d5e59542d092c91d762424485850f0cbe03446f281c91f1d050e04280a3176a01e475792c9121239047014085800e3a140428e65028633a2042cce9000e3a14a138c5b02fa1efc9e2956527ea3dfc4318ebf1c7225d4162881b17661b542848eb9029e05f43df836315aa057c7568a37010a03cc22a84d5095e0c54254415f800e316c0d381431cca4f14431897528363afc28481ee82872ecc70081430332316a0a1c0791d5a003c75f8137028603cc26a8137028603cc56a863b1d820abc168815f1c8a160c2db95d51d72017471c83c70586) (ReplayFast.packedGroup 6 0x1521fac4190ad10fce20c83f287e310641fc43ed88320fd200cc45100310fae224801887d3112c00c43e7899e00621f1c43d00310f4e1f3801887a30fac00c43cd89b2006204bc09700310f2e33c8018878f19d400c409f813e00621e0c66300310ede33380188117022c00c408f811e00621d4c55700310e962078018873f103400c41a58ac6006200bc1a5002d0e1e1c3937f27710e76342854d02760caca4a43998656504c09d8820872b073418f4351a0623fe41d3904c859b0d4488a414982920b321b2c67b003106660cc801486bb3f1c3ca8cb50376414470a4101820200521acd0c7084a10b48624353a432485421390c8823f113400c835306b2047c8684359884a10b48674353889a006492090d3084e48f21a8d2b708524ac2145c28b0db90cb68ab828922c50ca625e924282331bfc37e9207226e49a4912927924e200ec237811883c312640f04311820a321c09e8d62861f31dc1c68c408467159400c41f183e208ca167cd7314fe3592163c0f722290afe15f87e31b090a360d8861f05190ab630c828d8cc208761e384eb06b1016e32181b304ea09fc349861900b5082e146821d101e082c855427785920ba2133c1850711098613380ea847f0e6c09341a18b3e46620cecbfb17fa549c5f9419399220e346404187842e0e9c1698223041205447eb417b826e41d20bcd09b22fe10a48c140b9817243020a9c7830559053640c83c2827f040c2c8831d05b60b841878e3f00e21ca43c19000826704fc876411fa47610a492040f58ab2207c09940f180225294b22850081df0c447b440d799222f5c1c38228816f03d400a40ada69636cca61406b85123f4403540a7809a4d2ca6187c106ca155c0988103015a0f0a052c07b01330ae493040338e3e00ca046c2170149015e0d08014807f1e640f34035814e00d2018c44d047e0062016c4e1003100560188153002a4be4016403d838605b2017d3b1259100b600a802f01e23cf4016402f805e1e8ca0d8973279e00bc0188015258a015c96b8152805f00c45cc802f016e1db48be8b34805f00c45cc941b12da22b43df802d002a4b5c0928b3506a6015c0be93f7005e070c006965f0cd500b601680f1006200f4594813d173100f601680f10eda00c401f80150b7a1efca0d896f12e624149e7803d00ae0e642a283370f2651a439886530032075496281bd06a616543aa403d805a03c4a0d8975118a1db401f803d016e1f0c8be8eab164900f696b8014805b00c4016850900ae00bc01e8b292a7a2e6201ed3f71b862cd2017c031164e2df4b208b88805b00541a382ce802b0e5401f83a5013200bc05b819d17120e9401f941312e6427c4b788a112da4dac32f87770f6e03bc07889bf166a00540c2803d024a14241ae811f00ae169cb43940b02f205ec9ec8bbd011a0c740a68b4d0d5e1b3c130816b16ee0adc1658731032617ec06b84e90faa18bc01686a2829b0504194895d16ed0236284805706ba04940ce808d080e2d3400c83290b4a583c4bd4015816e06740178015007e02641d24147871a38aa077c19d166a00bc5c4803f074a0cb41a988c70c422e62043c32b0a8e54b496280e50d720e1c013817b1212228c0748187010d03361a3879b0d763ccc06683d727f613f433381130bfe0b1c17640cd985e121c0df84850cb614fc1ea858f0c8100be018803f074a02641d2802f0a12015c0a98125029a00fc59a8b99071a03343988fc12ac503360a3946302060d442b3877f04ee30cc41695d30d9e033421d80ee805f00fc1d280f1072a02dc0ce839f005e2cd41a981251176461c4b6936b071a128c231839d0fad00be078803f027a00ba1d2c03116720e9444380f0874b00c45e983a5171a0e5405b83a900ae2ce4b20814d17390e560188394875302dc3ae8c7a874b00c45e9850900ae167c2a095a716710e862058018873f1cc40a98c7b00ae1cec4438b3887332d345a0964116410d162de82e305c219420fdc55d003103c601880f117360e5405b8b3717a207ec04c9641082e2f52078c395016e04945e881fb030a047c0788147068a1f9c16186d3039e02645ea874f08b503c60c28399166e2f445c595a70a8203c21cccbd10b3e168402b8165177d0e560a78152853708945cb827e81ef0fb493540e797fa1f846004023855609fc011867501ee210c073402383a209fc13d80230556039a011c0bb05561b3426e80f707d60fa408880ed0046362202fc29b00bd0e2e18485150577010c1744007800e0aea0f8c00703e1094e0038252864b001c1924323800e0c8a1b7c00708410656003819486db001c3e542b9800e0ae21b0c00710250d7e0038734862b001c23a4313800e11ea182c0072c21095600382548603001c7844103800e040a169c0071a9d0b460038ab8857b001c6a442a7800e3a2a151c00719ad0a7e0038e268527001c747428f800e3a62142c0071d290a060038c4a84fb001c6a54257800e3952127c00719b109160038e288487001c74b423d800e395a11dc0071d3908e60038ea48467001c753422d800e3a4a114c0071905088e0038d4c8443001c624421f800e314210ac00718a5084e0038c4e841f001c6144209800e2fd2102c0071cb5080e0038d3683fb001c70c41f5800e394a0f7c007186d07b60038e5883d7001c54641e7800e201a0f2c007073d))) (q (ReplayFast.packedGroup 6 0x15c01192c51216197c0588d3b029e02442818a0907ae03740588d3b00de015c0118159012228241e34091816234ec048806f02b2009c041805700461cc479982030226534c1e3420380de009c041877f01221cc479983470f5a1c24037802701060d1c17682b700ae008c0588d3b01223ccc10d8509029e1aec3cb815901a6080ca6983d90409086e25e83c6840b086c782420380de009c0418091078e3cca0a7c0b11a760244069806f02b228ac01380830efe015c01192c51216197c2cf8347058a040c640814f00e603ec076884f02260a1c18e833d0cb60ac410187311e661aec05483c300560edc17a81f88407140c50483d7012e074e1e1802b03f2097c17f80cd876e1072058c09101a601bc0ac80270106015c01192c51216197c2cf8547080e16ec2848103019902461028407040a03fc05b820303a601bc0d280d302b2009c041805700464b1448693fd11ae242c32f8347190204dc5168a291a76534c1ec8a090f0a083403b94850866433c1b790f080ef01dc0a8912f22d61d8405880911061081610181d300de06940698159004e020c02b8023258a242c32f8347040a34eca6983d90f0a0834004821b82a2498a102c06f01a60564013808300ae008c962890b0cbe167c2a3834703de044c0d083d703b5080e03781a500ae008c25e84bb1a760aac69e41d380de06940698159004e020c02b8023258a242c32f859f0a8e0d1c640807301f6213c08981ef1a7612f40e941efad460ee4398828305e1074e03780570046034c640813702b2080c039948501f203ec2848d3b008e0f6468a92848303009c0698e1f11a632ea09dc50900dd041e154802700de387454a8092804f041c02b8026820f066c06980570692008a06cc583157502ae014826880df015c01181ef027601bc06980ab27d2334c19c854d2d0a1d640838a59075a1cc43038393053a22d4b3f9653124e044c66681d303424b142cf8ccb07b22424519939f04363ce490940ab81a639f466886871bd63aac06c8d4280df01bc3e681e7004602ac0698cd10d0a24240f282af247239046f540ab81a6008c9ea868480df02ac102836d0b8601bc0cd800f03e9021e0c083d100560f5404341ef840a04f40cd4047808e0fb2069c19901a507b6a61880b26ed06f61e381ec81a7034c61d8257004607bc62286c7037a550a0f7c1ef18861db412b9619004507be12b80230a1230fc962890917be0a9462280d3187628e428786d501a253fc60f8c3c81a7095c01180d3188a0a94621854b2bc206f61528c4303aa2424486939f120a07bc3989615037907be0f78257054a310c011854b03aa1ce419b823517e5034e5ef82570046034c62187b7182a07943a28c3d04ae008c1fc82af03de009c61389db012614245f98c3f05324b1451c923312121b5425e850f01a2077a12bc0ab03dd077e1d083e70961033606687312d4505662848d3e8277015c01140e583be066c284823d033207bc15782a500ae056401185a72726242407488e101ca1b74068810081cb101c1fc802d03ea202412b40dd805a03aa043c3a50a79009e0cc808700460a5409d8509058231145538aa51cee0cac2a6802701ca262c06e92c485830a54152813a852b008c0438bdf19a60abc15281d50d7a33441a2896505821df209dc02305f60d246214087804606641a0813b01a6310c55083870b6e021a09dc341004606643e68bdf05fa0a54668832b0a9a04ea1a0c1990a12008ca30894085fb1f346688bcb0529074e4aa81a10e620f5c36541ab8a8206aa09dd5bf073a1cc4484890d00e650b448293fd1f6a193c668876f17be04ec1798131266a0d7c1d482b705fa51bc0e986e319010a56668829519a509061bf83b10a2225a20f6c3e707420faa083c76d25fa0ec439888bd273e1a543da81d50379008e011840f04821e52011cccf03da35040cc8c410046345c73c402380460a9473d402386960d1c28481030efe0abc0838029080e008c0ed827f0e92046c080801105060b9cae982b10fb9041e1a5834708320abc2848d411cd6041ca61827f0dfa0b641054107869607b40cc8c41068e350419a810700be03ec016807d07b9041e0f68ccf033231041a583470832142473985a7058a1edc3bf81371a822a7435087030dd61adc37e841b020e1ebc39887d512ce10dc1a0841d873e0faa20dc5091ce635040f6819918820cd46678137153a06943cf807d07b212dc35d90e11cde03b47c74419855e14247398d4103da06646208335153a1064735841b205e49a434b86b707b206942f8441ba986253c16c827e88330abc01484070046076c38d95d302010d2e0f681991882333c1a58e20881f103c7108ccf03da0a9473d819918820d2e02e834a882f03ec0df440f953a0aa4049c1c3012609fa02dc2a903862dec02d86c4810f33440438e74881b06941d0801887d300643cb83e88817185438043cd874212b200ac3cd0029025e04b8014805b00b400a409f813e0052045c08b0029027604e8014880f137400a43f989aa005207fc0ff002903e607c801481f703ec00a4095812a0052044c08900290386070801481bf037c00a40ed81da0052157c2af0029008e014802281ef03dc07540798dbe01e20b9c58d02e5064e0c98228861f0c3c109409b8052026a14dc29b1f0d06862a081a0804b00940f340558b76) (q (ReplayFast.packedGroup 6 0xf3a059c03b218631a486f4041a14e0bac020836921c100ee12882af04f600ec37590ec814f0c0c00a403b855e43a412890cb210609ec05980290272220c41a80c50a1600ec84e90e10262531a036c0650059012637890ec806706cc036811f017a1494030810100d2581c0538261260601241dd8033031e0dcc0f2404980922a0406c84aa814f040403680ee812316dc248406d8c56004402681b3020202f40349607014e02440888087077605941fa806c817b018413d8625020201a40d980bd009a1f041e1813107e2006498140bd80c20404072831d017a03be0778260817b02f413040e585c20b6c13093031ed2035432483170b1602f613381e48067191c32581b30bd601a440c80bd09561c5416d818d03160b9c1708125026206e41bb806d07e206fc02b809900620fd43d587df098e0d8c7b482f3001642a407b8217030e0e9c15e83d90445002e005842d084a438486b9109074e00ca005c34f074e0c141c782171162002c86d409986b20d4a036c71501d600a4a61406180a2040403188b71f5209c438a4051ac0e0c34a208714803f0744086801f00a2010c030825b0055014600f81d103160e143e3853b0a6a14bc294810104b601b413f83ab09a21bb4028881880db096c080802d080e05840e8818b070a04340248271002e00ac0e7839b0132019403640998cc20b843848665013101b60368101005a14ec29a852f0a52014437b810f02f1007e29a852f0316063400f80130fc9007e29782af031603e429a80fd01f606342cd869b005a101c25a80e5003e09c408387090dee073c157818d02c214a403281c305c20b9c282811b00fe04ec08e90fb030e495a08ec429210e440c08e9100827743bc214927a823b1a0413c411b80fe4aac92d92ad254649fc89f9177074e092a083c69b020e0b8430f8725098e50240e183e4820f09c40838712803f0abc0b0802d080e14e429a852f0a520eac13f87030d2e019439282eb0f52007cabd816d00da092200fc179003e043e05c807f1ff64aba07ec2af01f2039429d85350a5e14a40da8101008605cc0c6859b01561a6c03081630a7214d4297852901fa09c434b872505d6007c09883472af2079c8a091c724724a9495491f503ee06a207ec69b061603f438a8107898e23d207ec2e105360c6a072c0e501f3313463640e58a720fe425640d3a5060ed401140bf8dd61bf42bc87ce81770bdc15a40b1878e0f9c20640a381760de43f2409ba57a47ec88a92bb0816472a048c1fb0aaa0fc2043c2330ab60fc203dc07b227249ec237927c80ef247c10e4019873e0062037c3630e9900de15880a880470e0400a4009802a00240d594d3004633041a3805b190e0cd40434023801206841eb89550e624b1448693fd1216197c2a1803702aa01f4037835b004501be4aa873103420f5c36592c5122a23140c983ac806f00543658103064e0cd42dd80231922051c3508487006e0964a7180ff0316163c3f2827a804716ec08181c30552016c0878de504ea09fc08e8331017d0026962890b0cbe044c03783350656054401083270046002402d8c8680130c9c27a84bd07b21e14a61800921e203fc200406f82260084962890b0cbe243400a806f068e016c04389ff13fa321c25e83d90f0a1a0c1069263016e01da043d2c5121a235c2a1807d09de437428d82a5071a0d3467a406fa58a24349fe88d70a8601bc03e84ef05ae146c1a68cc080df4b14485865f044e020c1ad8023998203f40414021880e046a00ac0d300de024409d80570046153405880f9002a167c962890d11ae021c010807d09de060442b8a330a36044c1a3834d21da332c04d93d6810f03e4072806e8043015c0118015258a245446280d3012200847558caa8043015c00a8023016203e496280211211009e1e382af005a03ac3d880a70201005607c80b101a6015c011854d0276024411e8ccd002a0d5c2e48857121201f4010c0a30a1e0a5c068802d02010056037813b004e387c3bf8ccd153202c402b80230122034c2dd802100fa069400a81071cee1ef4089833d031e16241dc858d010d041e152806e8043034c09d8ccd026e02c402b80230a9a008207cc0b101a6015c011854d027601cc07c8ccd026e008207cc06f016204ec02b802300e606043bf80f903a203b407d80d30a9a167c96294851466215c485890d026a146c089865f11ae0c7419e8103058a0d1c32d810719960d340d2809701160a1c29e81ed078600ac1cf805f07fe07e2083c103067a041a058c0d300ae008c2a6813b0122009c0378327066a07ac0fe819b047a040c072877f0b3e4b1403980fb109e242c089865f067a02c4083c38303de0ac2058c06f004e034c048833503fa0394039819b00ae008c09d823d0b3e213c089831d0cb64b1448693fd11ae03e407680fb0efe0b140f5832703ea011c0d2809701160a1c0f681d2808f01cc0238a09097a0f642198219247502460378509012202c408385bb029e025404481670552074413f814d0d6605620b3c089012a16ec0d881cb029a05661f88416829f01bc0b48090820f01bc1ad850900ae008c06980b10aa2009c1ab85c91216197c083805b0386387c3c28e1c820f03e40e880570046034c058855100de14241ab85c91216197c1ad80270386041c3c280931c3d02c60378365013e059a048c06f02b2) (ReplayFast.packedGroup 6 0x134157805700de06640b2803504fe09ec12880cf02fa0dc4457909f278a5484068833307f20402067c029006a000467881c317d2033c03e8c8c80131ee402682af00ae01bc0cc85a3028e22a40f281650a924eac88782990e623e2c0b48bd70012322a0b2c3c701b901be009800700dd051e2d1804d03320abca8c80af815e04c60988beb0a9a051c0ee86a1066a09fc0e18c8e82631ee431e854b0d42077413f83370672070c5eb40af8f721f340d6863d28621a84398825504fe001c7a7404d80ae0664026838d02f6168c0f281eb297206b2048c5a3020613b409885b7063a059400381c3012202bca2e83a883d704f40be93b9043d079601481690a1202bc0f28221136e0a8a0f2c7b9115205fc0cf854d258a243446b8bef0e8a146412780b100fa0d320bdc029071a1ee43e682af02ea0a4c0d3800f02fa4f140ad885b02d21424057823b146e090c058802100fa0f6406690fa809b00a402b8199055e05ec02682a50352098c766956519e1013601481d7047205a4971804c835300a415286bd1f8e076c0078bf9035222f475581c30209076e01481a7038633fc082829920a905ee014805703320abc0c1813f037e16840bd82a50d7a02140e185230b922454462951903a652e47558c8e83a752e45f5417b8332015c0c182af027e06fc2d0817b039604f40be8c79005f00bca3f41cba972340a0bdc1690a1254645f6817b19fa0a6419a82f8837f00a40df8c6719ea4f1409e80e91da22424284875a837f00a4152808506ae189ca5c8cf2830700a40c18195054a08b20c1c5a103060a94a5c81a8830708540c1802f278901be03781008373037401a827a836b495c117925c835306b40d4815a83675054b0581a6809700a4025417182e205b20d8c199057106ae0b8803c835300a42998194811b47748b492211ff6496a026c363011901061b1804080770d8c01d4015809a00520d0c277002901de03b801480f70d8c03d400986c600220cec23f0029066e1ca8014817702ec00a419386c60d720c5c28d0029062610e8014830f099c00a4185871600520c0c2ad002905ee1b1819282eb0d8c187417386fa0052071c0e30029059e18f801482cb0d8c10341618c020052085c10b0029056698c801482ab1fb400a4149829200520a9c361002905468dd8014829f0d8c31a414b8926005200bc017002905163a980148283248c00a413f86c61c8209dcae9002904e635a801482571fa400a4127a7360052092d69700290476180801482370fec00a411187de0052087c127002904367228014820f062400a40ffab3e005207ec39b002903e63e4801481e31f1c00a40ef86f60052075c18500290396165801481af0dd400a40d385860052066c36303c903161648014809f073402740b3827649fa038c3bf01e601c409f8415294a0bfa057c22905a626dc10440ad819605aa055d3bd002902961a19232813344e493f927d094249ea047c25d0029023600a838d1ae60c3c680833502f5010600a808300824f440a0885d27fa055c0ce4087a2f64abc8a092a9077a4a92040c089103101b6158881f0201019e0d280cc80cb096c00a4055882603842564029880e0abc0ed8029000e09fa028d655002901360c4840480970c4425e81048093188c30e87148083035c6464013805a03fc003840304fe09d4311869300ca0fcc009804b0b6e3914135403fa38e45048bd92af04224412010c00707e61a5c13f4007800e0084a61862b009a019401f80212986001c095862b009a06c43e08041078500fe0d8808f0776512a003c021041a001a008c3730029001e01094c30c56013403283a9015a070c081801103621f0495f8131121e39141e1805701160abc0248105005a040440f803f000e079493085e92505012601094c30262015c315804d0f82391448780ad0386079c052804903ca48e2024c0212986243c315804d00ca0ea495f82dd0f8204c40d883c30116004408183a5029614f40248153038607fc10b808d21820f8c98181008093000c912820123ca0c64930402180520abc203827b004231b453d403b83ca034a01cc4eb03cd00860268029055e09ec12d81b1007200ac09080208073070c01c803b055e101c014827b00920f4c028825d04ca040c033802105c20b9c16d8c8901e205aa024c04d0c5659541f84041809a18ac043814527e204ac1718174807700e4081804d0c5600443e093d9030a00ec2cd82db08f20e2413681008077040c026862b002206c43e0965500aa0fc4045814c8073101c0554025800603ac2299264800b02640754003a10600ec86190dd055e001413890e7007209cc00187d1106220dc8758927103a175c020802521ca141c12686050cae0b9c3c3805700420c42012c041216e00e401d90c3000a09c48739083000620d444790dd04e61f4487590ed0f9a0abc86580490f3a43a414480250541010601d90c3000a43b415780410e12089402881008083420c01c8003106e207401d90c3000a09c487390ed055e43943028fa121d21bdc080808100a100e601d90c3000a09c4873908308d211c41ee90e30c5601340364005855e420c01d90c3036a429c13f80390052001405982e905d601041b4886d21c220d430d80c5212602bc05ec06910310016157827f214e432c84190b72ace43b437e86eb21ca43a4305806b000a)))) (q (q (ReplayFast.packedGroup 6 0x33fc0cc8be9000203ac004801f031e16dc3bc82af00760d9c680401f8052006467882af00020664004803b1a022fa467f83390226366c02882b2803300a41578019001206647e3800100a21de401d81d7003e3b5476b857b1c2900ee07581d5027259fc17386bc803f00a400c8001001201443bc81990a460abc7e3813703ce075c76a805d1d9a392c70a803b01d2277436e86d505160a4400f9204807700a445e88eb1d56038c082401f800201941fc82af03a21c5c38c800d009a038440c400d84e20abc11581d107f216d400080d3058a0144081833d01b22a24006810b2baa0f842578309038203b4027401980320fe400082af03a2003c11584eb0312198437295d50822036423284b1017a193200cc029054a06640048001055e040c284806f0b0a164407c81d1063a04b401d801901da012400f813b0456024c13d80fd0082060403d401f81a60a94093801f01550126014806f063a00240cc8509000203e409685850b2a03c400c816302d603b407d82a500760abc0e88591020608ac07e84eb26ee19840338049010e01043d3879f0176070c0b982ea8093074408185fd00da10d4054401980520a9401d82af02d2010401681a5078e059400c93770dce0122037c50900de0004157800f024a0604075869700ee01ec15281990012043c01d8065008205a40498095011205ac0a0802a80f700a401681a500ce0b6400c406f855e00040078509054a03ac0cc800904fe070c00381cf00ee00ec020802d00cd01060208e0f1ace31ac3db8299066a01f41204041805215ec7048c211a46185c708403b9db215ec70b400f811e1adc13d40098076002402b8029001e0a4a004c00900ae0664109403b80ae069a004c0570012142411d400980ae06ec15282390f6e15ec12180090fe225cc84f86dd01a225bc9fe8137259e15d41fc82af0a8e147c01783fd01b212b2004c02907f20a4c16880010ed214443bb814300761b54020823b00de04342c184af01a21b7442d865f001101be1fc8137055e044c02680d101da1b741c880b0809b044c017911303bd01062db810d024601040978f8e808313b42e080df01e900ee3bb81430a2200044ee88eb001100be089815700e60402004c029054a08e414985a90a120d1c069823b1bca530c0048c73067e1692004c1a5037900060148057033200bc00081830526002411c4001805200bc02b81990082000463b82a51f8d0006020803b00ae0abc0e8802f000201cc9e2813720a221749fe804d00123b842848edd0a8e057419a832b1ae6024c72640098332015c157802f03520022026c0291d9a0a94767404180760664157802f00824f140748909027e4b240df4041805200ec09e8199005e051c152853318c900ee014819900ae0abc0178009007601045f28bed0b420a940e940418332015c157802f001200ec0c180010a9a04fc0df85a10b9224544628eab005215342d085c91216197c48682af03a2010415286bd010a070ca5c814e808301cc648809f012a02240e184bd0776594c67e83d90f0a0c9c341403b80762fa2017c029000203ec03982af03a2015c0cc87b9005e013402081a719e22fa41c685a900de22fc9b587db0d4209fc0e18c8d053244a4238922880df069c1d68f1f27860ce46468cc3012633fa020c04d033201bc48493cf11560102037d5bf2a624b142a686a917d5010602682af0332015c000807301f600bc07688c312e6259c037817700820e340bf96530a9a067c0149531121a235c15187b917de1d1440d8519049e1b541a681de8083168c3dc87cd015e1f6c3ec86a10e6209fc13d800704a23e2c1b582b700f60eb41d783270532070c1768bd700c2044c2a68041019a0c6a03dc029000e0a8c0e180cd00f601841a3831a80df259c4b985a30f7201bc1c683710b3a1f6a037c02902fe1534a98890b05461ee403781ad08d602440cf406f80520a8c3dc8509033e2b6c32a824f08aa1a3c40d404d855e066402b800100e603ec01780ed11521ee43e6806f02ea01344568f7e80df00a43dc93c510b622b4026838d052601bc007c00f02b501be014829302fa1ee4284823b0caa28dc22a8243095e1b5408a404d82fa0dc4128827502de078c05a402f8052074402688a9184206ec0c9838d1a120cd41958d230126378a000c2af00ae06640008009005e013665a8bdb03224b94654838d0a9a07440ee83350262024c63e402f8052066402b8001001200bc7048c2102f606ec0078d091c2a0cd40b48d22805f066402b800111520026014800902fa01346128e0d005e385a026c029054a0f14014813d0a66382a004c029196a32e465882a50b4252e465b400180520abc02b806f009a00240678001028e4f1407488bd121206e411c81d71e3e05940b482ce837300a49e280e9121204f49c992c906ae142476841478052015c0cc8c670a6631da067c009009a0abc0378199019e00045f640cf8012013402b8199055e00ec0c180290a9a0abc037800119ea16845b08299039605a4648400183aa0004066913924f611cc139403b9a020a940ed86bc801300a4157805700de06643e68009019e3f1c01d81a719e233fc2d48339287e22fc9b593bb0e623d3c137403b805200240cc8057019e3f1c3dc804d055e01bc0be93c515c6216c15b88ad06e2094413d81b90dfa00ea067c0090f72) (q (ReplayFast.packedGroup 6 0xa9c06d8496800b0004157827b00ca011413f80ed01f601cc0e8800300120274045809f020e00ac005800500c20b14014801304a60a8c0ec82a701b6455a009c5a10b96242407488e10026005c13e822925a2072200bc5cb121203a498a817f05024b440d74013834606dc12280db065a5632005c08b00020abc13d8065008a03b407d81d1079a160c0a64005805201cc00180090b8600041828005054607642bd82a6800b168425c8281049e213c42b8113065e0524122400380520abc000800f00a208ac002874904fe4ddc00c80170006006c0c5816b04c1000e014801700320abc002827f03860004028822b0e924ddc00485c3033200ec01680b7002609fc007818b02d602cc03f800b074e45a4001912d036a496a00dc2af000a005c13f81c3000200242e181990076004e01e81b103ce004a00bc01900020abc002827b00ca09fc0e18749045600242e1803b001e07441628017033600ac0f3801b07f200b405b801f0f0607a4038401f91ea0f94389401b855e0404471871701c21b9a00cc029055e001413f81c300020144115874926ee09ec0048357001e07440cc85c301f6018400c814b0312148c2e48915118a006c00b878101e604aa00dc02901f601cc0cc85c3035606c402f83b104c60c4414c88571961006607680fb055e001413f80010e9209ec00485c3033200ec47181e70052070c030805104564ddc00781d10316019c054801d033605ac0058099011a0e9c052400b85c20b54085400580520abc11580010012170c0cc803b00a2003c0e8800501f603b416c800b001a09c400c87190036071c322801f010e03bc06b816b030a415a00fc029055e001407d80090b8603b40058019000206640e8800f007608ac0068719003609c403286e50182014416c835710d6021c01480fb00e6040c00080eb033200242e180ef01ae0bbc1758113031a20641938a330b36022c13184bd20d9006e36a827100ca01cc02886e70296062407e80e502b205ac16287810256061400d8a890086177a00dc0290e62170c2918357064e0b9406c84ad0742006c2e4890d27fa24249cf815d0a3a1fd200dc26314120fda00cc029055e000400485c30332001407d80ed00160034138806500a20b640398357045600ec00781d103ce062403385490b9224349fe8019012a010c06480d701a656ec15f808300360cac073401b81063d8c07340198032018c40c802b018a032200cc5f5086a02fc20a80a8801b00a402882d9045600ec081800f03a203ac13a81cd0386003401c86eb03ce067408780670b2202a401b806312e1003638c8275039a08ac0e880eb033a043c0e386450b0a165418e814501860b84056808680170014157822b00020144081800f03a203ac0cc80090b86060437e86e900164da40e681c3033a043c1e0863f0b220fd401b400b855e00040e8803b00a209d4032800b001a05c40d8801382d64982006c029055e074400080510012170c0cc803b04ea01940058fa906ae148c2e48915118a243446b864f0456003c06983db001a0c74177810b030a21ac1f2808b012e0282006c02901a60b1407680fb00e6040c0cc8113031a010c40c80cb1f1e091c0458327027651f41d88a331f660f7c60e400b810204a2002c2af045600040288103001e074407581990012170c0028271001605a40068101002619941e5814b01fa0ecc1fa80e5023a0f6c0aa806d1019004e5bd86e32c0201a440681f301b25752006c00b000a09c415780b70e060eac5bd8018801700a4002827100020194157822b03a2002400584b507f200b405b80130e061bb41d595cf0182447448a88c5001a00641628167025a013a00cc16b007d00360bc800100ca0abc115803b00a2040c00781d101d600340a580fd023603940ac818d02d6014c393893101720c9c02c806b076100360cc800110d600340b6815305de04b440c83d5018e533a006c13302c206c2005c029000a09c40008065055e08ac01d80510206003c0e880eb0202002c0c086fd001a53041a8818d101a038406080a30746046a006c0290012000402883570b86066415781d1001e002c0c085230b922434482800504e20404a2086fd08120c44374864f045600ec193816d05e600641e0814b02561cc41728791001a34941e48d6880330f94025886b0135002e1578101000a09c400080090b86066401d80510016006406e826100360d1c0b5401b82da0c1c0f3893100960b3200cc02900a2170c1eb80212d32531c54080d9016257540a9811705de1cc43af83f719164fa46b6400b80520abc080822b00160084b4c94c7150202c4393400b855e00c406e811f074e000c0058024800b000407580050b0a043a005c42701ed001601482af04ea070c0e680070012000402883570456170c0cc803b001e0744075810d028a0b8417381210046029c0c3859502d60bcc06a8783002a034405b81110032006c00f83212c8a04d41f48549006a172448480e9032e009c7998005023e079c1d3800b058d009e01481d103021bf43748119074e0ca419d401f9f0e00ca00cd5ff019500563c180c3002a07a4065400980ae00a40048019003e286c0cc8be9055e01041a38cb50456024c646833505323f6411890cb00fa009a020c19900322fa400f850919f2151c00482a51a02330c1cc807302d20d5200fc0290032) (ReplayFast.packedGroup 4 0x4440054017800600241578223038a141c03c803307f20a12009c20b1bca088a003c0290002034c157822b001e07440018009000e1af413f80130302062432e83f300f5004e01486a10b8601440f894c705de1cc41cb400d801a29dc18a813d06250036127813d051d00160148001055e001400980170332075435080ed01f6000c00485c300a2034c006819503e2148ca9881b317de0e5c486821f0a3a1cc49fe802f05d9003606982c50d2e003c0e88181001a09c415d8166802f004c0cc800503aa1a8403980030012000401483270b8601441a383570a4607c4a9887b712164dac3ea8255027a215c10f4013833200141578001001e074400180090b8605ac00995bb0646005c0f0816d03020afa00bc27101fe05140114013855e07440008089012a004c0e1827500ca00ac40c81a0802705ac0e8823704ea019401580c51032042a002c1990052004c00282af04fe001c02280ed01f6074400180090b86000411a80a9003a01547c780d90dca0b9c09c801703ce2b740ca4017801e0744115818880270014157827f000e06640e180030012002c009890d14fd004e01480090006002c2d0854901da03ec03982af11ae4ff4009828104fa093ca2e813710ae0a3c0178f4d008e0a12009ca7728fa1b543278714801700a411082a303b2))) (q (ReplayFast.packedGroup 3 0xa7c1228a770dbe06da005c009096a01d2000c029000600242e1800d055e001408080d1000e000c0048001033203ac2e1816b001607c40ea81392cfe0b7c0a8400b8f6e002c007c17f28c2068a005c13d10a2057a003c0290016000c00485c3000e00361fc802d001a0652003c029055e001408080d10002002c00380030012170c0cc8051007606541ab852303ce07c42e48add0f6e242448586a101d24e7c9b587d50fe227c412a400b8052001c00080d3055e08ac002800f03a2000c004805b03120d1c0b286610a9219741ab85c91216197c00981cd002e066407582c50336043c0088595063a005408980b729a6) (q (ReplayFast.packedGroup 1 0x1c0018199064a0014005810101a216e401482af000a002c08080d10332001c0018009053e083c96481091211002e0148009000e000c1fc802d0016) (ReplayFast.packedGroup 0 0x30012170c0038001054a0664192800f0012170c00082a5055e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40533 : (runProg 6 (evenMask 217) (s40533,get4 s40533 0) p40533).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h31 h63 h64 h70 h78 h79 h80 h87 h90 h94 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s40533 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u120 Z3305 120),(R Z6500 u94 94),(R u1 Z3 1)⟩,⟨Z995,(R Z4192 u79 79),(R Z7560 u64 64),Z995⟩,⟨(R u43 Z1792 43),Z4950,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2521 113),(R Z5554 u87 87),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z164 u8 8),Z3522,(R Z6719 u70 70),(R Z164 u8 8)⟩,⟨Z1149,(R Z4416 u87 87),(R (R Z7772 u31 31) u94 94),Z1149⟩,⟨Z1983,(R Z5197 u79 79),Z1983,Z1983⟩,⟨(R u49 Z2682 49),Z5754,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z402 u70 70),Z3737,(R Z6859 u31 31),(R Z402 u70 70)⟩,⟨(R Z1386 u31 31),Z4704,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨Z2195,(R Z5305 u79 79),Z2195,Z2195⟩,⟨(R u120 Z2879 120),Z6002,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z3976 u8 8),Z7164,(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1513 u94 94),(R Z4840 u8 8),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2314 109),(R (R Z5424 u22 22) u87 87),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3041 107),(R Z6316 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3339,Z6550,(R u65 Z27 65)⟩,⟨Z1017,(R Z4246 u79 79),(R Z7644 u31 31),Z1017⟩,⟨Z1844,(R Z4974 u87 87),Z1844,Z1844⟩,⟨(R u113 Z2553 113),Z5658,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z187,Z3575,(R Z6763 u64 64),Z187⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),Z4543,(R Z7797 u31 31),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨Z2029,(R (R Z5216 u22 22) u79 79),Z2029,Z2029⟩,⟨Z2734,Z5777,Z2734,Z2734⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3774,(R Z6932 u70 70),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1410,(R (R Z4768 u8 8) u79 79),Z1410,Z1410⟩,⟨(R u107 Z2226 107),(R Z5331 u87 87),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2916,(R Z6052 u70 70),Z2916,Z2916⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R Z4010 u8 8),(R Z7403 u31 31),(R u80 (R u78 Z818 78) 80)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u127 127),(R Z4860 u8 8),(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R (R Z1623 u79 79) u87 87) u127 127)⟩,⟨(R u45 Z2331 45),(R Z5457 u22 22),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3091,(R Z6368 u94 94),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3412,(R Z6586 u94 94),(R u1 Z45 1)⟩,⟨Z1034,(R Z4321 u22 22),Z7673,Z1034⟩,⟨Z1877,Z5007,Z1877,Z1877⟩,⟨(R u113 Z2604 113),Z5685,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3616,(R Z6805 u64 64),(R u65 Z239 65)⟩,⟨Z1280,Z4579,Z1280,Z1280⟩,⟨(R (R Z2074 u8 8) u56 56),(R Z5250 u79 79),(R (R Z2074 u8 8) u56 56),(R (R Z2074 u8 8) u56 56)⟩,⟨(R u120 Z2772 120),Z5809,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u43 Z531 43),Z3837,(R (R (R Z7015 u31 31) u64 64) u70 70),(R u43 Z531 43)⟩,⟨(R u90 Z1440 90),(R Z4788 u8 8),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2243 43),Z5368,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2968 u26 26),(R Z6084 u70 70),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z4030 u8 8),(R Z7458 u94 94),(R (R Z908 u22 22) u26 26)⟩,⟨Z1669,(R Z4881 u8 8),Z1669,Z1669⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5481 u22 22),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3137 109),(R Z6414 u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3465,Z6634,(R u65 Z116 65)⟩,⟨Z1088,(R Z4350 u22 22),(R (R Z7747 u31 31) u64 64),Z1088⟩,⟨(R u109 Z1925 109),Z5030,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2659 120),Z5718,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z333,Z3680,Z6841,Z333⟩,⟨(R u90 Z1347 90),Z4626,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u120 Z2094 120),(R Z5275 u79 79),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R Z2810 u56 56),Z5866,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u80 Z592 80),Z3874,(R Z7109 u94 94),(R u80 Z592 80)⟩,⟨Z1464,(R (R Z4807 u8 8) u22 22),Z1464,Z1464⟩,⟨(R u107 Z2275 107),Z5392,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u90 Z2990 90),(R Z6140 u31 31),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z962,Z4086,Z7527,Z962⟩,⟨Z1754,(R Z4927 u79 79),Z1754,Z1754⟩,⟨(R u49 Z2496 49),(R Z5523 u87 87),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3195,(R Z6464 u31 31),Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3317,Z6516,(R u1 Z11 1)⟩,⟨Z999,(R Z4206 u79 79),(R Z7601 u94 94),Z999⟩,⟨Z1807,(R Z4957 u22 22),Z1807,Z1807⟩,⟨(R u49 Z2525 49),(R Z5561 u87 87),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z173,Z3545,(R Z6724 u70 70),Z173⟩,⟨Z1155,Z4493,(R Z7778 u94 94),Z1155⟩,⟨(R Z1993 u70 70),(R Z5201 u79 79),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u49 Z2694 49),Z5759,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3758,Z6867,(R u1 Z420 1)⟩,⟨Z1392,(R (R Z4736 u8 8) u22 22),Z1392,Z1392⟩,⟨Z2204,(R Z5316 u22 22),Z2204,Z2204⟩,⟨(R u120 Z2883 120),Z6012,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z3990 u8 8) u22 22),Z7232,(R u109 Z664 109)⟩,⟨(R Z1517 u94 94),(R Z4844 u8 8),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2319 109),(R (R Z5429 u22 22) u87 87),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3054,Z6332,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3357,Z6558,(R u65 Z32 65)⟩,⟨Z1021,Z4269,(R Z7654 u94 94),Z1021⟩,⟨Z1853,Z4992,Z1853,Z1853⟩,⟨(R u113 Z2557 113),Z5665,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z191,Z3585,Z6787,Z191⟩,⟨(R u120 Z1240 120),Z4554,(R (R Z7807 u31 31) u64 64),(R u120 Z1240 120)⟩,⟨Z2038,(R (R Z5223 u79 79) u87 87),Z2038,Z2038⟩,⟨(R (R Z2756 u22 22) u56 56),Z5789,(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨(R u90 Z499 90),Z3797,(R (R Z6973 u70 70) u94 94),(R u90 Z499 90)⟩,⟨Z1418,(R (R Z4773 u8 8) u79 79),Z1418,Z1418⟩,⟨(R u107 Z2230 107),Z5352,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2930 113),(R Z6060 u70 70),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4014 u8 8),Z7408,(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1646 u16 16) u31 31),(R Z4865 u8 8),(R (R Z1646 u16 16) u31 31),(R (R Z1646 u16 16) u31 31)⟩,⟨(R u45 Z2337 45),(R Z5464 u22 22),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3099,Z6384,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3418,(R Z6594 u94 94),(R u65 Z69 65)⟩,⟨Z1038,(R Z4330 u22 22),(R Z7701 u94 94),Z1038⟩,⟨Z1884,Z5013,Z1884,Z1884⟩,⟨(R u113 Z2616 113),Z5696,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3632,Z6813,(R (R Z270 u8 8) u22 22)⟩,⟨(R u90 Z1286 90),Z4592,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u120 Z2078 120),(R Z5259 u79 79),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 Z2776 120),Z5825,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u107 Z554 107),Z3847,(R (R Z7033 u64 64) u70 70),(R u107 Z554 107)⟩,⟨Z1444,(R Z4792 u8 8),Z1444,Z1444⟩,⟨(R u43 Z2247 43),Z5374,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2973,(R Z6094 u70 70),Z2973,Z2973⟩⟩,⟨⟨(R u90 Z923 90),(R Z4039 u8 8),Z7474,(R u90 Z923 90)⟩,⟨Z1678,(R Z4887 u8 8),Z1678,Z1678⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z5486 u22 22),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨(R u109 Z3151 109),Z6426,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3491,Z6658,(R u65 Z126 65)⟩,⟨Z1093,(R Z4364 u22 22),(R Z7753 u64 64),Z1093⟩,⟨Z1943,Z5036,Z1943,Z1943⟩,⟨Z2663,Z5723,Z2663,Z2663⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),Z3694,Z6845,(R (R Z351 u79 79) u87 87)⟩,⟨(R (R u90 Z1354 90) u94 94),Z4652,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5280 u79 79),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u120 Z2867 120),Z5972,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u80 Z602 80),Z3880,(R Z7129 u31 31),(R u80 Z602 80)⟩,⟨Z1474,(R (R Z4814 u8 8) u87 87),Z1474,Z1474⟩,⟨Z2294,Z5400,Z2294,Z2294⟩,⟨Z2999,(R Z6168 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z982,Z4098,(R Z7535 u94 94),Z982⟩,⟨Z1769,(R Z4932 u79 79),Z1769,Z1769⟩,⟨(R u49 Z2505 49),(R Z5533 u87 87),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3208 u94 94),Z6470,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3321,Z6526,(R u65 Z19 65)⟩,⟨Z1003,(R Z4218 u79 79),(R (R Z7611 u31 31) u64 64),Z1003⟩,⟨(R u107 Z1827 107),(R Z4963 u22 22),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2529 49),(R Z5572 u87 87),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z177,Z3551,Z6734,Z177⟩,⟨Z1164,Z4517,(R (R Z7786 u64 64) u94 94),Z1164⟩,⟨Z2012,(R Z5206 u79 79),Z2012,Z2012⟩,⟨(R u113 Z2713 113),Z5765,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z455,Z3762,Z6871,Z455⟩,⟨Z1397,(R Z4741 u8 8),Z1397,Z1397⟩,⟨(R u43 Z2213 43),(R Z5320 u22 22),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u120 Z2887 120),(R Z6026 u64 64),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R Z3996 u8 8) u87 87),(R (R Z7264 u64 64) u94 94),(R (R Z746 u16 16) u47 47)⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z4850 u8 8),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u109 Z2323 109),(R Z5446 u22 22),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3074 u64 64),(R Z6348 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3375,(R Z6566 u64 64),(R u1 Z37 1)⟩,⟨Z1026,Z4280,(R Z7660 u31 31),Z1026⟩,⟨Z1859,Z4997,Z1859,Z1859⟩,⟨(R u49 Z2576 49),Z5670,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3598,Z6791,(R u1 Z195 1)⟩,⟨(R u120 Z1245 120),Z4563,(R Z7822 u64 64),(R u120 Z1245 120)⟩,⟨Z2047,(R (R Z5227 u79 79) u87 87),Z2047,Z2047⟩,⟨(R (R Z2760 u22 22) u56 56),Z5796,(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3811,(R Z6995 u70 70),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1422,(R (R Z4777 u8 8) u79 79),Z1422,Z1422⟩,⟨(R u107 Z2235 107),Z5358,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2946,(R (R Z6068 u70 70) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4021 u8 8),Z7429,(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R Z4870 u8 8),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z5468 u22 22),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3103,Z6396,Z3103,Z3103⟩⟩⟩,⟨⟨⟨Z88,Z3434,(R Z6604 u31 31),Z88⟩,⟨Z1042,(R Z4338 u22 22),(R Z7735 u94 94),Z1042⟩,⟨Z1888,Z5018,Z1888,Z1888⟩,⟨Z2642,Z5708,Z2642,Z2642⟩⟩,⟨⟨Z300,Z3639,Z6823,Z300⟩,⟨Z1299,Z4599,Z1299,Z1299⟩,⟨Z2082,(R Z5265 u79 79),Z2082,Z2082⟩,⟨Z2780,Z5835,Z2780,Z2780⟩⟩,⟨⟨Z579,Z3859,Z7078,Z579⟩,⟨Z1449,(R Z4797 u8 8),Z1449,Z1449⟩,⟨(R u43 Z2251 43),Z5379,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u90 Z2982 90),Z6116,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z932,(R Z4044 u8 8),Z7502,Z932⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z4895 u8 8),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u80 Z2480 80),(R Z5492 u22 22),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3176,Z6442,Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z139,Z3498,Z6676,Z139⟩,⟨Z1128,(R Z4385 u87 87),(R Z7758 u64 64),Z1128⟩,⟨Z1959,Z5044,Z1959,Z1959⟩,⟨Z2668,Z5736,Z2668,Z2668⟩⟩,⟨⟨Z386,Z3712,(R Z6849 u94 94),Z386⟩,⟨(R (R u90 Z1359 90) u94 94),Z4673,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5287 u79 79),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u120 Z2871 120),Z5984,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u80 Z608 80),Z3884,(R Z7141 u94 94),(R u80 Z608 80)⟩,⟨(R Z1490 u31 31),(R (R Z4818 u8 8) u87 87),(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u45 Z2301 45),Z5409,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R Z6204 u31 31),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨Z986,Z4103,(R Z7541 u31 31),Z986⟩,⟨Z1775,Z4940,Z1775,Z1775⟩,⟨(R u113 Z2509 113),(R Z5543 u87 87),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u47 47) 63) u64 64),Z6480,(R (R u63 (R (R Z3234 u31 31) u47 47) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u47 47) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,(R Z6540 u31 31),(R u65 Z23 65)⟩,⟨Z1007,(R Z4232 u79 79),Z7618,Z1007⟩,⟨Z1837,(R Z4970 u87 87),Z1837,Z1837⟩,⟨(R u113 Z2549 113),Z5653,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z182,Z3559,Z6743,Z182⟩,⟨Z1206,Z4530,(R Z7792 u94 94),Z1206⟩,⟨(R Z2020 u47 47),(R (R Z5212 u22 22) u79 79),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u113 Z2720 113),Z5771,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3767,Z6875,(R (R Z480 u14 14) u26 26)⟩,⟨Z1404,(R Z4745 u8 8),Z1404,Z1404⟩,⟨(R u43 Z2222 43),(R Z5325 u22 22),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u120 Z2891 120),(R Z6044 u70 70),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),(R Z4004 u8 8),Z7281,(R u80 (R u78 Z814 78) 80)⟩,⟨(R (R Z1619 u79 79) u87 87),(R Z4854 u8 8),(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u109 Z2327 109),(R Z5452 u22 22),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3079,Z6358,Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3382,(R Z6576 u94 94),(R u1 Z41 1)⟩,⟨Z1030,Z4294,(R (R Z7666 u31 31) u64 64),Z1030⟩,⟨Z1870,Z5003,Z1870,Z1870⟩,⟨(R u49 Z2588 49),Z5675,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3603,Z6800,(R u65 Z231 65)⟩,⟨(R Z1275 u26 26),Z4570,(R Z7839 u64 64),(R Z1275 u26 26)⟩,⟨Z2051,(R (R Z5233 u79 79) u87 87),Z2051,Z2051⟩,⟨Z2768,Z5802,Z2768,Z2768⟩⟩,⟨⟨(R u43 Z521 43),Z3817,(R (R (R Z7001 u31 31) u70 70) u94 94),(R u43 Z521 43)⟩,⟨Z1432,(R (R Z4782 u8 8) u79 79),Z1432,Z1432⟩,⟨(R u107 Z2239 107),Z5364,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2957,(R Z6076 u70 70),Z2957,Z2957⟩⟩,⟨⟨Z883,(R Z4026 u8 8),(R Z7452 u64 64),Z883⟩,⟨(R u80 Z1659 80),(R Z4876 u8 8),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u109 Z2363 109),(R Z5474 u22 22),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 Z3115 45),Z6404,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3460,(R Z6620 u31 31),(R u1 Z100 1)⟩,⟨(R Z1067 u22 22),(R Z4344 u22 22),(R Z7742 u31 31),(R Z1067 u22 22)⟩,⟨(R u45 Z1898 45),Z5023,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2651 u56 56),Z5712,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z318,Z3656,Z6833,Z318⟩,⟨(R u90 Z1337 90),Z4610,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2088,(R Z5270 u79 79),Z2088,Z2088⟩,⟨(R u63 Z2802 63),Z5845,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z588 u16 16),Z3864,Z7090,(R Z588 u16 16)⟩,⟨(R u90 Z1453 90),(R (R Z4803 u8 8) u22 22),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u107 Z2271 107),Z5384,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2986,Z6128,Z2986,Z2986⟩⟩,⟨⟨Z957,Z4077,Z7509,Z957⟩,⟨Z1742,(R (R Z4922 u22 22) u79 79),Z1742,Z1742⟩,⟨(R u49 Z2491 49),(R Z5500 u22 22),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3181 u64 64),Z6454,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨Z155,Z3506,(R Z6700 u64 64),Z155⟩,⟨(R Z1144 u70 70),(R Z4400 u87 87),(R Z7767 u64 64),(R Z1144 u70 70)⟩,⟨Z1970,Z5054,Z1970,Z1970⟩,⟨(R u120 Z2673 120),Z5744,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u80 Z396 80),Z3719,(R (R Z6855 u64 64) u94 94),(R u80 Z396 80)⟩,⟨(R Z1382 u31 31),Z4688,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨Z2175,(R Z5298 u79 79),Z2175,Z2175⟩,⟨(R u120 Z2875 120),Z5992,(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨(R u45 Z631 45),Z3910,(R Z7149 u31 31),(R u45 Z631 45)⟩,⟨Z1506,(R (R Z4823 u8 8) u87 87),Z1506,Z1506⟩,⟨(R u45 Z2310 45),(R (R Z5420 u22 22) u87 87),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 Z3019 43),Z6298,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z991,Z4114,Z7552,Z991⟩,⟨Z1781,Z4944,Z1781,Z1781⟩,⟨(R u113 Z2515 113),(R Z5548 u87 87),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u120 Z3301 120),(R Z6490 u64 64),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u120 Z3307 120),(R Z6504 u31 31),(R u1 Z4 1)⟩,⟨Z996,(R (R Z4194 u22 22) u79 79),(R Z7569 u94 94),Z996⟩,⟨(R u43 Z1793 43),(R Z4954 u22 22),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2522,(R Z5556 u87 87),Z2522,Z2522⟩⟩,⟨⟨(R Z166 u8 8),Z3524,(R Z6721 u70 70),(R Z166 u8 8)⟩,⟨Z1151,Z4478,(R (R (R Z7775 u31 31) u64 64) u94 94),Z1151⟩,⟨Z1990,(R Z5198 u79 79),Z1990,Z1990⟩,⟨(R u49 Z2686 49),Z5755,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z406,Z3739,(R Z6860 u31 31),Z406⟩,⟨Z1387,Z4724,Z1387,Z1387⟩,⟨Z2201,(R Z5310 u79 79),Z2201,Z2201⟩,⟨(R u120 Z2880 120),Z6005,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z3983 u8 8) u79 79),(R Z7166 u64 64),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1514 u94 94),(R Z4841 u8 8),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2315 109),(R (R Z5425 u22 22) u87 87),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3045 107),(R Z6320 u31 31),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3351,Z6552,(R u65 Z28 65)⟩,⟨Z1018,(R Z4248 u79 79),Z7647,Z1018⟩,⟨Z1847,(R Z4976 u87 87),Z1847,Z1847⟩,⟨(R u113 Z2554 113),Z5661,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z188,Z3578,Z6779,Z188⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),Z4544,(R Z7798 u31 31),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨Z2032,(R (R Z5217 u22 22) u79 79),Z2032,Z2032⟩,⟨Z2742,Z5780,Z2742,Z2742⟩⟩,⟨⟨(R u78 Z492 78),Z3793,(R (R Z6937 u70 70) u94 94),(R u78 Z492 78)⟩,⟨Z1411,(R (R (R Z4769 u8 8) u22 22) u79 79),Z1411,Z1411⟩,⟨(R u107 Z2227 107),(R Z5335 u87 87),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2921 113),(R Z6054 u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4011 u8 8),Z7405,(R u80 (R u78 Z819 78) 80)⟩,⟨(R (R (R Z1624 u79 79) u87 87) u127 127),(R Z4861 u8 8),(R (R (R Z1624 u79 79) u87 87) u127 127),(R (R (R Z1624 u79 79) u87 87) u127 127)⟩,⟨(R u45 Z2332 45),(R Z5458 u22 22),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3092,(R Z6372 u31 31),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3413,(R Z6588 u94 94),(R u65 Z63 65)⟩,⟨Z1035,(R Z4323 u22 22),(R Z7677 u64 64),Z1035⟩,⟨Z1878,Z5009,Z1878,Z1878⟩,⟨(R u113 Z2605 113),Z5691,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3618,Z6808,(R Z244 u70 70)⟩,⟨(R u90 Z1281 90),Z4580,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R (R Z2075 u8 8) u56 56),(R Z5253 u79 79),(R (R Z2075 u8 8) u56 56),(R (R Z2075 u8 8) u56 56)⟩,⟨(R u120 Z2773 120),Z5814,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u107 Z542 107),Z3842,(R Z7016 u70 70),(R u107 Z542 107)⟩,⟨(R u90 Z1441 90),(R Z4789 u8 8),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u43 Z2244 43),Z5370,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2970 u26 26),(R Z6086 u70 70),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u90 Z920 90),(R Z4031 u8 8),(R (R Z7460 u64 64) u94 94),(R u90 Z920 90)⟩,⟨(R u80 Z1670 80),(R Z4883 u8 8),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨Z2435,(R Z5482 u22 22),Z2435,Z2435⟩,⟨(R u109 Z3139 109),(R Z6418 u31 31),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3467,Z6638,(R u65 Z117 65)⟩,⟨(R Z1089 u87 87),(R Z4351 u22 22),Z7748,(R Z1089 u87 87)⟩,⟨(R u109 Z1930 109),Z5031,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2660 120),Z5719,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z3683,Z6842,(R (R Z347 u79 79) u87 87)⟩,⟨(R u90 Z1348 90),Z4628,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2097,(R Z5277 u79 79),Z2097,Z2097⟩,⟨(R u120 Z2816 120),(R Z5954 u70 70),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z593,Z3875,Z7112,Z593⟩,⟨Z1466,(R (R Z4808 u8 8) u22 22),Z1466,Z1466⟩,⟨(R u107 Z2276 107),Z5394,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u90 Z2991 90),Z6152,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z970,Z4088,Z7528,Z970⟩,⟨Z1755,(R Z4928 u79 79),Z1755,Z1755⟩,⟨(R u49 Z2497 49),(R Z5527 u87 87),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3205,Z6466,Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3318,Z6518,(R u1 Z12 1)⟩,⟨Z1000,(R Z4208 u79 79),(R Z7602 u94 94),Z1000⟩,⟨(R u107 Z1815 107),(R Z4958 u22 22),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2526 49),(R Z5563 u87 87),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z174,Z3546,(R Z6725 u70 70),Z174⟩,⟨Z1158,Z4496,(R (R Z7781 u64 64) u94 94),Z1158⟩,⟨(R Z1994 u70 70),(R Z5202 u79 79),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u49 Z2699 49),Z5761,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3759,(R Z6868 u64 64),(R u1 Z423 1)⟩,⟨Z1393,(R (R Z4737 u8 8) u87 87),Z1393,Z1393⟩,⟨Z2205,(R Z5317 u22 22),Z2205,Z2205⟩,⟨(R u120 Z2884 120),Z6014,(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R Z3992 u8 8) u22 22),Z7251,(R u80 (R u78 Z698 78) 80)⟩,⟨Z1518,(R Z4846 u8 8),Z1518,Z1518⟩,⟨(R u109 Z2320 109),(R Z5443 u22 22),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3056,Z6336,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3359,Z6560,(R u65 Z34 65)⟩,⟨Z1022,Z4270,(R Z7656 u94 94),Z1022⟩,⟨Z1854,Z4993,Z1854,Z1854⟩,⟨(R u113 Z2558 113),Z5666,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z192,Z3589,Z6788,Z192⟩,⟨Z1241,Z4556,(R Z7808 u31 31),Z1241⟩,⟨Z2043,(R (R Z5224 u79 79) u87 87),Z2043,Z2043⟩,⟨(R (R Z2757 u22 22) u56 56),Z5790,(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨(R u90 Z501 90),Z3799,(R (R Z6981 u64 64) u70 70),(R u90 Z501 90)⟩,⟨Z1419,(R (R Z4774 u8 8) u79 79),Z1419,Z1419⟩,⟨(R u107 Z2232 107),Z5353,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2934 113),(R Z6062 u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4015 u8 8),(R Z7410 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1647 u31 31) u64 64),(R Z4866 u8 8),(R (R Z1647 u31 31) u64 64),(R (R Z1647 u31 31) u64 64)⟩,⟨(R u109 Z2356 109),(R Z5465 u22 22),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3100,Z6386,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3420,(R Z6596 u94 94),(R u65 Z70 65)⟩,⟨Z1039,(R Z4331 u22 22),(R (R Z7704 u64 64) u94 94),Z1039⟩,⟨Z1885,Z5014,Z1885,Z1885⟩,⟨(R u113 Z2617 113),Z5699,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z3633,Z6819,(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨(R u90 Z1287 90),Z4596,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2079,(R Z5260 u79 79),Z2079,Z2079⟩,⟨Z2777,Z5826,Z2777,Z2777⟩⟩,⟨⟨(R u107 Z558 107),Z3848,Z7068,(R u107 Z558 107)⟩,⟨Z1446,(R Z4793 u8 8),Z1446,Z1446⟩,⟨(R u43 Z2248 43),Z5375,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2975,(R Z6096 u70 70),Z2975,Z2975⟩⟩,⟨⟨(R u90 Z924 90),(R Z4040 u8 8),(R Z7478 u64 64),(R u90 Z924 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z4889 u8 8),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z5488 u22 22),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨(R Z3153 u127 127),Z6430,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3493,Z6664,(R u65 Z127 65)⟩,⟨(R Z1094 u87 87),(R Z4376 u87 87),Z7754,(R Z1094 u87 87)⟩,⟨Z1949,Z5037,Z1949,Z1949⟩,⟨(R u120 Z2665 120),Z5727,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z3707,Z6846,(R (R Z352 u79 79) u87 87)⟩,⟨(R (R u90 Z1355 90) u94 94),Z4656,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5282 u79 79),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u120 Z2868 120),Z5974,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u80 Z603 80),Z3881,Z7130,(R u80 Z603 80)⟩,⟨(R Z1487 u31 31),(R (R Z4815 u8 8) u87 87),(R Z1487 u31 31),(R Z1487 u31 31)⟩,⟨(R u45 Z2298 45),Z5401,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u43 Z3002 43),Z6182,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z983 u87 87),Z4100,(R Z7536 u94 94),(R Z983 u87 87)⟩,⟨Z1770,(R Z4934 u79 79),Z1770,Z1770⟩,⟨(R u113 Z2506 113),(R Z5539 u87 87),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3209 u94 94),Z6472,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3322,(R Z6532 u64 64),(R u65 Z20 65)⟩,⟨Z1004,(R Z4220 u79 79),Z7612,Z1004⟩,⟨(R u107 Z1828 107),(R Z4964 u22 22),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2530 49),(R Z5575 u87 87),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z178,Z3553,Z6738,Z178⟩,⟨Z1167,Z4519,(R Z7787 u94 94),Z1167⟩,⟨Z2015,(R (R (R Z5208 u22 22) u79 79) u87 87),Z2015,Z2015⟩,⟨(R u113 Z2714 113),Z5766,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z459,Z3763,Z6872,Z459⟩,⟨Z1398,(R Z4742 u8 8),Z1398,Z1398⟩,⟨(R u43 Z2214 43),(R Z5321 u22 22),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u120 Z2888 120),(R Z6028 u64 64),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R Z4001 u8 8),Z7278,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z4851 u8 8),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2324 109),(R Z5448 u22 22),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3075 u64 64),Z6350,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3376,(R Z6568 u64 64),(R u1 Z38 1)⟩,⟨Z1027,Z4284,(R Z7661 u31 31),Z1027⟩,⟨Z1862,Z4999,Z1862,Z1862⟩,⟨(R u49 Z2577 49),Z5672,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3599,(R Z6792 u64 64),(R u1 Z200 1)⟩,⟨(R u120 Z1246 120),Z4564,(R Z7829 u64 64),(R u120 Z1246 120)⟩,⟨Z2048,(R (R Z5229 u79 79) u87 87),Z2048,Z2048⟩,⟨(R u120 Z2762 120),Z5797,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u90 Z505 90),Z3813,(R Z6996 u70 70),(R u90 Z505 90)⟩,⟨Z1423,(R (R Z4778 u8 8) u79 79),Z1423,Z1423⟩,⟨(R u107 Z2236 107),Z5360,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2947,(R (R Z6070 u31 31) u70 70),Z2947,Z2947⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4023 u8 8),(R Z7433 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1656,(R Z4871 u8 8),Z1656,Z1656⟩,⟨(R u109 Z2360 109),(R Z5470 u22 22),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3104,(R Z6398 u64 64),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3436,(R Z6608 u31 31),(R u1 Z89 1)⟩,⟨(R Z1063 u22 22),(R Z4340 u22 22),(R Z7737 u94 94),(R Z1063 u22 22)⟩,⟨Z1889,Z5019,Z1889,Z1889⟩,⟨Z2648,Z5709,Z2648,Z2648⟩⟩,⟨⟨Z314,Z3641,Z6824,Z314⟩,⟨Z1306,Z4600,Z1306,Z1306⟩,⟨(R u120 Z2083 120),(R Z5266 u79 79),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨Z2785,Z5838,Z2785,Z2785⟩⟩,⟨⟨Z585,Z3860,Z7079,Z585⟩,⟨(R u90 Z1450 90),(R (R (R Z4799 u8 8) u22 22) u87 87),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u43 Z2252 43),Z5380,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2983,Z6118,Z2983,Z2983⟩⟩,⟨⟨Z936,(R Z4056 u79 79),(R Z7503 u94 94),Z936⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z4896 u8 8),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u80 Z2481 80),(R Z5494 u22 22),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3177,(R Z6446 u64 64),Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z141,Z3500,Z6682,Z141⟩,⟨Z1134,(R Z4388 u87 87),Z7759,Z1134⟩,⟨Z1962,Z5045,Z1962,Z1962⟩,⟨Z2669,Z5738,Z2669,Z2669⟩⟩,⟨⟨(R u80 Z387 80),Z3713,(R Z6850 u94 94),(R u80 Z387 80)⟩,⟨Z1360,Z4675,Z1360,Z1360⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5289 u79 79),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u120 Z2872 120),Z5986,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u80 Z610 80),Z3885,(R Z7142 u94 94),(R u80 Z610 80)⟩,⟨(R Z1492 u31 31),(R (R Z4819 u8 8) u87 87),(R Z1492 u31 31),(R Z1492 u31 31)⟩,⟨(R u45 Z2307 45),Z5410,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u43 Z3015 43),Z6209,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z988 u87 87),Z4104,(R Z7543 u31 31),(R Z988 u87 87)⟩,⟨Z1778,Z4941,Z1778,Z1778⟩,⟨(R u113 Z2511 113),(R Z5544 u87 87),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u47 47) 63) u64 64),Z6484,(R (R u63 (R (R Z3235 u31 31) u47 47) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u47 47) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3326,Z6542,(R u65 Z24 65)⟩,⟨Z1008,(R Z4234 u79 79),(R Z7631 u64 64),Z1008⟩,⟨Z1840,(R Z4971 u87 87),Z1840,Z1840⟩,⟨(R u113 Z2550 113),Z5654,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z184,Z3560,(R Z6747 u64 64),Z184⟩,⟨(R (R Z1222 u8 8) u22 22),Z4533,(R (R Z7793 u64 64) u94 94),(R (R Z1222 u8 8) u22 22)⟩,⟨(R Z2021 u47 47),(R (R Z5213 u22 22) u79 79),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u113 Z2725 113),Z5772,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3769,(R Z6877 u64 64),(R (R Z484 u14 14) u26 26)⟩,⟨Z1407,(R Z4746 u8 8),Z1407,Z1407⟩,⟨(R u43 Z2223 43),(R Z5328 u87 87),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u120 Z2892 120),(R Z6046 u70 70),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R Z4005 u8 8),(R Z7282 u64 64),(R u80 (R u78 Z815 78) 80)⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z4856 u8 8),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u109 Z2328 109),(R Z5454 u22 22),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3083,Z6362,Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3385,(R Z6580 u94 94),(R u1 Z42 1)⟩,⟨Z1031,Z4296,Z7667,Z1031⟩,⟨Z1873,Z5004,Z1873,Z1873⟩,⟨(R u49 Z2591 49),Z5677,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3613,Z6801,(R u65 Z232 65)⟩,⟨(R Z1276 u26 26),Z4571,(R Z7841 u64 64),(R Z1276 u26 26)⟩,⟨Z2054,(R Z5247 u79 79),Z2054,Z2054⟩,⟨Z2769,Z5804,Z2769,Z2769⟩⟩,⟨⟨(R u43 Z522 43),Z3823,(R (R Z7005 u70 70) u94 94),(R u43 Z522 43)⟩,⟨Z1433,(R (R Z4784 u8 8) u22 22),Z1433,Z1433⟩,⟨(R u107 Z2240 107),Z5365,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2958,(R Z6078 u70 70),Z2958,Z2958⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z4027 u8 8),(R Z7455 u94 94),(R (R Z904 u22 22) u26 26)⟩,⟨Z1660,(R Z4877 u8 8),Z1660,Z1660⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5476 u22 22),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u63 (R u45 Z3117 45) 63),Z6406,(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3462,(R Z6624 u31 31),(R u1 Z101 1)⟩,⟨Z1076,(R Z4346 u22 22),(R Z7743 u31 31),Z1076⟩,⟨(R u45 Z1899 45),Z5024,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2652,Z5714,Z2652,Z2652⟩⟩,⟨⟨Z320,Z3660,Z6834,Z320⟩,⟨(R u90 Z1341 90),Z4612,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u120 Z2089 120),(R Z5271 u79 79),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u63 Z2804 63),Z5854,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z589,Z3866,Z7092,Z589⟩,⟨(R u90 Z1454 90),(R (R Z4804 u8 8) u22 22),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u107 Z2272 107),Z5385,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u90 Z2987 90),Z6132,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z958,Z4078,(R Z7511 u64 64),Z958⟩,⟨Z1743,(R (R Z4923 u79 79) u87 87),Z1743,Z1743⟩,⟨(R u49 Z2492 49),(R Z5501 u22 22),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3182 u64 64),Z6456,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨Z156,Z3517,(R Z6712 u64 64),Z156⟩,⟨(R (R Z1145 u70 70) u94 94),(R Z4404 u87 87),(R (R Z7769 u31 31) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1972,(R (R Z5193 u22 22) u79 79),Z1972,Z1972⟩,⟨Z2674,Z5745,Z2674,Z2674⟩⟩,⟨⟨(R u80 Z397 80),Z3722,(R Z6856 u31 31),(R u80 Z397 80)⟩,⟨(R Z1383 u31 31),Z4700,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨Z2176,(R Z5300 u79 79),Z2176,Z2176⟩,⟨(R u120 Z2876 120),(R Z5994 u94 94),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u45 Z633 45),(R Z3918 u87 87),(R (R Z7151 u31 31) u64 64),(R u45 Z633 45)⟩,⟨Z1507,(R (R Z4824 u8 8) u87 87),Z1507,Z1507⟩,⟨(R u45 Z2311 45),(R (R Z5421 u22 22) u87 87),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3028 107),Z6304,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z992,Z4116,(R Z7556 u64 64),Z992⟩,⟨Z1782,Z4946,Z1782,Z1782⟩,⟨(R u113 Z2516 113),(R Z5549 u87 87),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3302,(R Z6492 u64 64),Z3302,Z3302⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u120 Z3308 120),Z6506,(R u1 Z8 1)⟩,⟨Z997,(R (R Z4196 u22 22) u79 79),(R Z7577 u64 64),Z997⟩,⟨(R u43 Z1801 43),(R Z4955 u22 22),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2523 49),(R Z5557 u87 87),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z167 u8 8),Z3525,(R (R Z6722 u70 70) u94 94),(R Z167 u8 8)⟩,⟨Z1152,Z4480,(R Z7776 u94 94),Z1152⟩,⟨(R Z1991 u70 70),(R Z5199 u79 79),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u49 Z2687 49),Z5756,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3741,(R (R Z6862 u31 31) u64 64),(R u1 Z411 1)⟩,⟨Z1388,(R (R Z4734 u8 8) u79 79),Z1388,Z1388⟩,⟨Z2202,(R (R Z5313 u22 22) u87 87),Z2202,Z2202⟩,⟨(R u120 Z2881 120),Z6006,(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z3984 u8 8) u79 79),(R Z7171 u64 64),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1515 u94 94),(R Z4842 u8 8),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2316 109),(R (R Z5426 u22 22) u87 87),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3047 u127 127),Z6324,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3352,Z6554,(R u65 Z29 65)⟩,⟨Z1019,(R Z4254 u22 22),(R Z7651 u64 64),Z1019⟩,⟨Z1849,(R Z4977 u87 87),Z1849,Z1849⟩,⟨(R u113 Z2555 113),Z5663,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z189,Z3579,Z6781,Z189⟩,⟨Z1238,Z4545,(R (R Z7802 u31 31) u64 64),Z1238⟩,⟨Z2034,(R (R Z5219 u22 22) u79 79),Z2034,Z2034⟩,⟨Z2751,Z5781,Z2751,Z2751⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3794,(R Z6949 u70 70),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1412,(R (R (R Z4770 u8 8) u79 79) u87 87),Z1412,Z1412⟩,⟨(R u107 Z2228 107),(R Z5337 u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2924 113),(R Z6056 u70 70),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u80 Z820 80),(R Z4012 u8 8),Z7406,(R u80 Z820 80)⟩,⟨Z1625,(R Z4862 u8 8),Z1625,Z1625⟩,⟨(R u45 Z2334 45),(R Z5459 u22 22),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3096,Z6374,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3415,(R Z6590 u94 94),(R u65 Z64 65)⟩,⟨Z1036,(R Z4326 u22 22),(R Z7684 u64 64),Z1036⟩,⟨Z1879,Z5010,Z1879,Z1879⟩,⟨(R u113 Z2612 113),Z5693,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z3619,Z6811,(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨(R u90 Z1283 90),Z4582,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2076,(R Z5256 u79 79),Z2076,Z2076⟩,⟨(R u120 Z2774 120),Z5817,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u107 Z547 107),Z3843,(R (R Z7021 u64 64) u70 70),(R u107 Z547 107)⟩,⟨(R u90 Z1442 90),(R Z4790 u8 8),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2245 43),Z5371,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z2971 u26 26),(R Z6088 u70 70),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z921,(R Z4032 u8 8),(R Z7463 u31 31),Z921⟩,⟨(R u80 Z1671 80),(R Z4884 u8 8),(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z5483 u22 22),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨(R u109 Z3141 109),(R Z6420 u31 31),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3488,Z6646,(R u65 Z118 65)⟩,⟨(R Z1090 u87 87),(R Z4352 u22 22),Z7749,(R Z1090 u87 87)⟩,⟨(R u109 Z1931 109),Z5033,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2661 120),Z5720,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z349 u87 87),Z3684,Z6843,(R Z349 u87 87)⟩,⟨(R u90 Z1349 90),Z4632,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2102,(R Z5278 u79 79),Z2102,Z2102⟩,⟨(R u120 Z2819 120),(R Z5956 u70 70),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u80 Z597 80),Z3876,Z7115,(R u80 Z597 80)⟩,⟨Z1471,(R (R Z4810 u8 8) u22 22),Z1471,Z1471⟩,⟨(R u107 Z2277 107),Z5395,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u90 Z2992 90),Z6160,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z971,Z4092,(R Z7530 u64 64),Z971⟩,⟨Z1756,(R Z4929 u79 79),Z1756,Z1756⟩,⟨(R u49 Z2499 49),(R Z5530 u87 87),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3206 u94 94),Z6468,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3319,Z6522,(R u1 Z14 1)⟩,⟨Z1001,(R Z4212 u79 79),(R (R Z7604 u64 64) u94 94),Z1001⟩,⟨(R u107 Z1818 107),(R Z4960 u22 22),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2527 49),(R Z5564 u87 87),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z175,Z3547,(R Z6726 u70 70),Z175⟩,⟨Z1160,Z4514,(R Z7782 u94 94),Z1160⟩,⟨(R Z1995 u70 70),(R Z5203 u79 79),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u49 Z2700 49),Z5762,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3760,Z6869,(R u65 Z434 65)⟩,⟨Z1394,(R Z4739 u8 8),Z1394,Z1394⟩,⟨Z2206,(R Z5318 u22 22),Z2206,Z2206⟩,⟨(R u120 Z2885 120),Z6016,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z3993 u8 8) u87 87),(R Z7259 u94 94),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1523,(R Z4847 u8 8),Z1523,Z1523⟩,⟨(R u109 Z2321 109),(R Z5444 u22 22),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3067,Z6340,Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z35,Z3372,Z6562,Z35⟩,⟨Z1024,Z4271,(R Z7657 u94 94),Z1024⟩,⟨Z1856,Z4994,Z1856,Z1856⟩,⟨Z2574,Z5667,Z2574,Z2574⟩⟩,⟨⟨Z193,Z3591,Z6789,Z193⟩,⟨(R u120 Z1242 120),Z4560,(R Z7809 u31 31),(R u120 Z1242 120)⟩,⟨Z2044,(R (R Z5225 u79 79) u87 87),Z2044,Z2044⟩,⟨(R (R Z2758 u22 22) u56 56),Z5791,(R (R Z2758 u22 22) u56 56),(R (R Z2758 u22 22) u56 56)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3800,(R (R Z6993 u31 31) u70 70),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1420,(R (R Z4775 u8 8) u79 79),Z1420,Z1420⟩,⟨(R u107 Z2233 107),Z5356,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2937 113),(R Z6064 u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4019 u8 8),Z7424,(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1648 u16 16) u31 31) u64 64),(R Z4868 u8 8),(R (R (R Z1648 u16 16) u31 31) u64 64),(R (R (R Z1648 u16 16) u31 31) u64 64)⟩,⟨(R u109 Z2357 109),(R Z5466 u22 22),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3101,Z6388,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3432,(R (R Z6598 u64 64) u94 94),(R u65 Z71 65)⟩,⟨Z1040,(R Z4332 u22 22),(R (R Z7711 u31 31) u64 64),Z1040⟩,⟨Z1886,Z5015,Z1886,Z1886⟩,⟨Z2626,Z5700,Z2626,Z2626⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3635,(R Z6821 u31 31),(R (R Z272 u14 14) u22 22)⟩,⟨Z1292,Z4597,Z1292,Z1292⟩,⟨Z2080,(R Z5262 u79 79),Z2080,Z2080⟩,⟨Z2778,Z5829,Z2778,Z2778⟩⟩,⟨⟨(R Z559 u79 79),Z3854,Z7076,(R Z559 u79 79)⟩,⟨Z1447,(R Z4794 u8 8),Z1447,Z1447⟩,⟨(R u43 Z2249 43),Z5376,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u90 Z2976 90),(R (R Z6100 u64 64) u70 70),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u90 Z926 90),(R Z4042 u8 8),Z7480,(R u90 Z926 90)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z4891 u8 8),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z5489 u22 22),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3158,Z6434,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3495,(R Z6670 u64 64),(R u65 Z128 65)⟩,⟨Z1122,(R Z4380 u87 87),Z7755,Z1122⟩,⟨Z1955,Z5040,Z1955,Z1955⟩,⟨(R u120 Z2666 120),Z5730,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u80 Z384 80),Z3708,(R Z6847 u64 64),(R u80 Z384 80)⟩,⟨(R (R u90 Z1356 90) u94 94),Z4664,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5283 u79 79),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u120 Z2869 120),Z5976,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u80 Z604 80),Z3882,Z7132,(R u80 Z604 80)⟩,⟨(R Z1488 u31 31),(R (R Z4816 u8 8) u87 87),(R Z1488 u31 31),(R Z1488 u31 31)⟩,⟨(R u45 Z2299 45),Z5405,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u63 (R u43 Z3005 43) 63),Z6188,(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R Z984 u87 87),Z4101,(R (R Z7538 u64 64) u94 94),(R Z984 u87 87)⟩,⟨Z1771,(R Z4935 u79 79),Z1771,Z1771⟩,⟨(R u113 Z2507 113),(R Z5540 u87 87),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3210 u94 94),Z6476,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3323,(R Z6534 u94 94),(R u65 Z21 65)⟩,⟨Z1005,(R Z4224 u79 79),Z7613,Z1005⟩,⟨(R u107 Z1830 107),(R Z4968 u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2531 49),(R Z5578 u87 87),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z179,Z3555,Z6741,Z179⟩,⟨(R Z1173 u31 31),Z4522,(R (R Z7790 u64 64) u94 94),(R Z1173 u31 31)⟩,⟨(R Z2017 u47 47),(R (R Z5210 u22 22) u79 79),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u113 Z2718 113),Z5768,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z463,Z3764,(R Z6873 u64 64),Z463⟩,⟨Z1401,(R Z4743 u8 8),Z1401,Z1401⟩,⟨(R u43 Z2217 43),(R Z5322 u22 22),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u120 Z2889 120),(R Z6032 u70 70),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R Z4002 u8 8),Z7279,(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z4852 u8 8),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2325 109),(R Z5449 u22 22),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3077 u64 64),Z6354,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3378,(R (R Z6572 u31 31) u94 94),(R u1 Z39 1)⟩,⟨Z1028,Z4288,(R Z7662 u31 31),Z1028⟩,⟨Z1863,Z5000,Z1863,Z1863⟩,⟨(R u49 Z2578 49),Z5673,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3601,Z6794,(R u1 Z206 1)⟩,⟨(R Z1248 u87 87),Z4568,(R Z7831 u64 64),(R Z1248 u87 87)⟩,⟨Z2049,(R (R Z5230 u79 79) u87 87),Z2049,Z2049⟩,⟨(R u120 Z2763 120),Z5799,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z512,Z3814,(R Z6997 u70 70),Z512⟩,⟨Z1430,(R (R Z4779 u8 8) u79 79),Z1430,Z1430⟩,⟨(R u107 Z2237 107),Z5361,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2949,(R (R Z6072 u31 31) u70 70),Z2949,Z2949⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4024 u8 8),(R Z7445 u31 31),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1657 80),(R Z4873 u8 8),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u109 Z2361 109),(R Z5471 u22 22),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3105,(R Z6400 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3437,(R Z6612 u31 31),(R u1 Z91 1)⟩,⟨(R Z1064 u22 22),(R Z4341 u22 22),(R (R Z7740 u64 64) u94 94),(R Z1064 u22 22)⟩,⟨Z1890,Z5021,Z1890,Z1890⟩,⟨(R Z2649 u56 56),Z5710,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z315,Z3642,(R Z6828 u64 64),Z315⟩,⟨(R u90 Z1335 90),Z4602,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u120 Z2085 120),(R Z5268 u79 79),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z2787,Z5841,Z2787,Z2787⟩⟩,⟨⟨(R Z586 u16 16),Z3861,(R Z7086 u94 94),(R Z586 u16 16)⟩,⟨(R u90 Z1451 90),(R (R Z4801 u8 8) u22 22),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2269 107),Z5382,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2984,Z6124,Z2984,Z2984⟩⟩,⟨⟨Z941,Z4060,(R Z7504 u31 31),Z941⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z4901 u8 8),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2482,(R Z5496 u22 22),Z2482,Z2482⟩,⟨(R Z3179 u64 64),Z6450,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨Z149,Z3501,(R Z6688 u64 64),Z149⟩,⟨(R (R Z1142 u70 70) u94 94),(R Z4392 u87 87),(R Z7762 u64 64),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1964,Z5048,Z1964,Z1964⟩,⟨(R u120 Z2671 120),Z5740,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u80 Z388 80),Z3715,(R Z6851 u94 94),(R u80 Z388 80)⟩,⟨Z1362,Z4676,Z1362,Z1362⟩,⟨Z2155,(R Z5290 u79 79),Z2155,Z2155⟩,⟨(R u120 Z2873 120),Z5988,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z615,Z3886,(R (R Z7144 u64 64) u94 94),Z615⟩,⟨Z1503,(R (R Z4820 u8 8) u87 87),Z1503,Z1503⟩,⟨(R u45 Z2308 45),Z5415,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R Z6232 u64 64),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨Z989,Z4112,(R (R Z7545 u31 31) u64 64),Z989⟩,⟨Z1779,Z4942,Z1779,Z1779⟩,⟨(R u113 Z2512 113),(R Z5545 u87 87),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R u63 (R (R Z3236 u31 31) u47 47) 63) u64 64),Z6486,(R (R u63 (R (R Z3236 u31 31) u47 47) 63) u64 64),(R (R u63 (R (R Z3236 u31 31) u47 47) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,Z6544,(R u65 Z25 65)⟩,⟨Z1009,(R Z4236 u79 79),Z7640,Z1009⟩,⟨Z1841,(R Z4972 u87 87),Z1841,Z1841⟩,⟨(R u113 Z2551 113),Z5655,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z185,Z3561,Z6754,Z185⟩,⟨(R (R Z1223 u22 22) u56 56),Z4534,(R (R Z7795 u64 64) u94 94),(R (R Z1223 u22 22) u56 56)⟩,⟨(R Z2022 u47 47),(R (R Z5214 u22 22) u79 79),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u113 Z2726 113),Z5774,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3771,(R Z6882 u64 64),(R (R Z485 u14 14) u26 26)⟩,⟨Z1408,(R Z4748 u8 8),Z1408,Z1408⟩,⟨(R u43 Z2224 43),(R Z5329 u87 87),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2893,(R Z6048 u70 70),Z2893,Z2893⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R Z4007 u8 8),Z7399,(R u80 (R u78 Z816 78) 80)⟩,⟨(R (R Z1621 u79 79) u127 127),(R Z4857 u8 8),(R (R Z1621 u79 79) u127 127),(R (R Z1621 u79 79) u127 127)⟩,⟨Z2329,(R Z5455 u22 22),Z2329,Z2329⟩,⟨Z3089,Z6364,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3388,(R Z6582 u94 94),(R u1 Z43 1)⟩,⟨Z1032,(R (R Z4313 u22 22) u87 87),Z7668,Z1032⟩,⟨Z1875,Z5005,Z1875,Z1875⟩,⟨(R u113 Z2602 113),Z5678,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3614,Z6802,(R u65 Z233 65)⟩,⟨(R Z1278 u26 26),Z4572,(R Z7842 u64 64),(R Z1278 u26 26)⟩,⟨Z2060,(R Z5248 u79 79),Z2060,Z2060⟩,⟨Z2770,Z5805,Z2770,Z2770⟩⟩,⟨⟨(R u43 Z525 43),Z3825,(R (R (R Z7008 u64 64) u70 70) u94 94),(R u43 Z525 43)⟩,⟨(R Z1434 u26 26),(R (R Z4785 u8 8) u87 87),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2241 107),Z5366,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2960,(R Z6080 u70 70),Z2960,Z2960⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z4028 u8 8),(R Z7456 u94 94),(R (R Z905 u22 22) u26 26)⟩,⟨(R u80 Z1661 80),(R Z4878 u8 8),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z5478 u22 22),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u63 (R u45 Z3119 45) 63),Z6408,(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3463,(R (R Z6628 u31 31) u64 64),(R u1 Z104 1)⟩,⟨Z1077,(R Z4348 u22 22),(R Z7744 u31 31),Z1077⟩,⟨(R u109 Z1918 109),Z5026,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2653 u56 56),Z5715,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R Z323 u8 8),Z3672,(R Z6839 u94 94),(R Z323 u8 8)⟩,⟨(R u90 Z1342 90),Z4616,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u120 Z2091 120),(R Z5272 u79 79),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u63 Z2805 63),Z5855,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z590 u16 16),Z3868,(R Z7098 u94 94),(R Z590 u16 16)⟩,⟨(R u90 Z1455 90),(R (R Z4805 u8 8) u22 22),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2273 107),Z5387,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u90 Z2988 90),(R Z6134 u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z959,Z4079,(R Z7523 u31 31),Z959⟩,⟨Z1748,(R Z4925 u79 79),Z1748,Z1748⟩,⟨(R u49 Z2493 49),(R Z5506 u22 22),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3184 u64 64),(R Z6458 u94 94),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨Z161,Z3519,(R Z6716 u70 70),Z161⟩,⟨(R (R Z1146 u70 70) u94 94),(R Z4412 u87 87),(R (R Z7770 u31 31) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1980,(R (R Z5194 u79 79) u87 87),Z1980,Z1980⟩,⟨Z2678,Z5750,Z2678,Z2678⟩⟩,⟨⟨Z398,Z3733,(R Z6857 u31 31),Z398⟩,⟨Z1384,Z4701,Z1384,Z1384⟩,⟨Z2177,(R Z5301 u79 79),Z2177,Z2177⟩,⟨(R u120 Z2877 120),(R Z5996 u94 94),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u45 Z634 45),(R Z3974 u8 8),Z7152,(R u45 Z634 45)⟩,⟨Z1509,(R Z4838 u8 8),Z1509,Z1509⟩,⟨(R (R u45 Z2312 45) u47 47),(R (R Z5422 u22 22) u87 87),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R u107 Z3033 107),Z6308,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z993,(R Z4189 u79 79),Z7557,Z993⟩,⟨Z1784,Z4947,Z1784,Z1784⟩,⟨(R u113 Z2517 113),(R Z5552 u87 87),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3303,Z6494,Z3303,Z3303⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3313 u127 127),Z6514,(R u1 Z9 1)⟩,⟨Z998,(R (R Z4200 u79 79) u87 87),(R Z7596 u64 64),Z998⟩,⟨(R u43 Z1802 43),(R Z4956 u22 22),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2524 49),(R Z5560 u87 87),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z172,Z3540,(R (R Z6723 u31 31) u70 70),Z172⟩,⟨Z1154,Z4488,(R Z7777 u94 94),Z1154⟩,⟨(R Z1992 u70 70),(R Z5200 u79 79),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u49 Z2688 49),Z5758,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3756,Z6863,(R u1 Z414 1)⟩,⟨Z1391,(R Z4735 u8 8),Z1391,Z1391⟩,⟨Z2203,(R Z5315 u22 22),Z2203,Z2203⟩,⟨(R u120 Z2882 120),Z6008,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u109 Z663 109),(R Z3986 u8 8),Z7209,(R u109 Z663 109)⟩,⟨(R Z1516 u94 94),(R Z4843 u8 8),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2317 109),(R (R Z5428 u22 22) u87 87),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3052,Z6328,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3353,Z6556,(R u65 Z30 65)⟩,⟨Z1020,Z4266,(R (R Z7652 u31 31) u94 94),Z1020⟩,⟨Z1850,Z4991,Z1850,Z1850⟩,⟨(R u113 Z2556 113),Z5664,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z190,Z3582,Z6783,Z190⟩,⟨Z1239,Z4547,(R Z7803 u31 31),Z1239⟩,⟨Z2035,(R (R Z5220 u22 22) u79 79),Z2035,Z2035⟩,⟨(R Z2755 u56 56),Z5786,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u78 Z498 78),Z3795,(R (R Z6950 u70 70) u94 94),(R u78 Z498 78)⟩,⟨Z1413,(R (R Z4772 u8 8) u79 79),Z1413,Z1413⟩,⟨(R u107 Z2229 107),(R Z5338 u87 87),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2928 113),(R Z6058 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R Z828 u79 79) 80),(R Z4013 u8 8),Z7407,(R u80 (R Z828 u79 79) 80)⟩,⟨Z1636,(R Z4863 u8 8),Z1636,Z1636⟩,⟨(R u45 Z2335 45),(R Z5461 u22 22),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3097,Z6378,Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3417,(R Z6592 u94 94),(R u65 Z65 65)⟩,⟨Z1037,(R Z4329 u22 22),(R Z7696 u64 64),Z1037⟩,⟨Z1882,Z5012,Z1882,Z1882⟩,⟨(R u113 Z2614 113),Z5695,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3620,Z6812,(R (R Z269 u8 8) u14 14)⟩,⟨(R u90 Z1284 90),Z4589,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2077,(R Z5258 u79 79),Z2077,Z2077⟩,⟨(R u120 Z2775 120),Z5823,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u107 Z548 107),Z3845,(R (R Z7026 u64 64) u70 70),(R u107 Z548 107)⟩,⟨(R u90 Z1443 90),(R Z4791 u8 8),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2246 43),Z5373,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z2972 u26 26),(R Z6092 u70 70),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z922,(R Z4038 u8 8),(R (R Z7467 u31 31) u64 64),Z922⟩,⟨(R Z1673 u94 94),(R Z4886 u8 8),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z5485 u22 22),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨(R u109 Z3150 109),Z6422,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3489,(R Z6650 u64 64),(R u65 Z125 65)⟩,⟨(R Z1091 u87 87),(R Z4362 u22 22),Z7750,(R Z1091 u87 87)⟩,⟨Z1939,Z5034,Z1939,Z1939⟩,⟨Z2662,Z5722,Z2662,Z2662⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),Z3690,Z6844,(R (R Z350 u79 79) u87 87)⟩,⟨(R u90 Z1353 90),Z4640,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5279 u79 79),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2839 u87 87) u127 127),Z5960,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z599,Z3878,Z7125,Z599⟩,⟨Z1472,(R (R Z4811 u8 8) u22 22),Z1472,Z1472⟩,⟨(R u107 Z2278 107),Z5398,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2993,Z6164,Z2993,Z2993⟩⟩,⟨⟨Z972,Z4096,(R Z7534 u94 94),Z972⟩,⟨Z1768,(R Z4931 u79 79),Z1768,Z1768⟩,⟨(R u49 Z2502 49),(R Z5532 u87 87),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3207 u94 94),Z6469,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3320,Z6524,(R u1 Z18 1)⟩,⟨Z1002,(R Z4216 u79 79),(R Z7609 u31 31),Z1002⟩,⟨(R u107 Z1819 107),(R Z4961 u22 22),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2528 49),(R Z5567 u87 87),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z176,Z3550,Z6733,Z176⟩,⟨Z1161,Z4516,(R Z7783 u94 94),Z1161⟩,⟨Z2006,(R Z5205 u79 79),Z2006,Z2006⟩,⟨(R u113 Z2708 113),Z5763,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3761,Z6870,(R u65 Z440 65)⟩,⟨Z1395,(R Z4740 u8 8),Z1395,Z1395⟩,⟨(R u43 Z2212 43),(R Z5319 u22 22),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u120 Z2886 120),Z6022,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R Z3995 u8 8) u87 87),(R Z7261 u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z4849 u8 8),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2322 109),(R Z5445 u22 22),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3073 u64 64),Z6344,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3373,Z6564,(R u1 Z36 1)⟩,⟨Z1025,Z4277,(R (R Z7659 u64 64) u94 94),Z1025⟩,⟨Z1858,Z4996,Z1858,Z1858⟩,⟨Z2575,Z5669,Z2575,Z2575⟩⟩,⟨⟨Z194,Z3595,Z6790,Z194⟩,⟨(R u120 Z1243 120),Z4561,(R (R Z7811 u31 31) u64 64),(R u120 Z1243 120)⟩,⟨Z2046,(R (R Z5226 u79 79) u87 87),Z2046,Z2046⟩,⟨(R Z2759 u22 22),Z5793,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u78 Z503 78),Z3810,(R Z6994 u70 70),(R u78 Z503 78)⟩,⟨Z1421,(R (R Z4776 u8 8) u79 79),Z1421,Z1421⟩,⟨(R u107 Z2234 107),Z5357,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2942,(R (R Z6066 u70 70) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4020 u8 8),(R Z7426 u31 31),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1649 u16 16) u31 31) u64 64),(R Z4869 u8 8),(R (R (R Z1649 u16 16) u31 31) u64 64),(R (R (R Z1649 u16 16) u31 31) u64 64)⟩,⟨(R u109 Z2358 109),(R Z5467 u22 22),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3102,Z6394,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3433,(R (R Z6600 u64 64) u94 94),(R Z87 u70 70)⟩,⟨Z1041,(R Z4334 u22 22),(R (R Z7733 u31 31) u94 94),Z1041⟩,⟨Z1887,Z5016,Z1887,Z1887⟩,⟨Z2628,Z5705,Z2628,Z2628⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z3637,Z6822,(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨Z1293,Z4598,Z1293,Z1293⟩,⟨(R u120 Z2081 120),(R Z5263 u79 79),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2779,Z5830,Z2779,Z2779⟩⟩,⟨⟨Z565,Z3858,Z7077,Z565⟩,⟨Z1448,(R Z4796 u8 8),Z1448,Z1448⟩,⟨(R u43 Z2250 43),Z5377,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u90 Z2979 90),Z6112,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u90 Z927 90),(R Z4043 u8 8),(R Z7492 u94 94),(R u90 Z927 90)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z4892 u8 8),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u80 Z2479 80),(R Z5491 u22 22),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3165,Z6438,Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3496,Z6674,(R u65 Z130 65)⟩,⟨Z1125,(R Z4384 u87 87),Z7757,Z1125⟩,⟨Z1956,Z5042,Z1956,Z1956⟩,⟨(R u120 Z2667 120),Z5733,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z385,Z3710,(R (R Z6848 u31 31) u94 94),Z385⟩,⟨(R (R u90 Z1358 90) u94 94),Z4668,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5286 u79 79),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u120 Z2870 120),Z5978,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z605,Z3883,(R Z7140 u94 94),Z605⟩,⟨(R Z1489 u31 31),(R (R Z4817 u8 8) u87 87),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u45 Z2300 45),Z5406,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3009 43),(R Z6198 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z985 u87 87),Z4102,(R Z7539 u31 31),(R Z985 u87 87)⟩,⟨Z1772,(R Z4937 u22 22),Z1772,Z1772⟩,⟨(R u113 Z2508 113),(R Z5542 u87 87),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),Z6478,(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3324,(R Z6536 u94 94),(R u65 Z22 65)⟩,⟨Z1006,(R Z4228 u79 79),(R Z7617 u64 64),Z1006⟩,⟨Z1833,(R Z4969 u87 87),Z1833,Z1833⟩,⟨(R u49 Z2532 49),(R Z5579 u87 87),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z180,Z3557,Z6742,Z180⟩,⟨Z1201,Z4528,(R Z7791 u94 94),Z1201⟩,⟨(R Z2018 u47 47),(R (R Z5211 u22 22) u79 79),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u113 Z2719 113),Z5769,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z474,Z3765,Z6874,Z474⟩,⟨Z1403,(R Z4744 u8 8),Z1403,Z1403⟩,⟨(R u43 Z2218 43),(R Z5324 u22 22),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u120 Z2890 120),(R Z6036 u70 70),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R Z4003 u8 8),Z7280,(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨Z1599,(R Z4853 u8 8),Z1599,Z1599⟩,⟨(R u109 Z2326 109),(R Z5451 u22 22),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3078 u64 64),Z6356,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3380,(R Z6574 u94 94),(R u1 Z40 1)⟩,⟨Z1029,Z4293,(R Z7664 u31 31),Z1029⟩,⟨Z1866,Z5002,Z1866,Z1866⟩,⟨(R u49 Z2579 49),Z5674,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3602,Z6796,(R u1 Z213 1)⟩,⟨Z1254,Z4569,(R Z7836 u64 64),Z1254⟩,⟨Z2050,(R (R Z5232 u79 79) u87 87),Z2050,Z2050⟩,⟨(R u120 Z2764 120),Z5800,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u43 Z519 43),Z3816,(R (R Z7000 u64 64) u70 70),(R u43 Z519 43)⟩,⟨Z1431,(R (R Z4781 u8 8) u79 79),Z1431,Z1431⟩,⟨(R u107 Z2238 107),Z5363,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2952,(R Z6074 u70 70),Z2952,Z2952⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4025 u8 8),Z7448,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1658,(R Z4874 u8 8),Z1658,Z1658⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5473 u22 22),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u63 (R u45 Z3108 45) 63),Z6402,(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3439,(R Z6616 u31 31),(R u1 Z92 1)⟩,⟨(R Z1065 u22 22),(R Z4343 u22 22),(R Z7741 u31 31),(R Z1065 u22 22)⟩,⟨(R u45 Z1892 45),Z5022,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2650 u56 56),Z5711,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z317,Z3654,Z6832,Z317⟩,⟨(R u90 Z1336 90),Z4604,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u120 Z2087 120),(R Z5269 u79 79),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u63 Z2801 63),Z5844,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R Z587 u16 16),Z3863,Z7089,(R Z587 u16 16)⟩,⟨(R u90 Z1452 90),(R (R Z4802 u8 8) u22 22),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2270 107),Z5383,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u90 Z2985 90),Z6126,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z954,(R Z4068 u87 87),Z7507,Z954⟩,⟨Z1731,(R Z4921 u79 79),Z1731,Z1731⟩,⟨(R u49 Z2490 49),(R Z5497 u22 22),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3180 u64 64),Z6452,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨Z150,Z3505,Z6694,Z150⟩,⟨(R Z1143 u94 94),(R Z4396 u87 87),(R Z7765 u64 64),(R Z1143 u94 94)⟩,⟨Z1965,Z5049,Z1965,Z1965⟩,⟨(R u120 Z2672 120),Z5741,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z389,Z3716,(R Z6852 u94 94),Z389⟩,⟨(R Z1381 u31 31),Z4684,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨Z2172,(R Z5295 u79 79),Z2172,Z2172⟩,⟨(R u120 Z2874 120),Z5990,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z618,(R Z3895 u8 8),(R Z7147 u31 31),Z618⟩,⟨Z1505,(R (R Z4821 u8 8) u87 87),Z1505,Z1505⟩,⟨(R u45 Z2309 45),(R (R Z5419 u22 22) u87 87),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u63 (R u43 Z3018 43) 63),Z6296,(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨Z990,Z4113,(R Z7551 u64 64),Z990⟩,⟨Z1780,Z4943,Z1780,Z1780⟩,⟨(R u113 Z2513 113),(R Z5546 u87 87),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u63 (R (R Z3237 u31 31) u47 47) 63),Z6488,(R u63 (R (R Z3237 u31 31) u47 47) 63),(R u63 (R (R Z3237 u31 31) u47 47) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3331,Z6548,(R u65 Z26 65)⟩,⟨Z1016,(R Z4244 u79 79),(R Z7642 u64 64),Z1016⟩,⟨Z1843,(R Z4973 u87 87),Z1843,Z1843⟩,⟨(R u113 Z2552 113),Z5657,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z186,Z3572,Z6758,Z186⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),Z4536,(R (R Z7796 u64 64) u94 94),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨Z2026,(R (R Z5215 u22 22) u79 79),Z2026,Z2026⟩,⟨Z2731,Z5776,Z2731,Z2731⟩⟩,⟨⟨(R u90 Z488 90),Z3773,(R Z6883 u64 64),(R u90 Z488 90)⟩,⟨Z1409,(R Z4749 u8 8),Z1409,Z1409⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z5330 u87 87),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u49 Z2902 49),(R Z6050 u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R Z4008 u8 8),Z7401,(R u80 (R u78 Z817 78) 80)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u127 127),(R Z4859 u8 8),(R (R (R Z1622 u79 79) u87 87) u127 127),(R (R (R Z1622 u79 79) u87 87) u127 127)⟩,⟨(R u45 Z2330 45),(R Z5456 u22 22),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3090,(R Z6366 u94 94),Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3390,(R Z6584 u94 94),(R u1 Z44 1)⟩,⟨Z1033,(R (R Z4315 u22 22) u87 87),(R Z7672 u64 64),Z1033⟩,⟨Z1876,Z5006,Z1876,Z1876⟩,⟨(R u113 Z2603 113),Z5681,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3615,Z6803,(R u65 Z237 65)⟩,⟨(R Z1279 u26 26),Z4577,(R Z7847 u64 64),(R Z1279 u26 26)⟩,⟨(R (R Z2072 u8 8) u56 56),(R Z5249 u79 79),(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,⟨(R u120 Z2771 120),Z5808,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u43 Z530 43),Z3830,(R (R Z7011 u31 31) u70 70),(R u43 Z530 43)⟩,⟨(R Z1435 u26 26),(R Z4787 u8 8),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2242,Z5367,Z2242,Z2242⟩,⟨Z2963,(R Z6082 u70 70),Z2963,Z2963⟩⟩,⟨⟨(R Z906 u22 22),(R Z4029 u8 8),(R Z7457 u94 94),(R Z906 u22 22)⟩,⟨(R u80 Z1668 80),(R Z4880 u8 8),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5479 u22 22),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u63 (R u45 Z3121 45) 63),Z6410,(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3464,Z6630,(R u65 Z115 65)⟩,⟨Z1078,(R Z4349 u22 22),(R Z7745 u31 31),Z1078⟩,⟨(R u109 Z1924 109),Z5027,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2654 u56 56),Z5717,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z330,Z3675,(R Z6840 u31 31),Z330⟩,⟨(R u90 Z1343 90),Z4624,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u120 Z2092 120),(R Z5274 u79 79),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u63 Z2807 63),Z5860,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z591 u16 16),Z3873,Z7104,(R Z591 u16 16)⟩,⟨Z1459,(R (R Z4806 u8 8) u22 22),Z1459,Z1459⟩,⟨(R u107 Z2274 107),Z5388,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2989,(R Z6136 u94 94),Z2989,Z2989⟩⟩,⟨⟨Z960,Z4084,Z7526,Z960⟩,⟨Z1749,(R Z4926 u79 79),Z1749,Z1749⟩,⟨(R u49 Z2495 49),(R Z5522 u87 87),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3186,(R Z6460 u94 94),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3521,(R Z6717 u70 70),(R Z162 u8 8)⟩,⟨(R (R Z1147 u70 70) u94 94),(R Z4414 u87 87),(R (R Z7771 u31 31) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1981,(R Z5196 u79 79),Z1981,Z1981⟩,⟨Z2681,Z5753,Z2681,Z2681⟩⟩,⟨⟨(R u80 Z399 80),Z3735,(R Z6858 u31 31),(R u80 Z399 80)⟩,⟨(R Z1385 u31 31),Z4703,(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨Z2178,(R Z5304 u79 79),Z2178,Z2178⟩,⟨(R u120 Z2878 120),(R Z6000 u31 31),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u45 Z637 45),(R Z3975 u8 8),(R Z7157 u64 64),(R u45 Z637 45)⟩,⟨Z1510,(R Z4839 u8 8),Z1510,Z1510⟩,⟨(R u109 Z2313 109),(R (R Z5423 u22 22) u87 87),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3035 107),Z6312,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z994,(R Z4191 u79 79),Z7558,Z994⟩,⟨(R u43 Z1789 43),Z4949,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2518 113),(R Z5553 u87 87),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u120 Z3304 120),Z6496,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40533 ok40533)
