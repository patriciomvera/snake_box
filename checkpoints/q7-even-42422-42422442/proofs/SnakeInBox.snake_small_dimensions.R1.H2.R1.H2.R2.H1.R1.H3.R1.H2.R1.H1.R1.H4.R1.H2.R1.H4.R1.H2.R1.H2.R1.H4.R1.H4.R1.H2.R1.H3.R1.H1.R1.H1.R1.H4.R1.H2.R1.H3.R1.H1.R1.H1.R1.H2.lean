import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s32873 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391859) (lf 57349) (lf 57349)) (node (lf 319523) (lf 837764092583575580) (lf 319523) (lf 319523)) (node (lf 125908377215173) (lf 130856044576816) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315726437) (lf 114362363281476) (lf 7315726437) (lf 7315726437))) (node (node (lf 110510650499205) (lf 11275624488) (lf 110510650499205) (lf 110510650499205)) (node (lf 127554691580040) (lf 7600959365160463040542) (lf 127554691580040) (lf 127554691580040)) (node (lf 51132458639373) (lf 9932275724) (lf 51132458639373) (lf 51132458639373)) (lf 15906726093)) (node (node (lf 10035244958226898321416) (lf 837748699420655632) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 92487031301390908245950482) (lf 105565196386356) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 680003) (lf 7674701296663068655630) (lf 680003) (lf 680003)) (lf 2056315)) (node (node (lf 1677893641) (lf 6346391613663047041048) (lf 1677893641) (lf 1677893641)) (node (lf 532533) (lf 138552693194836) (lf 532533) (lf 532533)) (node (lf 104576584825608356753915930) (lf 1098968476816900132) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162407))) (node (node (node (lf 872488965) (lf 878288798419763216) (lf 872488965) (lf 872488965)) (node (lf 125906229469349) (lf 954868679756480540) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893165191) (lf 15973736558) (lf 13893165191) (lf 13893165191)) (lf 16443547813)) (node (node (lf 10403045515) (lf 878307492667850806) (lf 10403045515) (lf 10403045515)) (node (lf 24741897609229) (lf 9297978760649094119464) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472298815684) (lf 97859890708492) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 16040960233)) (node (node (lf 10134659219) (lf 92368640737296) (lf 10134659219) (lf 10134659219)) (node (lf 3557187605) (lf 105565330604086) (lf 3557187605) (lf 3557187605)) (node (lf 8117540287063797563540) (lf 9932505108) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16980599021)) (node (node (lf 2080612379) (lf 7084360455804573614104) (lf 2080612379) (lf 2080612379)) (node (lf 105015911276699) (lf 122608297689100) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321749) (lf 1062940778772693030) (lf 6510321749) (lf 6510321749)) (lf 3408193))) (node (node (node (lf 4764852231) (lf 918817891968114712) (lf 4764852231) (lf 4764852231)) (node (lf 1035927981128999074) (lf 6862945487022662680606) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 114912455614601) (lf 738665108900970504) (lf 114912455614601) (lf 114912455614601)) (lf 1908841)) (node (node (lf 81000834017453136196747268) (lf 12885426211) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3288686607) (lf 113260972589096) (lf 3288686607) (lf 3288686607)) (node (lf 44535523156041) (lf 1071964470836232204) (lf 44535523156041) (lf 44535523156041)) (lf 16577880243)) (node (node (lf 83418980840614172431630340) (lf 7527109330774125920272) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1098977826827436180) (lf 123157785346106) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728711) (lf 91270202916902) (lf 1728711) (lf 1728711)) (lf 3358983)) (node (node (lf 10551960965571011592206) (lf 105563317338136) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592287) (lf 14161281072) (lf 4362592287) (lf 4362592287)) (node (lf 1135030266232471756) (lf 9002866885365735079978) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3539279))) (node (node (node (lf 40134926016521) (lf 1597468) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786647049) (lf 98966650126366) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663051) (lf 129751499767816) (lf 1663051) (lf 1663051)) (lf 7181262891)) (node (node (lf 7600770206283894702214) (lf 14227767331) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11142328850567661961230) (lf 123156845821996) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 114912858284177) (lf 7231862345302922264590) (lf 114912858284177) (lf 114912858284177)) (lf 139104664330421)) (node (node (lf 2080563219) (lf 123154966773776) (lf 2080563219) (lf 2080563219)) (node (lf 1107989974220161174) (lf 9298113881832055013440) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288921) (lf 13154648132) (lf 6510288921) (lf 6510288921)) (lf 3424537)) (node (node (lf 8191210140077751713934) (lf 900806791724777500) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175926223028272) (lf 14161330214) (lf 175926223028272) (lf 175926223028272)) (node (lf 106994141370981130044981282) (lf 1071964470836232240) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473761)))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 12080021532) (lf 1368227) (lf 1368227)) (node (lf 8412670172896167502018) (lf 14161526846) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852630117) (lf 127557308317776) (lf 7852630117) (lf 7852630117))) (node (node (lf 110511187435657) (lf 954870334929666092) (lf 110511187435657) (lf 110511187435657)) (node (lf 102815948431499) (lf 9298113863140357341214) (lf 102815948431499) (lf 102815948431499)) (node (lf 100344827939107644646129676) (lf 93469226123276) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 15906676941)) (node (node (lf 10035389090457605734408) (lf 927820693310242832) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 102816485367955) (lf 112162266251316) (lf 102816485367955) (lf 102816485367955)) (node (lf 1990867) (lf 8781587005880947834894) (lf 1990867) (lf 1990867)) (lf 16980599019)) (node (node (lf 88520954929289) (lf 86871619387416) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362412057) (lf 14161084424) (lf 4362412057) (lf 4362412057)) (node (lf 2056413) (lf 127554355527716) (lf 2056413) (lf 2056413)) (lf 3244337))) (node (node (node (lf 2483134469) (lf 918841536031588368) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113757855906) (lf 954873077803057180) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729796874309) (lf 87970057125896) (lf 57729796874309) (lf 57729796874309)) (lf 7047274535)) (node (node (lf 13624500363) (lf 12214362166) (lf 13624500363) (lf 13624500363)) (node (lf 59926672416805) (lf 102265856147496) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929465358) (lf 127550328537100) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1958097)) (node (node (lf 12013756563) (lf 8264916043329066860560) (lf 12013756563) (lf 12013756563)) (node (lf 64324987412501) (lf 9298077847537477845046) (lf 64324987412501) (lf 64324987412501)) (node (lf 729159) (lf 7674647256766074994708) (lf 729159) (lf 729159)) (lf 1139548161054703836)) (node (node (lf 10671579275) (lf 7084369463003828371480) (lf 10671579275) (lf 10671579275)) (node (lf 138001260109995) (lf 122605076348942) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241820749) (lf 8560226090190170095654) (lf 6241820749) (lf 6241820749)) (lf 3227973))) (node (node (node (lf 11208302727) (lf 10200834072) (lf 11208302727) (lf 11208302727)) (node (lf 1384489) (lf 8264898036627138740254) (lf 1384489) (lf 1384489)) (node (lf 114912455598217) (lf 747672308155727880) (lf 114912455598217) (lf 114912455598217)) (lf 7047028777)) (node (node (lf 43432789811215) (lf 918844288233209928) (lf 43432789811215) (lf 43432789811215)) (node (lf 7449485351) (lf 138549740404776) (lf 7449485351) (lf 7449485351)) (node (lf 44535523123217) (lf 1062977062656868364) (lf 44535523123217) (lf 44535523123217)) (lf 7852679253)) (node (node (lf 99516071190661) (lf 7600923328666862616592) (lf 99516071190661) (lf 99516071190661)) (node (lf 4228309043) (lf 7822320312737077985344) (lf 4228309043) (lf 4228309043)) (node (lf 1826967) (lf 11409817642) (lf 1826967) (lf 1826967)) (lf 3293449)) (node (node (lf 86441664369572064459407374) (lf 8265060162915189489688) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309023) (lf 130856850292846) (lf 4228309023) (lf 4228309023)) (node (lf 1843423) (lf 1098976173398310960) (lf 1843423) (lf 1843423)) (lf 3473749))) (node (node (node (lf 79791760605864921497911300) (lf 954870333990141982) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112224777) (lf 7084387480700872769566) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291179273090748661770) (lf 8560172030501967134728) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 15906726059)) (node (node (lf 927828394254614662) (lf 1135030264486920288) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3288702993) (lf 8264961099116549947444) (lf 3288702993) (lf 3288702993)) (node (lf 123709085556937) (lf 8707610878401625505806) (lf 123709085556937) (lf 123709085556937)) (lf 1135041812513849524)) (node (node (lf 10268893331) (lf 774702701744455704) (lf 10268893331) (lf 10268893331)) (node (lf 4362526773) (lf 112163608428616) (lf 4362526773) (lf 4362526773)) (node (lf 15101272277) (lf 16375873652) (lf 15101272277) (lf 15101272277)) (lf 3473693)) (node (node (lf 106113677910161) (lf 1134993975837704220) (lf 106113677910161) (lf 106113677910161)) (node (lf 614467) (lf 1044957720237375526) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 1071986461069115440) (lf 1876163) (lf 1876163)) (lf 3162467)))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (node (lf 88253503491431971867082756) (lf 1008906378532012060) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172895966150788) (lf 13959323728) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 130857453863016) (lf 15906709733) (lf 15906709733))) (node (node (lf 7379382255801213173892) (lf 819754099167117364) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1053944578930204834) (lf 94569274638376) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 130306155323589) (lf 129753110380556) (lf 130306155323589) (lf 130306155323589)) (lf 15906480301)) (node (node (lf 114909770817673) (lf 6198817656675055681552) (lf 114909770817673) (lf 114909770817673)) (node (lf 133603213631667) (lf 123157382692916) (lf 133603213631667) (lf 133603213631667)) (node (lf 102762974726248130400632900) (lf 10738630676) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1135045111048913082)) (node (node (lf 119307817394313) (lf 7527028270378879615000) (lf 119307817394313) (lf 119307817394313)) (node (lf 11511056562061215858712) (lf 1071972718918615048) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 1826971) (lf 7674728330355460833316) (lf 1826971) (lf 1826971)) (lf 3359031))) (node (node (node (lf 13221568645) (lf 10939924496) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 1135019264605519900) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877828) (lf 78074452492296) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15638257863)) (node (node (lf 15944059559941) (lf 13087752250) (lf 15944059559941) (lf 15944059559941)) (node (lf 11611226276) (lf 7822284270745919422504) (lf 11611226276) (lf 11611226276)) (node (lf 131405532717199) (lf 12751192076) (lf 131405532717199) (lf 131405532717199)) (lf 1908945)) (node (node (lf 46731190509587) (lf 8264952072126085890064) (lf 46731190509587) (lf 46731190509587)) (node (lf 64324987297813) (lf 9298167919530025418806) (lf 64324987297813) (lf 64324987297813)) (node (lf 581655) (lf 129752305074196) (lf 581655) (lf 581655)) (lf 16913268928)) (node (node (lf 837756402512576650) (lf 7527109335172172431384) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1126004372998013082) (lf 1004407180038225934) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6241755165) (lf 9002812842170206535722) (lf 6241755165) (lf 6241755165)) (lf 3457353))) (node (node (node (lf 13355835527) (lf 107212987154460) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241189) (lf 6862963501421172195358) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035209) (lf 9127198728) (lf 128107132035209) (lf 128107132035209)) (lf 128108608430249)) (node (node (lf 87420906365067) (lf 1135019269370642508) (lf 87420906365067) (lf 87420906365067)) (node (lf 4228210727) (lf 102266124582956) (lf 4228210727) (lf 4228210727)) (node (lf 53331750395921) (lf 87970460073998) (lf 53331750395921) (lf 53331750395921)) (lf 7852564565)) (node (node (lf 810731505810817156) (lf 109960827043856) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730988573316399126) (lf 7600977398250670227520) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002143725928598) (lf 107762877497392) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3293453)) (node (node (lf 88521357582479) (lf 116558433779736) (lf 88521357582479) (lf 88521357582479)) (node (lf 105015911309471) (lf 14966620196) (lf 105015911309471) (lf 105015911309471)) (node (lf 12986944728738600517712) (lf 15570108464) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359067))) (node (node (node (lf 84122371432583) (lf 10940039198) (lf 84122371432583) (lf 84122371432583)) (node (lf 7046766601) (lf 9297996769550045495326) (lf 7046766601) (lf 7046766601)) (node (lf 15772278987) (lf 747675606019325964) (lf 15772278987) (lf 15772278987)) (lf 16846250155)) (node (node (lf 44531361898509) (lf 16913031292) (lf 44531361898509) (lf 44531361898509)) (node (lf 26941055115281) (lf 7822257255745224917044) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709085556881) (lf 1044913185855242254) (lf 123709085556881) (lf 123709085556881)) (lf 2023543)) (node (node (lf 10671546515) (lf 900803493189877784) (lf 10671546515) (lf 10671546515)) (node (lf 4362526761) (lf 116561923440716) (lf 4362526761) (lf 4362526761)) (node (lf 15101272217) (lf 1098992669026058320) (lf 15101272217) (lf 15101272217)) (lf 3408159)) (node (node (lf 123705863905425) (lf 864783491727163420) (lf 123705863905425) (lf 123705863905425)) (node (lf 1613893) (lf 14966669354) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 129754318340146) (lf 1892547) (lf 1892547)) (lf 3342697)))) (node (node (node (node (lf 1335435) (lf 3539325) (lf 1335435) (lf 1335435)) (node (lf 99517413531813) (lf 927843783054671900) (lf 99517413531813) (lf 99517413531813)) (node (lf 13893181639) (lf 15838576723) (lf 13893181639) (lf 13893181639)) (node (lf 16443613413) (lf 8781695121958818873412) (lf 16443613413) (lf 16443613413))) (node (node (lf 1006739467) (lf 12080930868) (lf 1006739467) (lf 1006739467)) (node (lf 1417261) (lf 9297969753449839362088) (lf 1417261) (lf 1417261)) (node (lf 990906280989769924) (lf 1098968476816801804) (lf 990906280989769924) (lf 990906280989769924)) (lf 1957999)) (node (node (lf 114359947894926) (lf 7084306408210998558736) (lf 114359947894926) (lf 114359947894926)) (node (lf 8929061900174174208146) (lf 102266795671606) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 121510330671253) (lf 6567806583544469602324) (lf 121510330671253) (lf 121510330671253)) (lf 1711436586065756252)) (node (node (lf 972861642219094152) (lf 6641602569237720039448) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11585104751532957909018) (lf 116009617113100) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2056395) (lf 9003074047650059616292) (lf 2056395) (lf 2056395)) (lf 3506491))) (node (node (node (lf 882795696851320965) (lf 810737553325326360) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 127005875314855) (lf 1135030259721961500) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527527676485861384) (lf 936836692550746120) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16040911015)) (node (node (lf 42334217805837) (lf 927847087293972544) (lf 42334217805837) (lf 42334217805837)) (node (lf 129753983303844) (lf 7527172394363048755240) (lf 129753983303844) (lf 129753983303844)) (node (lf 8781650092566125297806) (lf 15838576652) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16577896691)) (node (node (lf 46732801155093) (lf 7084369458605781860368) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322458773) (lf 109963645616186) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827033) (lf 11007164452) (lf 1827033) (lf 1827033)) (lf 3293443)) (node (node (lf 1279072873654468620) (lf 7379562404179991855128) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 4362592315) (lf 122606553661476) (lf 4362592315) (lf 4362592315)) (node (lf 16980386013) (lf 127554758180906) (lf 16980386013) (lf 16980386013)) (lf 3490125))) (node (node (node (lf 1122313) (lf 112163272884252) (lf 1122313) (lf 1122313)) (node (lf 2751782921) (lf 7084360459103108497438) (lf 2751782921) (lf 2751782921)) (node (lf 8560226109437932765320) (lf 1071931485487235080) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15638012073)) (node (node (lf 113810124972175) (lf 13691805772) (lf 113810124972175) (lf 113810124972175)) (node (lf 7449436175) (lf 112161729380396) (lf 7449436175) (lf 7449436175)) (node (lf 14027448525) (lf 1098966279539032078) (lf 14027448525) (lf 14027448525)) (lf 139104664576181)) (node (node (lf 954862087250813060) (lf 9298086833846011674640) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105015642742935) (lf 112163071557696) (lf 105015642742935) (lf 105015642742935)) (node (lf 729173) (lf 130852622024752) (lf 729173) (lf 729173)) (lf 3522833)) (node (node (lf 8191075032088930599054) (lf 756691601501437980) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 105565935550622) (lf 1062965521542905892) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101304993) (lf 936853181466918960) (lf 15101304993) (lf 15101304993)) (lf 3318163))) (node (node (node (lf 110511187370119) (lf 878307491728326696) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104447385737) (lf 7600923336363444011038) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679437) (lf 1044913185854963724) (lf 1679437) (lf 1679437)) (lf 68726792233005)) (node (node (lf 26939175837705) (lf 711647907975233552) (lf 26939175837705) (lf 26939175837705)) (node (lf 1466419) (lf 7600923348458071916596) (lf 1466419) (lf 1466419)) (node (lf 14027399313) (lf 107761669537806) (lf 14027399313) (lf 14027399313)) (lf 135805928259766)) (node (node (lf 12282159239) (lf 1008889885857382424) (lf 12282159239) (lf 12282159239)) (node (lf 450601) (lf 116562057658446) (lf 450601) (lf 450601)) (node (lf 761883) (lf 93469494558756) (lf 761883) (lf 761883)) (lf 3195173)) (node (node (lf 1008911880453079192) (lf 1134999473395925020) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 97926681115943859833552900) (lf 1728560) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 127556100358206) (lf 1990851) (lf 1990851)) (lf 3309933))))) (node (node (node (node (node (lf 90117) (lf 3252619) (lf 90117) (lf 90117)) (node (lf 352291) (lf 11543085084) (lf 352291) (lf 352291)) (node (lf 117111478853765) (lf 130856849883184) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852597349) (lf 127556503011396) (lf 7852597349) (lf 7852597349))) (node (node (lf 92919001325701) (lf 13087604776) (lf 92919001325701) (lf 92919001325701)) (node (lf 127554691563656) (lf 109961766567966) (lf 127554691563656) (lf 127554691563656)) (node (lf 59928551661581) (lf 1098959680723648524) (lf 59928551661581) (lf 59928551661581)) (lf 15906726061)) (node (node (lf 10035389073414974177288) (lf 864770297587531792) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 102816619602099) (lf 9298059832039456702516) (lf 102816619602099) (lf 102816619602099)) (node (lf 942163) (lf 9002866869972572291086) (lf 942163) (lf 942163)) (lf 8389615675)) (node (node (lf 10330573011789929414664) (lf 6641539518842936737816) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3557105689) (lf 138553498501216) (lf 3557105689) (lf 3557105689)) (node (lf 1827037) (lf 97867541135396) (lf 1827037) (lf 1827037)) (lf 3359023))) (node (node (node (lf 2483101701) (lf 864780748316999696) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499013) (lf 1135012667535654940) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503777927) (lf 16376291444) (lf 15503777927) (lf 15503777927)) (lf 15369543845)) (node (node (lf 11476787339) (lf 1135014320695902262) (lf 11476787339) (lf 11476787339)) (node (lf 59926403964965) (lf 100066832859176) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695823) (lf 393228) (lf 1695823) (lf 1695823)) (lf 1958125)) (node (node (lf 10403094675) (lf 6715389541134645952528) (lf 10403094675) (lf 10403094675)) (node (lf 7852171315) (lf 9298059833138968330294) (lf 7852171315) (lf 7852171315)) (node (lf 9003002018649834406036) (lf 1062930883168043028) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16980549869)) (node (node (lf 3959660571) (lf 7822230218754297856024) (lf 3959660571) (lf 3959660571)) (node (lf 105015911211163) (lf 116012436029452) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321741) (lf 114360350015526) (lf 6510321741) (lf 6510321741)) (lf 3506497))) (node (node (node (lf 79187223900077411688054791) (lf 918841536568459288) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1035920284480454790) (lf 7527028273677414498334) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128106595147913) (lf 90169080578056) (lf 128106595147913) (lf 128106595147913)) (lf 7047274569)) (node (node (lf 81000834017453136398098436) (lf 12886237248) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7449485355) (lf 8265096200508301541416) (lf 7449485355) (lf 7449485355)) (node (lf 53331750412365) (lf 1044949469739221004) (lf 53331750412365) (lf 53331750412365)) (lf 16846315699)) (node (node (lf 99516071190675) (lf 102264245534736) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098977826827436180) (lf 138550948364346) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023635) (lf 11141382182) (lf 2023635) (lf 2023635)) (lf 3178761)) (node (node (lf 10551960982613777399830) (lf 7600959361861928157208) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228341815) (lf 14966587440) (lf 4228341815) (lf 4228341815)) (node (lf 794719) (lf 9003083058147849257002) (lf 794719) (lf 794719)) (lf 3375445))) (node (node (node (lf 40134926082057) (lf 878307491057238046) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128485) (lf 8264961087021922041886) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302231115) (lf 130851011411976) (lf 5302231115) (lf 5302231115)) (lf 16040960235)) (node (node (lf 927820697673220230) (lf 14228414548) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11142328850567661928462) (lf 138550008840236) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 15101206735) (lf 7674584203072756809742) (lf 15101206735) (lf 15101206735)) (lf 134705544077493)) (node (node (lf 2080563207) (lf 138548129792016) (lf 2080563207) (lf 2080563207)) (node (lf 1107986125593821334) (lf 116561118134336) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 729161) (lf 13959954512) (lf 729161) (lf 729161)) (lf 3375389)) (node (node (lf 88521357598865) (lf 927828389891653660) (lf 88521357598865) (lf 88521357598865)) (node (lf 12953575585) (lf 14966636582) (lf 12953575585) (lf 12953575585)) (node (lf 1892581) (lf 1044949469739221040) (lf 1892581) (lf 1892581)) (lf 3490145)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 864791188308672540) (lf 1400995) (lf 1400995)) (node (lf 7822338331541218279556) (lf 14966833214) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 129756331606096) (lf 7315693637) (lf 7315693637))) (node (node (lf 110512261177481) (lf 1008913530458210348) (lf 110512261177481) (lf 110512261177481)) (node (lf 129205167038635) (lf 116558836432926) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724082885) (lf 10737811468) (lf 114912724082885) (lf 114912724082885)) (lf 15906676909)) (node (node (lf 88520417992841) (lf 1008885487810871312) (lf 88520417992841) (lf 88520417992841)) (node (lf 133603213615283) (lf 9298086853637220974644) (lf 133603213615283) (lf 133603213615283)) (node (lf 1728659) (lf 9002947934765865107470) (lf 1728659) (lf 1728659)) (lf 16980598971)) (node (node (lf 88520954912905) (lf 6641584554839210524696) (lf 88520954912905) (lf 88520954912905)) (node (lf 532521) (lf 14966390792) (lf 532521) (lf 532521)) (node (lf 1810587) (lf 129753378816036) (lf 1810587) (lf 1810587)) (lf 3309873))) (node (node (node (lf 4630618117) (lf 1008913528579162128) (lf 4630618117) (lf 4630618117)) (node (lf 8412490009117514285188) (lf 1135017065582231580) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120437257) (lf 9126903816) (lf 44535120437257) (lf 44535120437257)) (lf 7449927751)) (node (node (lf 909820593553129611) (lf 13087719478) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 59926672416781) (lf 7379562412976084877352) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644900102929432590) (lf 130849266073612) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1941737)) (node (node (lf 7748434236364146507923) (lf 94567664025616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557072917) (lf 112162400469046) (lf 3557072917) (lf 3557072917)) (node (lf 729111) (lf 104463537258516) (lf 729111) (lf 729111)) (lf 2072801)) (node (node (lf 12550660251) (lf 8264961083723387158552) (lf 12550660251) (lf 12550660251)) (node (lf 855786745484361882) (lf 14161133582) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8389369941) (lf 8781713119864653971494) (lf 8389369941) (lf 8389369941)) (lf 3342661))) (node (node (node (lf 13355786375) (lf 10939990040) (lf 13355786375) (lf 13355786375)) (node (lf 26940786663461) (lf 92369580261406) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906181) (lf 91268592222216) (lf 128107668906181) (lf 128107668906181)) (lf 13282128667113555558440)) (node (node (lf 5301739535) (lf 13423370312) (lf 5301739535) (lf 5301739535)) (node (lf 4228259855) (lf 98967589650476) (lf 4228259855) (lf 4228259855)) (node (lf 53331750412305) (lf 1071984262045827084) (lf 53331750412305) (lf 53331750412305)) (lf 8389566565)) (node (node (lf 117108257235077) (lf 9298023783451228373008) (lf 117108257235077) (lf 117108257235077)) (node (lf 3691405351) (lf 8265042170506912530496) (lf 3691405351) (lf 3691405351)) (node (lf 2023623) (lf 1062942981286101034) (lf 2023623) (lf 2023623)) (lf 3326217)) (node (node (lf 88521357615255) (lf 112160387203096) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115691405495) (lf 1004393987374891044) (lf 106115691405495) (lf 106115691405495)) (node (lf 1827023) (lf 12751192112) (lf 1827023) (lf 1827023)) (lf 3490133))) (node (node (node (lf 79791760605869319544422404) (lf 1008913529518686238) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288670217) (lf 7379535385880762466334) (lf 3288670217) (lf 3288670217)) (node (lf 13893214411) (lf 8560226073697495678984) (lf 13893214411) (lf 13893214411)) (lf 16846282987)) (node (node (lf 1187857) (lf 15033720928) (lf 1187857) (lf 1187857)) (node (lf 4362477609) (lf 9297978767246163886132) (lf 4362477609) (lf 4362477609)) (node (lf 14027432137) (lf 93468018163726) (lf 14027432137) (lf 14027432137)) (lf 1103514964915290292)) (node (node (lf 10671562903) (lf 810731499300290584) (lf 10671562903) (lf 10671562903)) (node (lf 3691421737) (lf 116561655005256) (lf 3691421737) (lf 3691421737)) (node (lf 14564368585) (lf 936856485370658884) (lf 14564368585) (lf 14564368585)) (lf 3490077)) (node (node (lf 123705863954577) (lf 10603446300) (lf 123705863954577) (lf 123705863954577)) (node (lf 1614019) (lf 93464058789930) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 1099009158747635760) (lf 1876131) (lf 1876131)) (lf 3309923)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044227608610) (lf 1135007169977434140) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1630279) (lf 14161674320) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 130857722298476) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379454313395251101828) (lf 864790095440904244) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1053936882281627786) (lf 6715425583125804515368) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306960662733) (lf 134151156957196) (lf 130306960662733) (lf 130306960662733)) (lf 139104127590573)) (node (node (lf 87970662170760) (lf 7084261372214724771856) (lf 87970662170760) (lf 87970662170760)) (node (lf 133603213598867) (lf 138550545711156) (lf 133603213598867) (lf 133603213598867)) (node (lf 102762089264516544363790356) (lf 1098966279941685268) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2072701)) (node (node (lf 720660063086346376) (lf 8264898033328603856920) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1531963) (lf 116008006303756) (lf 1531963) (lf 1531963)) (node (lf 1728715) (lf 8560172045895129923620) (lf 1728715) (lf 1728715)) (lf 3178809))) (node (node (node (lf 11074183301) (lf 9664225296) (lf 11074183301) (lf 11074183301)) (node (lf 3691323431) (lf 13690830876) (lf 3691323431) (lf 3691323431)) (node (lf 99135164195684672269221896) (lf 738678308946083848) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15638257831)) (node (node (lf 24740957921293) (lf 900825489529700416) (lf 24740957921293) (lf 24740957921293)) (node (lf 129753983303844) (lf 8265006128515753967656) (lf 129753983303844) (lf 129753983303844)) (node (lf 131405532684431) (lf 13153894412) (lf 131405532684431) (lf 131405532684431)) (lf 130857723298000)) (node (node (lf 15944596496389) (lf 9297969740255699828752) (lf 15944596496389) (lf 15944596496389)) (node (lf 99517816152213) (lf 123157516910646) (lf 99517816152213) (lf 99517816152213)) (node (lf 974871) (lf 134150351650836) (lf 974871) (lf 974871)) (lf 3162371)) (node (node (lf 1279038238836817932) (lf 7822257240352062128152) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1126002723126591642) (lf 1071979316391034894) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8389369885) (lf 104465013653546) (lf 8389369885) (lf 8389369885)) (lf 3162443))) (node (node (node (lf 11208417415) (lf 107213926793244) (lf 11208417415) (lf 11208417415)) (node (lf 3288670247) (lf 94568603549726) (lf 3288670247) (lf 3288670247)) (node (lf 128107668906121) (lf 855758700152225800) (lf 128107668906121) (lf 128107668906121)) (lf 15638241481)) (node (node (lf 113809185431691) (lf 13690830883) (lf 113809185431691) (lf 113809185431691)) (node (lf 7449436199) (lf 105564659515436) (lf 7449436199) (lf 7449436199)) (node (lf 53331750363153) (lf 855771899660582926) (lf 53331750363153) (lf 53331750363153)) (lf 7852433461)) (node (node (lf 954846693886673028) (lf 8265060158517142978576) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015642841255) (lf 7822338327135587500096) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 114359947362352) (lf 1777753) (lf 1777753)) (lf 3326221)) (node (node (lf 105014166282383) (lf 9298167903037351002136) (lf 105014166282383) (lf 105014166282383)) (node (lf 105565935583414) (lf 950363985986175012) (lf 105565935583414) (lf 105565935583414)) (node (lf 1585320401457348696) (lf 15838576688) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391835))) (node (node (node (lf 92918464454791) (lf 13087522846) (lf 92918464454791) (lf 92918464454791)) (node (lf 92919941079177) (lf 102265185058846) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893197963) (lf 78068546912268) (lf 13893197963) (lf 13893197963)) (lf 15772246187)) (node (node (lf 26939175854089) (lf 6198790635077291409424) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416605713) (lf 9297996781644673400884) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027432081) (lf 1062927584633159694) (lf 14027432081) (lf 14027432081)) (lf 974903)) (node (node (lf 12282159251) (lf 918817891967795224) (lf 12282159251) (lf 12282159251)) (node (lf 4362526745) (lf 123158993305676) (lf 4362526745) (lf 4362526745)) (node (lf 14564270233) (lf 747687701318516772) (lf 14564270233) (lf 14564270233)) (lf 3473695)) (node (node (lf 123708011454609) (lf 900812289282998300) (lf 123708011454609) (lf 123708011454609)) (node (lf 46734412161093) (lf 1004407181917274154) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 134152364916786) (lf 1990891) (lf 1990891)) (lf 3178861)))) (node (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 95119098552453) (lf 12482723868) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503794375) (lf 15839420524) (lf 15503794375) (lf 15503794375)) (node (lf 15906676933) (lf 8781713156148537688168) (lf 15906676933) (lf 15906676933))) (node (node (lf 2885787659) (lf 12080144436) (lf 2885787659) (lf 2885787659)) (node (lf 26941055131685) (lf 98967321215016) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062963875027697860) (lf 11140382732) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16040943823)) (node (node (lf 936836693155233928) (lf 7379454313390888255504) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 8929061901273685835922) (lf 7527136373262611120182) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134705007206549) (lf 93468420816916) (lf 134705007206549) (lf 134705007206549)) (lf 1711436586065690716)) (node (node (lf 972865490711134344) (lf 6715389545532692463640) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 11585104751532957843482) (lf 14160363532) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1663131) (lf 765703199339659302) (lf 1663131) (lf 1663131)) (lf 3522875))) (node (node (node (lf 1006706695) (lf 837753097467224088) (lf 1006706695) (lf 1006706695)) (node (lf 127004935774343) (lf 15033171996) (lf 127004935774343) (lf 127004935774343)) (node (lf 114912455614661) (lf 1044923083607834632) (lf 114912455614661) (lf 114912455614661)) (lf 16577781927)) (node (node (lf 80999653353768227677749252) (lf 954870336271843392) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15839109284) (lf 109962437656616) (lf 15839109284) (lf 15839109284)) (node (lf 8781650092566125265038) (lf 15972810764) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16846332147)) (node (node (lf 46731190509573) (lf 8264961079325340647440) (lf 46731190509573) (lf 46731190509573)) (node (lf 99517749035156) (lf 112162668904506) (lf 99517749035156) (lf 99517749035156)) (node (lf 1777863) (lf 1044925284241702948) (lf 1777863) (lf 1777863)) (lf 3318163)) (node (node (lf 10478164980977407000588) (lf 7527136356769936703512) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35738356244511) (lf 116009618112550) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832804045) (lf 129753781469226) (lf 14832804045) (lf 14832804045)) (lf 3359055))) (node (node (node (lf 13745036271623) (lf 116561319460892) (lf 13745036271623) (lf 13745036271623)) (node (lf 7046766631) (lf 7379508364282998194206) (lf 7046766631) (lf 7046766631)) (node (lf 8560262138234951729288) (lf 107761266884616) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1049465172316979368)) (node (node (lf 113810124955787) (lf 13826023502) (lf 113810124955787) (lf 113810124955787)) (node (lf 7449600039) (lf 8265069181109560524844) (lf 7449600039) (lf 7449600039)) (node (lf 114912858316945) (lf 6125057700878335901710) (lf 114912858316945) (lf 114912858316945)) (lf 134706483601589)) (node (node (lf 1237015) (lf 113259361976336) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 7822347334334842257472) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385241) (lf 134151156957232) (lf 5973385241) (lf 5973385241)) (lf 3277077)) (node (node (lf 8191210140627843104918) (lf 810734797835190300) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015844192414) (lf 1071972720797663268) (lf 105015844192414) (lf 105015844192414)) (node (lf 15101272225) (lf 1098982770468175920) (lf 15101272225) (lf 15101272225)) (lf 3375457))) (node (node (node (lf 110512261111943) (lf 918841537642201128) (lf 110512261111943) (lf 110512261111943)) (node (lf 92919873962120) (lf 7822284265248361283614) (lf 92919873962120) (lf 92919873962120)) (node (lf 59928820162629) (lf 1071934784021839884) (lf 59928820162629) (lf 59928820162629)) (lf 13429788191944845590572)) (node (node (lf 44531361882121) (lf 756683904920027152) (lf 44531361882121) (lf 44531361882121)) (node (lf 32439284441139) (lf 7822284277342989189172) (lf 32439284441139) (lf 32439284441139)) (node (lf 15101206673) (lf 114358739402766) (lf 15101206673) (lf 15101206673)) (lf 974965)) (node (node (lf 1253401) (lf 1134990677302804504) (lf 1253401) (lf 1253401)) (node (lf 450585) (lf 123159127523406) (lf 450585) (lf 450585)) (node (lf 1007691) (lf 11006246948) (lf 1007691) (lf 1007691)) (lf 3227941)) (node (node (lf 1008911880453079184) (lf 11274616860) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 117111747322053) (lf 1826864) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990819) (lf 129755123646526) (lf 1990819) (lf 1990819)) (lf 3342701))))) (node (node (node (node (node (lf 90119) (lf 3408249) (lf 90119) (lf 90119)) (node (lf 417827) (lf 864790088797028380) (lf 417827) (lf 417827)) (node (lf 125908377247941) (lf 14161428530) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258181) (lf 129755526299716) (lf 7047258181) (lf 7047258181))) (node (node (lf 110511187370117) (lf 810742501865848876) (lf 110511187370117) (lf 110511187370117)) (node (lf 1400875) (lf 112160789856286) (lf 1400875) (lf 1400875)) (node (lf 100344237589254090412032012) (lf 90170691190796) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139104127639725)) (node (node (lf 10035389090457605750796) (lf 900799095143366672) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 100617462112403) (lf 109963242962996) (lf 100617462112403) (lf 100617462112403)) (node (lf 1745107) (lf 7674728318260832927758) (lf 1745107) (lf 1745107)) (lf 8255332411)) (node (node (lf 88520954929301) (lf 6862900447727854010392) (lf 88520954929301) (lf 88520954929301)) (node (lf 434217) (lf 1004392885984198664) (lf 434217) (lf 434217)) (node (lf 1810643) (lf 7674647265562168016932) (lf 1810643) (lf 1810643)) (lf 3457327))) (node (node (node (lf 4630585349) (lf 878307490117713936) (lf 4630585349) (lf 4630585349)) (node (lf 125906229502117) (lf 12885426204) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486430125394151096454) (lf 1071979319612260414) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7449944167)) (node (node (lf 13624270987) (lf 12214255651) (lf 13624270987) (lf 13624270987)) (node (lf 59926403964941) (lf 7084387486198430908456) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929465414) (lf 104457765781516) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16040960209)) (node (node (lf 12013707411) (lf 7379472327789397770256) (lf 12013707411) (lf 12013707411)) (node (lf 29140480991253) (lf 109963377180726) (lf 29140480991253) (lf 29140480991253)) (node (lf 9002984002601856041108) (lf 1098959680723877908) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16980549853)) (node (node (lf 3959676955) (lf 9297969744653746339864) (lf 3959676955) (lf 3959676955)) (node (lf 138001528610987) (lf 122606285078542) (lf 138001528610987) (lf 138001528610987)) (node (lf 8389402717) (lf 127554489745446) (lf 8389402717) (lf 8389402717)) (lf 3522881))) (node (node (node (lf 9597689991) (lf 954870333587488792) (lf 9597689991) (lf 9597689991)) (node (lf 8486322021408760414342) (lf 7600815249972386922526) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 119311039013061) (lf 7231862342004387381256) (lf 119311039013061) (lf 119311039013061)) (lf 7047258185)) (node (node (lf 1171471) (lf 12885450816) (lf 1171471) (lf 1171471)) (node (lf 4228259879) (lf 116559507521576) (lf 4228259879) (lf 4228259879)) (node (lf 44535523155985) (lf 1071971067906097164) (lf 44535523155985) (lf 44535523155985)) (lf 9224480056519836713138)) (node (node (lf 117108257235091) (lf 7379562399781945344016) (lf 117108257235091) (lf 117108257235091)) (node (lf 134152566636692) (lf 7527172407557188288576) (lf 134152566636692) (lf 134152566636692)) (node (lf 1728663) (lf 1071947981517602854) (lf 1728663) (lf 1728663)) (lf 3211529)) (node (node (lf 10551960982613777399822) (lf 7822320290746845429784) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 34638576148511) (lf 1728672) (lf 34638576148511) (lf 34638576148511)) (node (lf 778319) (lf 11945787440) (lf 778319) (lf 778319)) (lf 3391829))) (node (node (node (lf 79790579942186610048679940) (lf 900827138461597726) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 2751766537) (lf 9297978755151535980574) (lf 2751766537) (lf 2751766537)) (node (lf 7181295691) (lf 9002866866674037407752) (lf 7181295691) (lf 7181295691)) (lf 16846266603)) (node (node (lf 927828394321764490) (lf 14227767363) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11142328850567259275278) (lf 6863008549512073887796) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 123709085573265) (lf 8560027918612425900046) (lf 123709085573265) (lf 123709085573265)) (lf 1135041812513980628)) (node (node (lf 3691241495) (lf 711652306021744664) (lf 3691241495) (lf 3691241495)) (node (lf 1107989974220062870) (lf 123158187999296) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973286937) (lf 15570567272) (lf 5973286937) (lf 5973286937)) (lf 3391773)) (node (node (lf 106113677910169) (lf 954849988058529820) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953567392) (lf 1004407181648838694) (lf 12953567392) (lf 12953567392)) (node (lf 1925349) (lf 1062977062656868400) (lf 1925349) (lf 1925349)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 918834384642424860) (lf 1466531) (lf 1466531)) (node (lf 8412634141899923931268) (lf 13154017348) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 134154378182736) (lf 7315693605) (lf 7315693605))) (node (node (lf 110512261243017) (lf 11544059948) (lf 110512261243017) (lf 110512261243017)) (node (lf 129205167022219) (lf 123155906297886) (lf 129205167022219) (lf 129205167022219)) (node (lf 130305886871749) (lf 1310732) (lf 130305886871749) (lf 130305886871749)) (lf 16980484301)) (node (node (lf 114908697059465) (lf 1134986279256293392) (lf 114908697059465) (lf 114908697059465)) (node (lf 133602810945683) (lf 113261777895476) (lf 133602810945683) (lf 133602810945683)) (node (lf 1744981) (lf 8707908115977032499214) (lf 1744981) (lf 1744981)) (lf 16846315707)) (node (node (lf 119307817394325) (lf 6715371531134182948888) (lf 119307817394325) (lf 119307817394325)) (node (lf 532505) (lf 950363984107126792) (lf 532505) (lf 532505)) (node (lf 1827019) (lf 130852890460196) (lf 1827019) (lf 1827019)) (lf 3162419))) (node (node (node (lf 10000343173) (lf 1135014318145765392) (lf 10000343173) (lf 10000343173)) (node (lf 8412526037914533249156) (lf 13422362652) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259970569) (lf 882780298318807048) (lf 57729259970569) (lf 57729259970569)) (lf 16040927463)) (node (node (lf 15944059559947) (lf 12482723875) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926403915789) (lf 7527136365566029725736) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405532717255) (lf 11945787404) (lf 131405532717255) (lf 131405532717255)) (lf 15906709713)) (node (node (lf 1220629) (lf 6715425569931664982032) (lf 1220629) (lf 1220629)) (node (lf 7852171301) (lf 113261912113206) (lf 7852171301) (lf 7852171301)) (node (lf 680007) (lf 107762072190996) (lf 680007) (lf 680007)) (lf 2072769)) (node (node (lf 12550627475) (lf 9297978751853001097240) (lf 12550627475) (lf 12550627475)) (node (lf 1126004372998078634) (lf 14966439950) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6241820701) (lf 11408900138) (lf 6241820701) (lf 6241820701)) (lf 3375433))) (node (node (node (lf 10134610055) (lf 10201096216) (lf 10134610055) (lf 10134610055)) (node (lf 2751782949) (lf 6641602572536254922782) (lf 2751782949) (lf 2751782949)) (node (lf 119310502109321) (lf 8560036922513145774088) (lf 119310502109321) (lf 119310502109321)) (lf 15638257865)) (node (node (lf 2080497675) (lf 954875284275494988) (lf 2080497675) (lf 2080497675)) (node (lf 7449600049) (lf 7527091331768779194412) (lf 7449600049) (lf 7449600049)) (node (lf 53331750395977) (lf 747685508603494414) (lf 53331750395977) (lf 53331750395977)) (lf 8389566549)) (node (node (lf 117110136316053) (lf 105562780467216) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691405335) (lf 9298059838636526469184) (lf 3691405335) (lf 3691405335)) (node (lf 1630359) (lf 1071950180540858410) (lf 1630359) (lf 1630359)) (lf 3195149)) (node (node (lf 88521357615247) (lf 113259898847256) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115691405471) (lf 122606552743972) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826975) (lf 13153894448) (lf 1826975) (lf 1826975)) (lf 3539285))) (node (node (node (lf 79791760605869320014209030) (lf 1134996726899245086) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7046832169) (lf 7527109338470707314718) (lf 7046832169) (lf 7046832169)) (node (lf 15772262603) (lf 87970459795468) (lf 15772262603) (lf 15772262603)) (lf 16040943819)) (node (node (lf 9346855575561) (lf 15033983072) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288670225) (lf 100067638165556) (lf 3288670225) (lf 3288670225)) (node (lf 114912724066449) (lf 9529851918) (lf 114912724066449) (lf 114912724066449)) (lf 9298262528114529304756)) (node (node (lf 10268893319) (lf 819738698689249304) (lf 10268893319) (lf 10268893319)) (node (lf 3691421721) (lf 123158724870216) (lf 3691421721) (lf 3691421721)) (node (lf 14564368537) (lf 1098986071956291652) (lf 14564368537) (lf 14564368537)) (lf 3522845)) (node (node (lf 123708011454623) (lf 819747494782369820) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630403) (lf 122606955397162) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 104465550524466) (lf 1925351) (lf 1925351)) (lf 3211625)))) (node (node (node (node (lf 1597575) (lf 3441021) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 12214255644) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302198343) (lf 15570985064) (lf 5302198343) (lf 5302198343)) (node (lf 15638241477) (lf 134156257230956) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379454317793297612932) (lf 918841538447507508) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8633913990596238000266) (lf 7084360464600666636328) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130306960629957) (lf 11006148620) (lf 130306960629957) (lf 130306960629957)) (lf 139104127393965)) (node (node (lf 936836693155233928) (lf 9297870661063897497616) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 8929061901273753084066) (lf 7379535399074901999670) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 102762974726248130400632852) (lf 90169885884436) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 14020088513050675347548)) (node (node (lf 7969714099905612644488) (lf 9297915701458217795608) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11584834533905444192282) (lf 10738098188) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 2056403) (lf 8560226089090658467876) (lf 2056403) (lf 2056403)) (lf 3359035))) (node (node (node (lf 13221666949) (lf 13087408144) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 13825064988) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527523827993837576) (lf 87970057420808) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 16577847527)) (node (node (lf 42333143965709) (lf 918839888039215168) (lf 42333143965709) (lf 42333143965709)) (node (lf 129753983303844) (lf 9298023796645367906344) (lf 129753983303844) (lf 129753983303844)) (node (lf 8781650092566125297862) (lf 13959299084) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7852679219)) (node (node (lf 29139004497941) (lf 98965710602256) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322573477) (lf 138550679928886) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038938879508502) (lf 765702107344224292) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3227907)) (node (node (lf 10478164980977407000588) (lf 9297996766251510611992) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9224227823600260169882) (lf 950349691261059092) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305045) (lf 107763548586026) (lf 15101305045) (lf 15101305045)) (lf 3391821))) (node (node (node (lf 13356032135) (lf 107215269134364) (lf 13356032135) (lf 13356032135)) (node (lf 26940786663433) (lf 6715425577628246376478) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262142083443769540) (lf 882780298319101960) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15638241449)) (node (node (lf 87420906365063) (lf 13691543628) (lf 87420906365063) (lf 87420906365063)) (node (lf 4228210703) (lf 7600959372857044434988) (lf 4228210703) (lf 4228210703)) (node (lf 114912858317001) (lf 936836692953399310) (lf 114912858317001) (lf 114912858317001)) (lf 68727329169461)) (node (node (lf 954862087250813074) (lf 9298077826646756917264) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105015642841239) (lf 8265060184905422045248) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288981) (lf 127554087092272) (lf 6510288981) (lf 6510288981)) (lf 3375377)) (node (node (lf 105014032031887) (lf 123155503644696) (lf 105014032031887) (lf 105014032031887)) (node (lf 864796144299327646) (lf 1004407181514620964) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1585320401457348688) (lf 15972810800) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490139))) (node (node (node (lf 110510650499207) (lf 810740302842593320) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104447402149) (lf 7379562407478526738462) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772246155) (lf 9529573388) (lf 15772246155) (lf 15772246155)) (lf 9224444023324234301610)) (node (node (lf 44531361898505) (lf 7084234350616960499728) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416572945) (lf 102266661453876) (lf 35737416572945) (lf 35737416572945)) (node (lf 15101206729) (lf 1098956382188994574) (lf 15101206729) (lf 15101206729)) (lf 16577880247)) (node (node (lf 10671546503) (lf 927825091356753944) (lf 10671546503) (lf 10671546503)) (node (lf 532535) (lf 138552156323916) (lf 532535) (lf 532535)) (node (lf 761931) (lf 7674593222366639472676) (lf 761931) (lf 761931)) (lf 3490079)) (node (node (lf 864779649745617040) (lf 954855485616750620) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 46734412128261) (lf 1071979318270083114) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925315) (lf 107764890763326) (lf 1925315) (lf 1925315)) (lf 3195245)))) (node (node (node (node (lf 1597587) (lf 878285499884830736) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 900825483422728220) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490512007) (lf 15839518828) (lf 13490512007) (lf 13490512007)) (lf 15906676901)) (node (node (lf 5033287691) (lf 13087703092) (lf 5033287691) (lf 5033287691)) (node (lf 26941055131661) (lf 6863008542915004121128) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472298815690) (lf 1071947978161569804) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 16040911055)) (node (node (lf 114359947894920) (lf 7600815242275805528080) (lf 114359947894920) (lf 114359947894920)) (node (lf 1482805) (lf 7600923349557583544374) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 9002776801278559600660) (lf 134704470204565) (lf 134704470204565)) (lf 1711436585663037532)) (node (node (lf 972865490711117960) (lf 94568200896536) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 11585104749883086422042) (lf 1728524) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 2056347) (lf 11140464678) (lf 2056347) (lf 2056347)) (lf 3350935))) (node (node (node (lf 2617319431) (lf 837753098071392280) (lf 2617319431) (lf 2617319431)) (node (lf 127005875298439) (lf 16912449564) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595147973) (lf 1098966279136378888) (lf 128106595147973) (lf 128106595147973)) (lf 15503777959)) (node (node (lf 81000834017446539126980612) (lf 1008913531800387648) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288686631) (lf 7822338313941447966760) (lf 3288686631) (lf 3288686631)) (node (lf 8781650092016033906830) (lf 16375513100) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16443662515)) (node (node (lf 46732801187861) (lf 9297978747454954586128) (lf 46732801187861) (lf 46732801187861)) (node (lf 134152566751396) (lf 113262180548666) (lf 134152566751396) (lf 134152566751396)) (node (lf 2023641) (lf 1062939682751217700) (lf 2023641) (lf 2023641)) (lf 3326211)) (node (node (lf 1279072873654419468) (lf 7822284261949826400280) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 4362592311) (lf 122606687879206) (lf 4362592311) (lf 4362592311)) (node (lf 16980353237) (lf 130853293113386) (lf 16980353237) (lf 16980353237)) (lf 3408207))) (node (node (node (lf 22541666230281) (lf 123158389325852) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112241161) (lf 7822230222052832739358) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769480) (lf 114358336749576) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7449976939)) (node (node (lf 113810124955783) (lf 1008922877850550356) (lf 113810124955783) (lf 113810124955783)) (node (lf 7449403407) (lf 113261241024556) (lf 7449403407) (lf 7449403407)) (node (lf 123709085573321) (lf 6567779558648170446862) (lf 123709085573321) (lf 123709085573321)) (lf 139104664461525)) (node (node (lf 2080579607) (lf 116557896908816) (lf 2080579607) (lf 2080579607)) (node (lf 855784546461073558) (lf 8265069192104676802624) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510288969) (lf 11946688562) (lf 6510288969) (lf 6510288969)) (lf 3293461)) (node (node (lf 8191210140627843104910) (lf 837756396002066460) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1581121) (lf 1004396186532397094) (lf 1581121) (lf 1581121)) (node (lf 15101206689) (lf 936856480001851440) (lf 15101206689) (lf 15101206689)) (lf 3408225))) (node (node (node (lf 84122371432581) (lf 1008898681950502947) (lf 84122371432581) (lf 84122371432581)) (node (lf 127554691580068) (lf 9298023791147809767454) (lf 127554691580068) (lf 127554691580068)) (node (lf 44535388872717) (lf 81367081844748) (lf 44535388872717) (lf 44535388872717)) (lf 13429720636300764741676)) (node (node (lf 44533509398541) (lf 810727101253779472) (lf 44533509398541) (lf 44533509398541)) (node (lf 63225878470707) (lf 8265006135112823734324) (lf 63225878470707) (lf 63225878470707)) (node (lf 8265082710607389065360) (lf 129751902421006) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 958569)) (node (node (lf 1677910037) (lf 10200776728) (lf 1677910037) (lf 1677910037)) (node (lf 4362510377) (lf 138552290541646) (lf 4362510377) (lf 4362510377)) (node (lf 614427) (lf 1044925280483147812) (lf 614427) (lf 614427)) (lf 3309861)) (node (node (lf 1008911880453030032) (lf 810742494416699420) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 125907840344261) (lf 122608297689136) (lf 125907840344261) (lf 125907840344261)) (node (lf 8929278100447367282850) (lf 130854635290686) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3285391))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 1008905279020367900) (lf 1351843) (lf 1351843)) (node (lf 117111747289221) (lf 1071972721737187378) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258149) (lf 130855037943876) (lf 7047258149) (lf 7047258149))) (node (node (lf 92919001391241) (lf 918841537910636588) (lf 92919001391241) (lf 92919001391241)) (node (lf 3959791659) (lf 9298086841542593069086) (lf 3959791659) (lf 3959791659)) (node (lf 100344827939109294114947084) (lf 91270202834956) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16980484325)) (node (node (lf 10035389090457605750792) (lf 918813493921284112) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 133602945179827) (lf 9298077846437966217268) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728707) (lf 8560172033800502018062) (lf 1728707) (lf 1728707)) (lf 16980599027)) (node (node (lf 84122774184073) (lf 9297870665461944008728) (lf 84122774184073) (lf 84122774184073)) (node (lf 434201) (lf 122604673695752) (lf 434201) (lf 434201)) (node (lf 1810635) (lf 104464611000356) (lf 1810635) (lf 1810635)) (lf 3211569))) (node (node (node (lf 1409392645) (lf 900827137522073616) (lf 1409392645) (lf 1409392645)) (node (lf 6641602578041397330052) (lf 918844280247222300) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 950373883738456132) (lf 1646665) (lf 1646665)) (lf 7047274567)) (node (node (lf 11476885643) (lf 12215148598) (lf 11476885643) (lf 11476885643)) (node (lf 26941055082509) (lf 8264979106917989695528) (lf 26941055082509) (lf 26941055082509)) (node (lf 100948774286038799349235726) (lf 114354578391052) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1958121)) (node (node (lf 12013723795) (lf 7600833256674315042832) (lf 12013723795) (lf 12013723795)) (node (lf 64324987412517) (lf 8265060179407863906358) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 97866467393556) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980484317)) (node (node (lf 10671579283) (lf 98966247473176) (lf 10671579283) (lf 10671579283)) (node (lf 102816351084699) (lf 950349690858405902) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321693) (lf 129753513033766) (lf 6510321693) (lf 6510321693)) (lf 3547567))) (node (node (node (lf 10134560903) (lf 1135014318682636312) (lf 10134560903) (lf 10134560903)) (node (lf 1035927981061849222) (lf 7822176178857304195102) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035269) (lf 8560027915313891016712) (lf 128107132035269) (lf 128107132035269)) (lf 7047258153)) (node (node (lf 2080514063) (lf 13087801408) (lf 2080514063) (lf 2080514063)) (node (lf 3288653839) (lf 123156577386536) (lf 3288653839) (lf 3288653839)) (node (lf 53331750412361) (lf 1098992666072973324) (lf 53331750412361) (lf 53331750412361)) (lf 2007157)) (node (node (lf 117110136283283) (lf 7527136352371890192400) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 7600959383852160712768) (lf 1499191) (lf 1499191)) (node (lf 2023647) (lf 93469226172458) (lf 2023647) (lf 2023647)) (lf 3227913)) (node (node (lf 10551960982613777367054) (lf 109961363914776) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4228341791) (lf 1826976) (lf 4228341791) (lf 4228341791)) (node (lf 778271) (lf 1062947375842476080) (lf 778271) (lf 778271)) (lf 3424597))) (node (node (node (lf 79791760533807327459983364) (lf 918841536971112478) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7046766629) (lf 100066161770526) (lf 7046766629) (lf 7046766629)) (node (lf 5302214667) (lf 7674728314962298044424) (lf 5302214667) (lf 5302214667)) (lf 15906726091)) (node (node (lf 927828394321764486) (lf 14228676692) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4362477613) (lf 7084369478396991160372) (lf 4362477613) (lf 4362477613)) (node (lf 14027448465) (lf 7674593210272011567118) (lf 14027448465) (lf 14027448465)) (lf 1135041812513980596)) (node (node (lf 3691175943) (lf 756688302966538264) (lf 3691175943) (lf 3691175943)) (node (lf 9076653868811560468630) (lf 138551351017536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729113) (lf 15839002732) (lf 729113) (lf 729113)) (lf 3440925)) (node (node (lf 123705863954585) (lf 1008893184392282140) (lf 123705863954585) (lf 123705863954585)) (node (lf 565315) (lf 1044951123167608870) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 1071984262045827120) (lf 1990885) (lf 1990885)) (lf 3539297)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 954863182198259740) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 14161576004) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 129757942218856) (lf 6778560549) (lf 6778560549))) (node (node (lf 6198790635083801870468) (lf 13087637548) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 837764100167843978) (lf 138549069316126) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121510062301381) (lf 114359947362316) (lf 121510062301381) (lf 121510062301381)) (lf 16980484269)) (node (node (lf 114909770817679) (lf 9663905808) (lf 114909770817679) (lf 114909770817679)) (node (lf 102816619585683) (lf 116560312827956) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135043605) (lf 8781713106670514438158) (lf 64327135043605) (lf 64327135043605)) (lf 16846250171)) (node (node (lf 119307280490633) (lf 7084306412609045069848) (lf 119307280490633) (lf 119307280490633)) (node (lf 335897) (lf 1044957718224109576) (lf 335897) (lf 335897)) (node (lf 2056415) (lf 134151425392676) (lf 2056415) (lf 2056415)) (lf 3309875))) (node (node (node (lf 11074084997) (lf 9663963152) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 1008918473160097820) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874249) (lf 720654014831771656) (lf 57729796874249) (lf 57729796874249)) (lf 16577798375)) (node (node (lf 24740957888523) (lf 12483584058) (lf 24740957888523) (lf 24740957888523)) (node (lf 130303739125925) (lf 7600923341861002149928) (lf 130303739125925) (lf 130303739125925)) (node (lf 113813078204559) (lf 1098976173398310924) (lf 113813078204559) (lf 113813078204559)) (lf 1941713)) (node (node (lf 15944596496403) (lf 7084360451406527102992) (lf 15944596496403) (lf 15944596496403)) (node (lf 7852171285) (lf 116560447045686) (lf 7852171285) (lf 7852171285)) (node (lf 974919) (lf 114359142055956) (lf 974919) (lf 974919)) (lf 1843393)) (node (node (lf 12550627467) (lf 100065759117336) (lf 12550627467) (lf 12550627467)) (node (lf 1126004372998078618) (lf 950363984509779982) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8389369933) (lf 1098971775351783466) (lf 8389369933) (lf 8389369933)) (lf 3424585))) (node (node (node (lf 11208351879) (lf 13087473688) (lf 11208351879) (lf 11208351879)) (node (lf 22542605918217) (lf 6715389548831227346974) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595131529) (lf 93467615510536) (lf 128106595131529) (lf 128106595131529)) (lf 15638257833)) (node (node (lf 5301854223) (lf 1008918479804039244) (lf 5301854223) (lf 5301854223)) (node (lf 7449485327) (lf 100067101294636) (lf 7449485327) (lf 7449485327)) (node (lf 44535388905489) (lf 765699907113009166) (lf 44535388905489) (lf 44535388905489)) (lf 8389566517)) (node (node (lf 117110136283269) (lf 7527172381168909221904) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228309031) (lf 109964048269376) (lf 4228309031) (lf 4228309031)) (node (lf 2023575) (lf 1310768) (lf 2023575) (lf 2023575)) (lf 3244301)) (node (node (lf 105014166282395) (lf 8265096191712208519192) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115691372703) (lf 14161313828) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843297) (lf 13959299120) (lf 1843297) (lf 1843297)) (lf 3359063))) (node (node (node (lf 79791760605869320014209028) (lf 1135014319085289502) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727649128457) (lf 7822257243650597011486) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758980235) (lf 738668406630367244) (lf 13758980235) (lf 13758980235)) (lf 16040943787)) (node (node (lf 26939175854093) (lf 16912769148) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362477585) (lf 7527109350565335220276) (lf 4362477585) (lf 4362477585)) (node (lf 15101206733) (lf 936826793187737614) (lf 15101206733) (lf 15101206733)) (lf 1135041811574325428)) (node (node (lf 12282175639) (lf 864774695634042904) (lf 12282175639) (lf 12282175639)) (node (lf 450613) (lf 138551887888456) (lf 450613) (lf 450613)) (node (lf 15101272265) (lf 1062963872007028816) (lf 15101272265) (lf 15101272265)) (lf 3359007)) (node (node (lf 106113677861009) (lf 837761893560287260) (lf 106113677861009) (lf 106113677861009)) (node (lf 1663171) (lf 14161362986) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 114361155321906) (lf 1990887) (lf 1990887)) (lf 3309929)))) (node (node (node (node (lf 1204363) (lf 3506557) (lf 1204363) (lf 1204363)) (node (lf 88255274414894044026257412) (lf 918836583665713180) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5302181895) (lf 15571083368) (lf 5302181895) (lf 5302181895)) (node (lf 15638241445) (lf 9003083069142965534782) (lf 15638241445) (lf 15638241445))) (node (node (lf 1138699) (lf 12080021539) (lf 1138699) (lf 1138699)) (node (lf 1053944578863022218) (lf 7527082322370501181480) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8707854109071898132676) (lf 882795691481792524) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9298226494919463764140)) (node (node (lf 114358941237384) (lf 86871082516496) (lf 114358941237384) (lf 114358941237384)) (node (lf 8929043885775664726162) (lf 7527109351664846848054) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771141) (lf 7674584206371291693076) (lf 134704738771141) (lf 134704738771141)) (lf 1711436586065756268)) (node (node (lf 972865490711134356) (lf 92369177608216) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 11585104751532957909034) (lf 14966587404) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1728667) (lf 8781695104366632828964) (lf 1728667) (lf 1728667)) (lf 3391803))) (node (node (node (lf 13221798021) (lf 774708756306296856) (lf 13221798021) (lf 13221798021)) (node (lf 100616656707719) (lf 14227767324) (lf 100616656707719) (lf 100616656707719)) (node (lf 99135754527527676485877768) (lf 10738532360) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16040911047)) (node (node (lf 42334217707533) (lf 918841539252813888) (lf 42334217707533) (lf 42334217707533)) (node (lf 15839109290) (lf 105564391079976) (lf 15839109290) (lf 15839109290)) (node (lf 8191291231262545068174) (lf 15570108428) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 111830139851395719213236274)) (node (node (lf 46731190542357) (lf 6863008529720864587792) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322573461) (lf 105565599039546) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777875) (lf 90170691289124) (lf 1777875) (lf 1777875)) (lf 3260675)) (node (node (lf 1279072873654468628) (lf 102264782405656) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1564735) (lf 14161182740) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 114360618450986) (lf 15101305037) (lf 15101305037)) (lf 3457357))) (node (node (node (lf 7305658333200028598407) (lf 109964249595932) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727649128487) (lf 6862999530218191224862) (lf 57727649128487) (lf 57727649128487)) (node (lf 7969930299079227113608) (lf 1044909887320358920) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 128108474212521)) (node (node (lf 113809185431687) (lf 13690830915) (lf 113809185431687) (lf 113809185431687)) (node (lf 7449600043) (lf 8265042159511796252716) (lf 7449600043) (lf 7449600043)) (node (lf 123709085573325) (lf 1071944681774759950) (lf 123709085573325) (lf 123709085573325)) (lf 139104664576213)) (node (node (lf 954862087049461892) (lf 112159850332176) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802505322675) (lf 9298077853035035983936) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973385289) (lf 129753110380592) (lf 5973385289) (lf 5973385289)) (lf 3408145)) (node (node (lf 105014031999119) (lf 138548666662936) (lf 105014031999119) (lf 105014031999119)) (node (lf 105565935583390) (lf 1044957720103157796) (lf 105565935583390) (lf 105565935583390)) (node (lf 1585320401457315920) (lf 16375513136) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3539291))) (node (node (node (lf 92919001325703) (lf 864783498371137576) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447402121) (lf 7527136360068471586846) (lf 128104447402121) (lf 128104447402121)) (node (lf 8634004080183119200394) (lf 936826793187459084) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1941613)) (node (node (lf 44533509398543) (lf 83572547584016) (lf 44533509398543) (lf 44533509398543)) (node (lf 11215908654132547092496) (lf 7527136372163099492404) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 123709085524113) (lf 104463134605326) (lf 123709085524113) (lf 123709085524113)) (lf 16577781943)) (node (node (lf 12282224791) (lf 954846689523630104) (lf 12282224791) (lf 12282224791)) (node (lf 3691323417) (lf 8265096221399022469198) (lf 3691323417) (lf 3691323417)) (node (lf 1007709) (lf 8560036937906308562980) (lf 1007709) (lf 1007709)) (lf 3522847)) (node (node (lf 1008894837821472912) (lf 1008898681950502940) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 97926681079912863791333380) (lf 679984) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 114361960628286) (lf 1925283) (lf 1925283)) (lf 3244397)))) (node (node (node (node (lf 7158066364012550996100) (lf 107212047613968) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517145063557) (lf 918839882200645660) (lf 99517145063557) (lf 99517145063557)) (node (lf 15503843527) (lf 15973638254) (lf 15503843527) (lf 15503843527)) (lf 16443547845)) (node (node (lf 5033517067) (lf 864791194952532022) (lf 5033517067) (lf 5033517067)) (node (lf 59926672416811) (lf 7084369471799921393704) (lf 59926672416811) (lf 59926672416811)) (node (lf 1062970472097464516) (lf 11408850956) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 131407344877774)) (node (node (lf 3422724115) (lf 8264898028930557345808) (lf 3422724115) (lf 3422724115)) (node (lf 3557187621) (lf 8265006136212335362102) (lf 3557187621) (lf 3557187621)) (node (lf 9003002018649834406084) (lf 801722100888240148) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16980599029)) (node (node (lf 1269787) (lf 6715425574329711493144) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 1826828) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956932425629850) (lf 1044926379994775590) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3375425))) (node (node (node (lf 4764803079) (lf 878307490654584856) (lf 4764803079) (lf 4764803079)) (node (lf 819747502366670982) (lf 6715371534432717832222) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 110514274869385) (lf 6125057697579801018376) (lf 110514274869385) (lf 110514274869385)) (lf 9076870068535266164902)) (node (node (lf 81000834017453136398098442) (lf 1135014321366990912) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4228259883) (lf 112161460944936) (lf 4228259883) (lf 4228259883)) (node (lf 1712209) (lf 936856480001851404) (lf 1712209) (lf 1712209)) (lf 16846348531)) (node (node (lf 83417800140907063963435012) (lf 100065222246416) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134152566751380) (lf 116560715481146) (lf 134152566751380) (lf 134152566751380)) (node (lf 1777815) (lf 765703206855852070) (lf 1777815) (lf 1777815)) (lf 3350935)) (node (node (lf 1302559) (lf 8265006119719660945432) (lf 1302559) (lf 1302559)) (node (lf 35738356211743) (lf 122606956314666) (lf 35738356211743) (lf 35738356211743)) (node (lf 16980353229) (lf 134151828045866) (lf 16980353229) (lf 16980353229)) (lf 3457359))) (node (node (node (lf 40133852274697) (lf 138551552344092) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288670245) (lf 9297969747952281223198) (lf 3288670245) (lf 3288670245)) (node (lf 8560262142083443753096) (lf 127552476479496) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7315742763)) (node (node (lf 711647915559436422) (lf 1135023667417153620) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7449600015) (lf 116559775957036) (lf 7449600015) (lf 7449600015)) (node (lf 14027448521) (lf 7010501416418004992014) (lf 14027448521) (lf 14027448521)) (lf 139104664461493)) (node (node (lf 1677910023) (lf 9298167898639304491024) (lf 1677910023) (lf 1677910023)) (node (lf 1107989974220161190) (lf 113262583201856) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 794713) (lf 12751994942) (lf 794713) (lf 794713)) (lf 3408153)) (node (node (lf 8191210140627843072142) (lf 864777994168942620) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592305) (lf 122606686961702) (lf 4362592305) (lf 4362592305)) (node (lf 8302034753247350751392) (lf 1044942872669356080) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3440993))) (node (node (node (lf 92918464454789) (lf 1008898681950724136) (lf 92918464454789) (lf 92918464454789)) (node (lf 1044928033423917192) (lf 105563719991326) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928820162573) (lf 801722100888010764) (lf 59928820162573) (lf 59928820162573)) (lf 16980484331)) (node (node (lf 44533509398537) (lf 819734300642738192) (lf 44533509398537) (lf 44533509398537)) (node (lf 92484965266054652776169490) (lf 9298023803242437673012) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 696403) (lf 130851414065166) (lf 696403) (lf 696403)) (lf 1693418338862825560)) (node (node (lf 1677910025) (lf 6198817661073102192664) (lf 1677910025) (lf 1677910025)) (node (lf 4362510361) (lf 123159530176596) (lf 4362510361) (lf 4362510361)) (node (lf 1007643) (lf 1071946878650023972) (lf 1007643) (lf 1007643)) (lf 3326245)) (node (node (lf 303139) (lf 819749693805658140) (lf 303139) (lf 303139)) (node (lf 112713432342661) (lf 127558314950704) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 134153170223166) (lf 1876069) (lf 1876069)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p32873 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13fc2ac813d0da616b428a451f8a0a147a76cc5051db13e4e324856300c2105426484369d5714142de86e11d553d2628285bd1e913e460b585cd03c607640cd819701a23e42717cd9f04e238ba7c8c1431ead3e3e548838b15a53e3626f844a8f0b1ffc3c24f8b8d1a16fc3944f89826e06da7c3c5051e913b962e382ef018e3b941f04f859df61e827b1c4ff026e3d8a7c1cf81067e1b6c37185fc9f03053c0a3801e9eff17340bb81ab03c13df63678eea9ef7068c7a04f798a9a152c1b04f778b7a1ca27bac0b503693dce235859e9ee3166c24f435f827a16b43698eec86bb0d742a7835e9edf1dac3f288169edb1c0c36787189ed705bc7b4c56d032d3d9e2c4858b075d3d9627f8f638d9a1452781c5cd1e053d862d985670d9a3c5a7afc68d093d3d7605a81b89e17162c2c18f0a9eb702247284f599c9a20127abc07d00e2007a79dc19b032e00b479d4eeb8b86157c2d28eea8f2f204c3cb479190361e423e7c4150a6b206c3e785348a4715b429147a58f4e1e923dfc7ff0f7d3d5634684f309393d4e09686c7067d3d3e0d085c71e9d3d460d085c70abe3d3e2d385d30fb6206c3b78e238792388a7a6c55f0b4e174a7a5c4fb1ce93d260a685229e8f0c0c19f4f458a12167a7a1c4e709753d0609a81b69e7f0fcc6b54f3d8c2e08a2714c5cd1c513cee2e683cf1e7601140ef4f3b8b9a0f3c7868edb034e007a78cc55d09a61742714c3cd1c513c062d38f008fc71e7c3d1881b0fca1dbc3f18f1903853ce60a1801e9d9714147654f379e0205743f381c30eef1e9c3bb4f359ad20cb469c4f338b6e13c42ef4f318fbe1d8640487609e1f3c3c3b74f078b8613342e847758eea3c1c1f04f2f85b23752796c5050b76148a795c5050a45147e1fd851e9e5335646a382d31a813b963d18ee503893c9e282851e9e4b1f943f14f23834606da3afc1b71dc61d7a790c1a102ba3b840e14f1f883a154278ec2ef07c13c6e2e380c7038d3c6629585d29e2f04dc776c4ff1dd93c5618183aa9e271c0c38c4f1186060eba787c81b0fb53c362e683cf1e1705dc0ed4f09835203440ec4f078fca1e8a782c30306c13bc609e8ef09e070f440bb8e289e0315842e94eff8e06171c0b282fb078a0e643cb88130ee2070a77ec41908b93bee40988109df3171c1dd81a503853bde40a87c70a293bd63ee8e249de71f2c3f288170e311f1e40487c69de316b4777c4ff0aaa14547278e248f8b1f14409875e9ddb14543e388090ece06da775c7190ba6390e72188109dd305bc0cb4ee78afe1c62772c7e50ee93b8e40987649dc306dc76fc76f10361d8a76ec16b1c5111d623a859e9ceb172473a4edb8352076a76cc5bb07f614823c0c0690f02202c3a1463d8c7a18ec2a84eb9841218f475c4ed78be617dc09483188f0f1e1c3bc4eb58c663ad276ac0a70b3d3a2631c866f1d12091a769c66905213b361068ecc9da3187c3734ecf81be01342a84ecd824a0cdc73f4ecb8b6a148a764c0a305250fe61f3848307f13b1e20d845c9d8b18bc2fe4ec3883a007a760c20d0bda17cc123801306353afe1068011002e091c2f7831a8cf7197433d4ebd8ad6154275dc6830bf93ae602a82449caf00d472b4eb7835e06b400f4eb5809e091a3a6c80d0e991cce39980069d6719bc3594eb1809e0a4c2f682469d5f06b41d74ead8ce2167a755c56b0a453aa624a848d0b3d3a9e2cc849c88230fac2084ea580aa1542751c04f04851e1e40687868ff708fc12080110bda0a5a39fc73f0ff53a8610380370c4608b274fc6650cce167a74ec5fd003e08f42fe801f0dee3a6e0bc83649d33005c14483189d2f081c31086bd045e003418b4e958d7a1b9a749c0090016090c2f682929d2319a41494e8f823e0bfa3c6c78d10161e4a746c3eb006e188c2064e8b87d600dc311840e8ebb050439dc73b0eb93a260088292894314fc1b2449b8942161c24d4e8788de1272742c57308b93a0e3fc87518fb21d42740c74f0f53200c3d44e7f8d7a0c6273ec207006e188c1154e7b8fee1dee401877a9cf319cc05482949cef19bc1494e758b6a15a42ef40e790361dba072c0e50022039a739c6bd066a1baa738c38b06ea0e344c64e6f86f20e3c4d44e6d8152167a735c6bd0c261b92734c0a50b3d399e0518669052d399631c86630d3d1ec63ff87b09cc70054004861f081d39862e485050ad2154271ac5c909ae11ac25b444b8b9638d221ec44b087a15421d0c6c1041a0d5c18d839f074202aa72fc67105251afe35f86f89cbb0ecc72dc70f0e1a17f272cce2b03c2117e0d4801e88b3117c29d84589caf0fac28e861f08213956336866b0b3d394e2b981989ca315cc0cd4e4f8fba393640987c49c9706a40554e498f8e20243b34e478b4e06d42e88e458eca390e40987dc9c83118c2424e3f88e612f271ec56f09ba106471dc65908b938e60a681989c6f172c20c846b09aa12da71ac419097538ce38587289c6311ac24b4e2f9892096c62b4e2d8cde0a5a1d6c1a307310676339859e8327067429f819287570eb42ce83aa9c5705c40d381e0877f171c0d083be8d0b1a1434985fc9c5306ac0ed4e27811a116a1dfc3bf1c4538962e185550b42174a711c165038538862d184d10909387e2fb85e5006608ba70ec125062d08560ff8214992f325c01480231859325e64b80211889) (ReplayFast.packedGroup 6 0xa0a832c4df2055418e3438432a0c3031c081505f8d8e144282ec5ab02721b5428a505b8aca1b1c29383f10dfa10e282cc599093d415e11c86f70c7d41562ee81fca0a700c40485051818e0702827c04501214136048904b80260542824c7bf0ee53c7e0268f1ea08f3eec2cf4fa18d8e3e82822c0310935410e2d88ee30f6a06d42be8484a08311b42fe503f88da125a81ec6f5060e1b1281dc5fd207311c434d84b48fdb06ac1818f7f075e0eac3878ec88fa71f4c3f650378752167a81ac1ab03c140ce00b8150a06317bc372500582e64012817c0a3159940b61f8849a9cab39542588476a057106425b5029882a129a813c031081540961f88510a04711b42cf50218116047271cc1791c71407e0ae81a10381407607387db0ba5406e2d086cd1c4a40667278510a02f169c2e981a10fb6039c0e050159c9a1f742e950138f6e1f22808c5131c9a403e3ee85d0a01b05c400f500b83b206ac1e950099f321c62803c8150e314016182812aa007187c20646ef88d612d2374c6ef0bce1ba2800c2150f0f1e1c17b4fff88c6129a7fec57d094d3fee2d086cd0ba2393c28a4ff982e204aa7fbc639048d3fd61db81e09fe7149c7f8ce8d06891ece39c87b29fdb16cc78947c58ace04dc7b187c503053f6e085807f10113a6e11b8e9a9e9b3d3437f4fb3818a045a7d5c0370c4608ba7a6c52f08613d0e07387db07ed129623184a49e433b8c3ff4f198b4e3fb278bc30306b93bbe01a840c846b08d405e4ed388d612da758c7330f253a66237801e846b08d43a74e9388321152747c12d1e593a2601680310a4139be02585509cb304b42924e478066149271cc173003d206e2b68fda902716b47d5480d8b8e3c82405c5ad1e2d1f8e2e187e29013173472c48078b86391a401c5571f6520062d08eee8fff16cc7a043a1802e0e823fec5cb1e851fee2e18f188feb170c7a647f184161fea3f5c20b1d6119ee300867a8fd3082c76943f98c160fe23f2c20b1d111f661c58e6e8faf006474c47d5840a3a3a3d3c20b1d25175e2b68e38838b171c0e243f78b86175a180c20506010bfe10282fe84270f9c1fb41ff83fe084a10bc1ff042d129e2e284a68a2b13fc28a451189fe14422eac5c30ba907262e381c88383171c0e041c78b8e071a255c5c5095512962e284a489531714254421183fe08423cdc7a70f351d063f287408ed71f943b54235900608d23a3c8030e8d1de640687788fa720343fa47b78ffe1eda3e8c809100d1ade40986b68e6f204c39b47b590261ed239ec81b0e79010e40d80428f2b206c3ca478390361e0a3cec79d0fe11eae3ce87aa8e931f643a4475b8ffa1d6a2f0c80b0bc111a640584688e67202c39946b790021ada2f0c7e90bc11ece3f585e08b031f5c2c047418faa160239ec7d10b011cde3e9858088d31ecc23440438e82010a003c73d000d1cd639b8006846b1cd40034201840208d27f7c1650387171c0e14fed8ac217462e185d09fd7005c18c451f8ad616ec28f4f338b923cca76dc5cd1db53ad61048eb49d93082c7644ea384123a8a733c20b1ccd39ce3108e729cff083473f4e97866a3a5a72fc20b1cbd38fe2e58e3e9c5b082c716422f840e08ba116c207045910261f58408881f0fac20746c58a121b12095c50b025508a610382288457081c1154227840e089a122c2090489091e1048246851f082c14745df8b92177a121c209048509061048240847f082411f45278a0a149a290c5050a411496282852488ef0fbc23b440b87d6102a206c3eb081912de2e584b6884b0fb4212429784160a5a148c20b05210a5610582948527082c14944b98b9612e225ac5cb096912ee2e584ba897b172c25e4319841a0c6218dc20d06350c5e1068316862b083418a4e1d841a38720efc5cd03bd07662e681d883b717340ed41dd8b9a07727ebc56f1fad3dfe1e88f7e9cf3082c73c4e2b8b9a38aa7d9c4cf1f6507862e681e09fd3106c2a84fe78832138422e4fe588d612727f1cf09003d3f86317865a9fbf172c20c85509fbb1e5c3b84fdb832e066c0a28f569e1317347844fd987a205dc1b04ef78daa3bda7ebc5c90b6e13a42ef4fd58b663c8a7e7c6d51f9d1ee640b87e50f713bde27f85b31ded3f4e3e588169def1c6409e8ef69e03170c7804fd181a2035400f4f638ace16cc7b1476f90361dbc7114fcf8b663eaa2e9c5c30ba53f360d08e229f971c0c7754fc98b3619d27e3c1e71e053b762e481e71db9204640988110e313f1640286fe9f87173c3984fc1829a3daa7dfc5c702ba070a79ec2071e793ef61dc83e09f771c2438385fc8f5f162c2ce87288d0f20243d7467f8d0e19fa3b6c7a70ed919fe33f85fc9f7302240ca4fb7816a323a7dac1a708bd3ece324806107e610e273bc56d1ced1eb63dd87ac8a2713fc2894fb185d62a427d7cee30f411d563dd87549eeb16c47ba4eed8b5a3bb27d6c20706793eae09e8eec9f530fcc2184f9f867a3e7c19f4fa7865206da7d2c78f0e73001c3ec87389e93169c0d08f378b8e3cda73bc6e11e912b361058e768a4714142de85229247248c05a8acc9f470c0c19e4fa189fe04b428a47658fba204c3b281b89f3f00cc1154e238b8e388a3e5c7e50f951d663d387589f3b0e241be89988f77206c3dd4f9b8e163c42748c20b1d213e662bf8577036d3e5e275849a9f2b)) (q (ReplayFast.packedGroup 6 0x370e6e18bff04ce2f326e1c25f04da2f5a6e0cbfd17da0b5c6014daf9b82376c6d782d71bd537066e18e17058637026e1c2bf059a370a8edc33d0a3a0cea8ecc055009e12da8ebc61d055e475639686969cf718348ea8e7b0cf947560148214a3a73a342068031050547462248e8c9e871eac3a54f338ae207c47994d858192132c7a181c49a53105426384a6862f1af418b4d179a2e34a41958d849a2f0c7c1908d16a39f1a7420f84b4a39b16ec23584d90d12101424b4e4b81b6392a823c5bf208d113e22786150062103a8e5c5151c923dd28e4c55d098e17428e3c1230142007a8c6c55d231947162ae83f6a387139c35951c18a5214c42e88f0f038546fe0bb83cf03d2077a8decca31af60ab46e951bb85760a428dcc0310c2a113c20651a3870a0dbc1c3898c988f468c6bb8259188d468e1268265189945962de85bf082131262669164987f3124131825704de30fa624d1a304d2094462451a3a34631028dbcd89196e0a9c6e851b5805a02528d9c3451af3049418d42a3a36635e464f82a3192935e61528d78a36732e46c582a11b7546c6005801702a546be004801302a546b62cf89ff839a028406f4923924627fa8d5c7590fcd403e0f281da942f02d408449418c4208a2480c901017202cc4a04901920202dc50b4d79855a35e26ccd07f03813606771900e993332646cc82ab1b0146a63378290a34f020c8d2c077003d468e12e8d72a34343d47bd519f802e055a1afc55906bd467630e8228837b16c405c81ba836706cc2bc81bca33718bc37c51998aea174288ac6592229465e2d185d0a32b1c7c2cf519381ba036c00f51918066149a8c7c033006e1482893d1270fb946362d285d0a3171af48c4c6190dcd461e2b485b522fb3c9c8be8f2aa30b16ec2935183835607da8c0c6e70c3e14828bfcf2b1e4e04948bec03502a145ee2c4858b076138ee27c8e3aa2f313e474651778c7a091a8bac691056d45ce715917103c220242cd8421096d45c62a68175096e45be239801e9db315ac76c4fd1858e351222fd1551fa245540ef81dd02ea117a8b6c07f00e6007a38ac715016e42528b5c5610ba545a6045811aa2cf192c3ce877ea2cb0fcc2d08e410f6a403a8b1c599092d45861e681ab075d457e0738fcca2bb14fc2a6845aa1bf437c7f7515b8842035c25b51598c3e116a8abc5f30dd544ee045913aa2ab069c0b881daa2a71b5440050158b4240528a8c4f902393fe60d38ff89dff069477f40078162001a8a7c64b00d21fbe3a487eea29b069c2cf514b8986118c254479b8ade1e6a8a4c1ad062d40360ba900c938b15642b189c489ef15bc27b845c8f9f17143e7514789ee022c2b7845ca28b06847df51438e061c6a8a0c6cf1f951dee2d586cd1de614523a7c77b0e9d44fe33c871aa27b0ac473382baa277196427c8458a2731a3c15d5137a26e44ec89c8daca2770a6c1538c9ea2730a8465151379af635e414e8c94a26b17bc3755133806644c6310822ea25f0f241e18a72939f157c4e7512d8d1e0aca4e7c5590ace273a895c6310c5e1542894c5a10a29449e3da8486a24b1bcc49f51238da624ca890c6f3135d447e1d78e5f075544760058292a0270fcc809511b851617f288cc1a30b6606e288bcc6d185e03e466851158832137c22e51138abe201a888c55f2149443e2d387f51c8a4242886c08d02de3942880d10115bd43be8778454a2170f2c1818f669e37059478d510195a61cbc880475f8ebe060a727ce4f1f293bd67718ef482b316fc346849682ab05640068154a213134405a8806a20f18cc123510195a61cb48808a02a20b1b3438c510389e6045a880c99d15c643dc57050ff9fda3bec3b850fd80160242003c0b5015a084c3d58006a1f7028c00f47eb81461faa87cc3cf0fd943de71287dd1c9a3d8a3b7c76f0fb543d67228f00a1e71af437550f189b212e2877c031082143b61f7859ea1d7188437250e9819e0702873c061020d439628890e387e21262870c5a10ba1437e7878e24a1bb031c08350db8c5a184c2fe4f1b87923c6a86cc67321af02a41494f058a7e14f41e58f04a1ab0694869c3c7038943460d58f9a8caf194432b85fca19f1864866c6630bf9432e7408212a0db032483684a8a19303240e050c7834a0f1c7df50c58c361032861c1a1038543062128550a17f032481450138b5239048098510a17b14447accf590dfd42ee381873ca17316dc27785dea16f14cc37f50b58daa04f469950b38ec6039c3dd90b1a0e20702857c0c7038942b607381c4a15717bc373479b8cb213d422e439987321e6c40c50a988de127a853d091214b39142e950a39e4a174a850c6bb0dcd427e0648cd4a13b152c22e509b80b2066a84cc4190969425e03b816d032940267718efb20113d362dd8f2d0a421b1c1f88f4ca12b15ec24350938fa21a1c7a65091834206da847c4630e7942362a78196a117166c24e5089882a1292808c5a10aaa13341f99010a10f035c00f5015a02a1452842c40f0c361272841c0cb094d416682c87289c6313647185081885210b462e507f9e1e174283ec087032541ee043819aa0f30c4436250778a7615340cc50758c461042735c33b1cd60d12839c54f03351f863df87e0a0e314c4253506f878a06947f7506d8afa0702835c04904f941460d09050a0d3166439450679d12) (ReplayFast.packedGroup 6 0xf94493808d0cb20a0a56bcdc101ca03245d84ad585b6459c501492984ca151c1f180eb0b9617345cb8bc301de483a493d21704c91e1e2e485cd03ed09968b38ba9124e3704132831d17fa2f543c38ba0924f2f448b38ba904ca0c745cb8bb917861e1e3c391dc924b172c2e48925124e2b6c2648ad6924f132c2698ad4924b172c2e48929124e131c4924bd187c6151a5e6c3450c322efe19d86bd0dc92e165fd8bd117e12ad68f28b848a8f0b6c1328ad322ce2ad45e38547177e2f325d6c5f50525151e1998bad0a8d29162488e8c8a8f16442c785470a920ecc8fd8a44975b0ce416d8bad0fd248225d6c5470b1e0ccc19c86c5156a088410385910b9a0ebc9048669175a006c2fe920d04720f625d6c2db1d2129161b08a44956b0b6c5d6822b006600bc5e68bc695632ac43668ab49c57002400580e89b830b6c2e68a5305b60f1c1e48ad117922b3a612c3c714a509de1478291001609da543c0c701962a1a605c20d04160eca5facf9b0e612fb6024808e970b2e146124be384160a542fa801e97a30a6c5e84bad8c3a188490442778bca08aa132c277175a2f1c13283dd17c616442c785cd22ce37045f68bcc84cb2f1c90a827707ba2eb46e08bcd181616442c785cd04ca2fb619991fb076638ac5fa83d884cb370416d826515222fb48f34e65973e399454851e58c6609028f0c3d9075d459e5cf8e659cca2f426e1c0291b8529165228c0a9f7f00441494e65854e2fea624c6130cb52ffe0d28fbe977f17242e68bd703f52e3e2b18c4887ab185c5df4277978e2e3c06283dd04ee0f5430e921305b617242e68bff005e2f5c1154bffa4261abc08b4bcd8b9215242e6853923d10f565e380c5173e0f7490982db0b9217345e88bfb054e097c54881f9010e399213bcb9f07ba09dc90982db179a0f543588617022e2efe13c8bf287ab484c2a385c90a92173429c9209066a0ce41b183d503f2459c5df4bcda4260b6c2e485490b9a14e4908835317fe47843598111179a48228f0c5cd22ce0f5a5ffc6b10c2e09d408b8bf3805e08aa13bc3dd0b9a2fcc1ee921305b62ffc73281110b9a0f5c5ff83dd05b6459c3598ba9241a09dc54851678b1e16441d991f12419399608b82650d620a0c5484bff97a20ab460e4bf3a3f62fa618183d897c748546054bd7810e07e25c7c3dd171d2f3619c91e8971f2f8c6054b878d62046a5c2cb85171e09845eb4b8584c62fca132cb85179a09945c34b8584d6097c5c24bdf97d22f7c12d8bfe9b8702ec10b4dc18216484a5f4c25304da2fa2612cbcd170e09a45ff4c1794f60fcc53a4a458b9a29125e5cbcb179a09345ef4bcb84a6097c5e54a45a25e47e459042db948a0b6a5fac5470a920d941b18c0323cd2fce1378b84969318e41204a4597f629145a44be5809e08fa5f1c5cd17c629fc8fc83bd1792299a5f1c5cb0782033c5af4bc98b22163c7884bbf8d6604440cc4bbd8c66482a5d4cbbd04be09341328ba8977b370c1248bcd04a609ac5e5891d17092ea61248dc317be24745c34ba58092090a5c5c049047d2d261298be2948b09245fd826b04da2e2c60b891d80922446319824285b72d2416d8ba9148a244448e8ba507c61aa408c4ba596920b6c48e8ba5177a2f241678bc2977b2d241f182da923b0b6c5a483e31752291448885cb0b9a2f0c48e80e922ce013c08e8bbd0d520b245e4491d9786028c15b8bbf0d460b0c5e449118b9617340728911123a033c5d24a458b9617340758a4501ca2e925d4c2db1692086415d82b117ca2fcc5d48ba587c62e925d4cba9059e47d25f9ce2b0146459c13d42db96920b6c10c82bb05620f945f28bb317db028c8f042db8b22163c16d83af0606302c2e68bdd94960f2455142db97ba2fb42e682db1762292c067921885b7028c71682db18492fb68f283c7155129162e585cd0196031c5224bdd856e2fb45ee91fd17e52f762e582bf058a0b345ee8e6517e92fb62e58bfd17da0b446e08e6517bd486e2c1853906660cd479552198b962b028f0c5cb0b9a38ac13d810b23c1485e2e485cd184303ac0fb4b4998422d2290ac3df17f5300e2e6839f07ad2ece16d8bb297cb1a848f8827c85b72f9416682da97cb2f945fe4bb3976630941658c029693172489c87308e9f15745a440bb8e9e02ea909c5c90b9a07ea908c5cd07b1483e0728ba4a40b1ca43984c21a40a16442c78c2123ce0ec2906c5910b1e151c2a485cd23db0ebc1b183d89843163c2c18c21055e47b2905c243002a17f2904c58f0b0647b639491ec984348142c8858f0a8e15242e6833507660ebc1ec83631c5647c46108bfb059e2eb2903c23d06c5481610c920523f6302a902caa9156e17341dd8a4a97cb0b3c1648bb11c562f92901c3c714fd480602491ff8c72090a8fec2c30b96309415e8e6517c947ee2e683d6a3f317341e083b914e547de07580e4a3eb0f8c5e451678b96173402280e883ff181c312916703fd47ce312864aa3cf17348f383d897530f8c5e142db85b62f7c71582df1751479e8f383d6a3e3172c8f1c66f23c547be0518e2ca3db172439851eb8342169c0da51e9833207e28f3c5910b1e479a870c55521c1479e18183b2a3cb173452551e38c721a7a8f0c04501c1477e31c8ea2a3bb00a41084e2b8b96173470bc0a3009e03a26f5ce2b07c607626edc32b1b1d))) (q (q (ReplayFast.packedGroup 6 0x3ee41ba8aec9f7305bc36685590ae628240d08eed1dca04b47dc8934a6330f743985317a62e1b4c58953179626156451e88138342204a98ac37507020e344cf4fff89863ffa989c3dd1f854c461b78b20a61f2c041c28ab692730fcc987492f925e0dbc49c52f388c64bca987c5590b521442986c08d22293fa637b8fe8a6172dfc73b8b10a2b315cc046821920ee2efc1a28e6b22b14c2630d8408a60f05bc0cc5305818a044a981c41909c248b2980c16f25ff023472952fd8b5e44fa97dc6df0db217f2218c5630b520fcc28886fd086142f62ac90bca5f3190436386fe88ef19cc23b4e41898a390297bce5b0b3d4bd61818ad6a443488438b44898f721222979c4c5094d4bb69768488a17f133c23190be9d9715a476544dd8ade106426e84569d870fb476152df8d9e4b7a978c38706f62b9a877c4dd083215bc8779240a5df13948ad52ed87e21b1c8f452eb8cb21aca974c219256d01be231806ea4bf16bc92f52e7843244e25f4c3b317d20ec2349c6dd0d261ca2972c4e10895129623187bb0e7a14b425250ab8bc642aa1ccc3991e254b8e2f485f90dcd48ee2f885f90df248ea7fdc5f90bea0fbc7fd4eb584f63ad414152e18be2090a96fc6cd161d4b7625e86a9096d4b6e1e48b32a5572efc19d868b25554b6602280dea5af0d941ae86f5063145460449150a0eb00dc83a52d5870e0dec57552d3806608b2968c08b05014b3e019927aa59b08641a251b3a3660cf2965c5e50bce1c42964c12506314b1e37b8362a58b178c37c52c3847e0904029863ca58315a47659003124d4afe121805306c14af62248e8908194aee0548296883b107475e52b98cd20a5295bc073046e09ea95ac20704160ac2959c36f16654ac671c8360a55f1b847f952ad8a7a14fc1b152ab873e0aca954c21905754a9e09283aea54b15647b252a1a542269c951c37b15d94a861c3929f86de26ba4ccc38f13314a7630e822ca53719a414b52998a7a14fc1b052658a7e14f41b1923324c94a5e35d8710a52b107403d845aa52717942f986e6a5230324253528f808a023a946c9d107e6271a945c5e50be61b92926c27d249a0a0a944c70316814a1e29c859ea50b1af492850bb8b8e42ea941d2331ead4a0620e845ca4ff0a24932527d8986465a93dc61d045d421e0699086a4f30a241d852778cee0ada93ac621045949ce3578118a4e30f1c5a0526f81ce3c6a936c6190dc949ae363926985f20cfa933c5cb08323af291fc4cf082a48fa932c237003d41ae8358282a4c7157c2d186d3203149867218f12a4a71bd42fd9252a4bf1c0c89f525d84460aea250c53d0941496e5d0821920d741ac0485259843209f292bc5e3048d49560248092a03313341f990190ba1494e20c8fdf15aa38e2928c6210dcd493e33c87169fe73cac2b58ff2a49b012412347159df61ed42d786790e29492e85086e706220eba924c4d1232d455e2f29156a48f081c19d5245850e0e6a7c2cf8507c1490e004800b01bd49062b784dd1df948fe23180c90382425682484a68aef15dc84a523d8dee107c7304b618de62c8257fcaff0d9e1b3457d4aff95fe1b4c5b0523b87da141c2a84de58d621abc6f25239861248d291bc5e50bda196a91ac1690255423629e908ca46708341048362a3eb05bc8fa819aa46337346eb850f1a4148be20e8056a45b117422b8615082148ae27a85de80df13fc2d4873680db053483e400180da0004037522982de066a85dc1a52175489e0b7907a90db21b4437801ea44b05b403c8194a057138481552238ade13742ef52219fa6144290fc53b0bbd45a627c9168a43b13942ef853b0a7e12dc905c59b03b1475e104920a977b08245de41ff84c607fa73dc2ad1cf53d762d88f5c9cab161c72a4ee587823b92848c66923ad37ae0b88dea9bb70cbc6ed501b8aaa406a35bc5a72121140e28186b688d30fa423443978c3e0e5a807c16b201d392e2398e4a938b159c4e2521981460a3a868c3d121a141762ad905c87f300ac1fc4e2982d638a2493c569124d44ce19c9132a42f0be41ce8285056d48562ac8ef68eeb1dd40e2516f897612e4210916e95b70c0c110821f15b538a60f28e289d7b141475e4e55814a3952909c54d0a7e1964354845ca42305bc04685d6a41f012c21f8424977f2efc1a24ef79f9e15fc77b520d8356173438585bf0b3d48260d581d8a3fb078c0b5819b1e123d5a8fcc4631a5147d629e8362a3e3090c1b1477b8aaa1dea8f4c5690b6a3c9a8f3c3eb07de16dc2788496a3bb0fac2fc85e90ada1484793814d0dcd449e7e987169ff71c442cf4f9b830e15425eac4f917a930fe61f8c469ebf13cc0ac43a38746167a749d1bb0565389e2b983eb07da19647134dc189b205661f583ef02b12ff62d184c308c6449c8704bd587d60fb40448bd18ae6115a5e1c3eb07de16fc7af4bb99dc63d725d0c21905052e5e46c88cb07e6239a56dc35d046e08e475b8e5b075d2b5e10c833c95ab034c23984b69253137c74949278b6a14821cbc51d081d0e561cb857f0729202e2ad880a8e3b18b433585fc8e2f1c5c2bb871c924b157c7fd426585b617348b38a531252099407582db22ce2b540d08927124a2b5c2d385d50fb6039c6e08bfd174203bc0e24ad79252099407582db22ce172c2e485cd15ae2b6a493c54712520b6c5d491671522) (ReplayFast.packedGroup 6 0x3d4c279868d02b216fc54d8e77247238cc56286c70a2214541f8812d092e11bc9414f53a6e610d44b5838b257a4dd41c085a70ac62a6c55f8e7706062b148088f532031400e29090031e554dd621a872b07162b1c95e81a107164dcc4b584350fea1f6c3ee87df01ce3934343838126ea0eec77c81c5153614c40628e7702322b1427990a3157d4dd61c58aa8a147133421847a3a1461e8a498c5bf0d2a24c29b9c38d0716265a9b8c68d1c654d8e1c0838b071a262a4b5c4350e5625ac8a89362a6db0dd4599536b9622204c5bf5239828648e29b1cb6d12d64d8c043838b15754d8e4b58193025a443c51651699e1e1fd24b5c4350e5625aa85ec6c71d9525ae4b5838d13a925ce36b907892d742f41c6897307820e041c5896b0fea1f6c8b4932a92e70e3485e843512e61f6c1e0932b071645a60629169132d4cae07381c5034225f24bbc3df1a9d25ce2af87f51c4a174c4bb85a30dc2147c4b95317941204e451b530f841a082c1d54f778dc23dda85ec38d138d3b4e0ae9316886b4d8c21a8ed31e661cc27b2c55f0ede2df227bc691057510d63b38b590e623b4c2d7932b0ece13ec21a8b6116c61b3427b8b4f07e642f432491f9156d13de2ac86cd16c216bc27b88051c9a3d94096907d0f9121e67ca8b0089ef022437f86411eb6153427b47c9956e1ec61bc8b20886b1cc4769857109f6177c2c3932b0ece489c9b6930f244e05bc2d781bf24523ba402c807d00e202240968143169e158c5b18f6507e61f243d8936f16be4dac21a864910f221dc00f44358ac642f42978434a6df10542608432a6db4cac3b386cd16c54dae56a91cf0a96090c1b1836526d30c0c1eb4ed38ece3b4c4e053678c36186479353659ed604b435b4ed39da64d8e3b38b66a6c31f043bb81c0a6bb16cc9ae535f88de11ac0744ed39da605743b3935f09f639d45b187c500b204729afc7671f862d929aec67926823dbc38d4ed38ece289226dc4db1da54d6e7648118a6b31b1c2925357a1ea44628fcc08702392d6e08e811309ce03148fc8b5aa50705bc0c9908d25054d562038498a6a71b347e553518db640f279bc5a51e6d4d3e14482b093db0e2c1ba89eca69b13cc08e4faf87c23ebc0dc534b8d8e2b5a91cc1ad247142168428498a68b0b0c1cd47678ece0dd49a28b34a693020c9a3c14903254d161c6838b26321d9c51e81a11592275c2b892271dca258a9a1c4f11ce94d062d880b903714cfe39c839b072a1e3c3828300a67b16ac3668f12a55713cc24d52a5817a3a0c33e523f8faa1d7608f875ca21b17a400f50bf8db61b124e2c4f302311d9e3b39318926311ac26d849c8ecf27142b8893125561d9c1ba8a15217216ac2b88ee9146604b495287c30f7642fc91f910d257b0e2c4fd523f9dd20524519850d145a102c1c583f313f635ac91384cf121d42fe27d84e309ea243c51a90bf14591d9e4e28571217227142b892ab0ab21b340d08eed025a3ba41ba85ab247e2cac95e893f016a06e43b3876d0f8e2064288871708f6358a95ecee920fa0e2c551523f8ae23ba40d084fb09c613d40cb815b165624fc596923f16494aae9558a37138a15c485c92bca55739d427792aaa57b4aac4e2857106ea2cbc95e932112b94af6913838b15894aae4e28571126239d42da814d124e3cac30f92bd0325439614483b28ebb1d743c7502185e60f824e2d0211fae16dc2778e7525560e344e289d1136e1b3487252ab871a4aaa99dc375165d4aae49890210b6e13bc2ef853f0a7a14ec7eb8e75138a27444be86cd03420dd477689af025a0c0c1c58361132e0edc955899d05ce1dd406280cf1c6a2732955c21925554c9605981b8a0434084946c38d13954086992838d12fa068494684f512fa06841c5899720423b9447b528d93a21b342ac85af251a14443e687c70eda20540dc8717016a11fc47b84fb1ac54c9673a8f4b09c613d41c685af12fa23dc4e689c703424c9299cc04f01bd00e62018e89231e00e2844c4c121114cde2af8b7ca66b04b4999c5ab254924c61ee8731070224c458485b709de177c2b89331871a269a872c5ab09fe3c4c407881721761f2c23090e4a65f15042cf532d8b563c4a915c12d221d3e163818f850e31487e2db84d7243e1bba831c5710bbd3b4620291e89773418c3ef4b7d8b4a174a4d1c5211da23caa498c38116fa4cb44d18931141115de33c80b70aee4bf2498c5af034224c42af85d30fba2ee449a49319dca24c24d1d32d07022df44d18e750ad216d491584e3141216bc0d08935160a4c94586532d87ba268c995cf4b0e614ca61778d4ea64f0f040e253139ede06e2859c0c908c642cc0dc4b7da626268c5c18a3d0b6206842da85691cea3d2c91584e316de258c5be9325816a42fc0dc876d0f814c860d08ee4a63f0b041cd531b8d9a35a298bc1a10782070a4d1c9a31a270e0458749a38dd2268c0aa855926361b346898d6d1dee4c826b6d31d1411268e2ac89a30dd24c5c3668fb903423bdc1ba8eed025a4c642b88479160a2bb41f9816f1ada409c0ca4fb987022822409c5590da6204a4d1cfb9263e0e041c689a2a63f3ee40aa931b0d9a1ba4689931f26472824990c137134d4c7e2ac8ef7263b0e1c4be531ba6360e344d2531b8ab20e1c369881312f53ee67dc8b0f26361ba43678d68a6372e047dcd3170702)) (q (ReplayFast.packedGroup 6 0x3e5e3468f96a4df0c3c91a4f4d8d0e1f442b68f4c8a07140c3d95247841a491a914c0791ca547d623584b8a3d71a5439451998936127428e9068a1e31c0c2d28b7d21a7390c38d50b18b421442853c50b0a120c6a852c46b09b2127284dc059033141ce26c8b5307da1bba836c46b21e12d4e28285cb08d613648e78b529ee7172c7b95025899603243dd80e70afe15ec8585005880e14827accf1b16313d562e5846b09b2473c71886890d022bf24acc0cf12b13d1623682929cc703248368531095510e60d2843889ab11ac26a90989b53017c0834d178ee6039c3df87db2332129a635c5cb239e2bf25dcd26f0fb520f626585a30ba21f6c07387bb10792d6e812849a96a7473497b4afd8bfa396c7a24af98af2174241ec4630e6b03248584439818e434a21ac41f0ff9056639a8ae908723ccc5a9883d010e056457e83851565061e2d390a682b30564574883d26d6109c21a843900fa16fc279868d15f2126c2cc840f0c3e1ca20accae9107a021c5a9843508721cd45ad818702b12d6e39a8ae9087210d42df936b16a620f45ad80870ada01f40cb8f2d0a4205a493a831707d613cc57c846b08de3d5c44988b9098e345a5adcae9107a021c5a9843508721cd40b7815989e62be40ac846f1036224c1c2887695f316fc7aa4aaf898e2ee48e4483d88722ba47998735107a2d923b7c76f0ba120f621c8ae909e647e421a84390d1a13cc5a9936b0ac616fc39a883d0b4e174c3ed87bb022a1274062846108d634a457c8385155d093e6358d95049e36a25a9cae908723ccc39a8b5316b6021c7318b1f06f22aca731cae916b62d4c21a843926d61cd403e8e77084e16fc279868d0936103c51286df1c664dda5adc73515d210e47998b6516a610d457484391cee4dac21385bf0e6a06fc279868d022a126c24e846b08de03a47318e3326ee20f25a9cae916b610d49b58427087201f473b85bf09e61a340ac90850936166c237840f0bd62d4c7ab818f20092d6e57484351cee4dac21384390b7e06fc5ad4e4f8b4e42948f54b5b89e6064c0a48115210a2d6c9af45159eb214525add07302de013c1b2936923e92d4e9148ee900fa01c40a1801f15ef11bc842452f883e154221cc4350e6a10e43958b64887314bc2e7936b16b62ba439a843915ee2d4c50f8afb9c9e389257bc73515d2173c5ad936b0a5e10e49318b628873157c57b8afb099a168c80883f30ba204b43ef907d0d0e2a54324937f087114be39a8b590a5e4dac2af84cd0b46174484d87352621426e39a85cf16b614bc3ed80e715ce3f34502452f8e6a2d6439a8ae90b9e4dac0b7856d244e2d6c9be855f0b4613342e887df0fa21f747718a25156e068432493050a5e426a9bec7351601426e2af84cd0b4617443ef86870ada426c21b536ba6d645445744b5b8e6a2d949be873516b22ba421a8e77084e2d6c03e840b010e01642b18735099a168c2e887df0d0e4e041f98b62a703158c21c936f1ad619242738aae96b71cd45ac85630b4613342e887db0f762ba421a8e770e6a2d6c808812d032541ce29e9072a6ff01640c9537d8e6a2d9441e81a10abe169c2e987db01ce388c9b5873515d202242b9922916414dde2af85a70ba61f6c0738b2120de2cda9b5c735169d4d2e0b4814303294cae1f8812d0a254c1637f832f036d2ba639a89c1086a1cac57452af826e1452574c73516ca20f40d0815d1e021f6c07381c1018a2714574522b8d2a4aa27a9c3c71e912ba621a872b0e6a270441e873515d22d9441e8f010fba3b8c39a86b7026e2d8a574c73516ca1cd41c38b01086a3c043ee8ee30b7a1adc09692ae941b3cac293856b1d1926c630d841092d725ac4c78385134125ae1c3838f152920f639a8a2490770dec54f473590761cd45068f53086a25ac3958375107925ae41d8f530e6a2834913907d0ae215b4096910f26d5222e09288418066055a41ec38120fa48ac574483b92d628347a9873506ea41f409684350ac6443c41d872b221e2cca41dd2270ae241f40968e77010e06840df83c110764df4385830326ee23741738eed2696222a41dc1a1260a1dd239ac4350e561cd43adc375071a26ba39ac38d13aa0e041c689a712d628341e0875b0e6a0d1c1818a0d03421fd43ed80e7038605840b18531071a4cac06287df0d0e1f747268ee30b4e0e044b5910f037204646ae8027013212fc10282ff247e1e3c21884f310821ce23adc83b0e6b06843fa87db01ce070c0b081630a620e3499580c50fbe1a1c3ee8e4d1dc6169c1c08f23109221340dc8119004e026427987350eb6272a41dc38d0fea1f6c995838d107a20ec0d087f50fb6039c0e1816102c614c406287df0d0e1f747268ee30b4e0e0488781b90232009c04c84f30e6a26c43adc75b21460502508c07f1d6d0e5e01a8396941f0ab46ab496d871a25b2506c381141210d47a9837526f21cac0df937f0e16283442e9377142128367a9843526fe1c2c9bc8e7712d60dd483e812d037e21849bb8a0f2022200450686c726e316fc9b8537f837e4df64bb83d71abd4dee140827b0caa08ba9bcc38d12f94dde91c9349010e489c1819265035e2fa40518112a6eb4acc5885373825a3c8a7a9cf53086a1cac941c38b158d3d4e95e838b0fea1f6c07383bf154610d44b5937307164af49ba87f50fba39341c085a70ac6) (q (ReplayFast.packedGroup 6 0x40a20c1c5b1016a39020bfd05b025a060c37e817ea8cb16f42cf5463835605ac0f181daa75f07c49d7520982d6078c9045461899e323a809c5630d9a404aa2fc083033105060a085d4a8bb426c083545b876e0f823a0c70309fe1b343a08817265942ce0d080b5098a42caa2cc4391dbe4462a2bc43909a241faa2ac15b032d514e0d087f50fb6039c0e280cd2186058c0b08531283a1f7c34387dd1c9a3b8c2d387e3221e0f840dc813b21460b9c11a545181660422a0ec3c1215d3f767ee941ca89f069479b50598b7e1a5482c544d95520f1c525544b8c420eac19a8e94a75b05ac9d653d98c424f626bac20d04120d72127d44b1aea0974127544b841e09a41275449804a325aa23c5bb07f6125aa22c08d1ca10b8e17682e2a8870ee49bb4fa3a79e3e8aa20c3cb07c950fe73c86691daa0a52544c0ed030529765448a5ca87b083410583b4a87705ac0ec4a5d94ba297a544c6cf0da62a223d5cc8b01da30d2033c7ab0e96019a060ce81018129763668a5ca87305b473754379a6e351c1508c8aa247448c4ae44418882012c21251238d9a448aa1ac0d9237d50ce3668fed1fa64ccaa18c00d063550be191832d1b0550b60928e1d07960c62a15c079010a50a600f8eb724f1509e34d9098a84b05ac0f39208a8470a2400f5421878e431c7ee9244a83f1e54a0e524583464912a0ec70324890eb638183ac8f471e8c1f0541b9fda04b417c86c7068150660738795282b4c7c8735023a04617f29d6c1e70ae250549d6541780aa090aa0ad3eb03b50e663818398a8271a242fe4aaf8aba105455754119d12400aa07c5b51d124b028cbc4c3232e4ed43ed540d8c663a8aa05cd11065e35a2805c615081d11ee23d842b04253f46348849a9be7402c1ec4d599be635647e88cd69be737cc16782dd1a8137ce6688d4385923332198c0110016024a193c2af07a9092e69c8d4f0496350a192c3251a2a363c1948d82864b0c9469383271a650c9619883251be550260788c8aa80f0044005808e8d6b1ad418054058ae63b0c00f807908ad4f7606c84e727b9500e0d381d8980330042cf521d86063c5c1b0863b1d451396272921ca12b033c1e081c523824252035c16d03c603540ec403f807e01aa19bc3371c39500630986e6a7ff11c425e53fd8026005c07153fb840e082413d53f99dc61f742ea4ab5956a4b0a9fbc1ef22a14fd6750822d0c2e116a6ccc1a10abe169c6cc4d818abe169c6c086b6a7e7157c80b53f183de02240c953efa76e05068d58104827f050409f85ad0a213d0e302842d00023d0c10953ed9c8a3f529f5c19b032e011401691c6a21b081c886822ca7d300bc9f3c61704594f96576837915354f8e285850502ad4f862fc800f0632055c8468360a7bf1af418a53dd82d63c240ec811b034e3d5a0e4c1a502ca0f140e453db8b5e02d46c09118a7b30ce496953d781460a5a9eacf811d954f4e0228091237b002c0714c95a37a325221bc52b0a6210da2b2c4cf18b905fe2b2853102fe10da7c3c56d1f0d00e62b58038a7a30f2c9e7830307560d7419d833d047208dc7c086e30db60a342fe53cf87962b6a9e6c67105294f2e6f9831f1b1d37be17d8deea7930d2c6f853c78b663b8c77d8fd5217a3c4a9e2c763101e3f547f690bd825a42f28c0c56d0b76460479653c39c4a390c7f642e384660b8a9e0c6690cca0ec29dfc4b50972108406f53bd959a004412153bb809209cc04a51bda77646f41538cb8a7770ab41548ca2992b362c64a91bca18318f486053b98ce20a4239ac7bb01ce1cd29dbc5a309a217529dac5c50b46423a9d9c12302a14ec60f3816b20164eb26d4c4d31b514ebe1ee8158a6c3134483f8f1aa43b036490e81eb0b0e162c25b8e638a9a0762254c4cb1cc61f6c9b084a8a75b05ac0f381dea7570e7c71653a9855e49ea7c8cf91034e47f29d3c6691d914e960f79226a73b41bc997cf0f266d43ae875833ea57f169c2e952bb86ba17bc37a92bea1cf06941dd81c495f3071c0e2852b15f1398e3dd80e71cc515d617a90e6895317541fb8575095141262658ffd0fb6412290ec1eb243939562cd8e54a2531554894526f835a49ba858c555216141e637a9078a44b15cc9124deb834e37aa760c67325753afe1a9839f1d7e3b0414b4adb840e2b6a8e5c5ad239545c60b89170a127158c849529188da19d2930c5a524c22df2376c3350d7a1bb27aac46b0e16302c34684d9265e3d54394861f18d5412606484cb273a0fdc2bc85750a5207148249290a673028c99c44a98a5612a29b0c5790ba912a6064936109514e8e348849ea74304b4400539f89a647129cec4cb0baa3ff43ed539b8d621aac24d53998d224e5e275849c902315fc40887a0a72b18843764c95855632529c9c617272300cc1174f319e62060a9c7c3ef07d6127a9c6cc7701f233ba9c5c7e1094d4cbe387869b265d3ff63dd80e70192071c0e285311ff94e260ae81c6a65f172c23584d9265e1bba9c3c0c705de0b82978d2f113420dbc4d4533187024cc28aec08d0cb245729bfc65326fd45762b9915d03314e1610c833aa707168c80ed01d08714e0656c8219157d4dfe32685fca6fb1a4424e846d25760ada876c50721d94dde17383e0a6d71a4424e536983160a02875d0eb06754d7e59c930115514c1670a8dbf053e375a97bc077260d) (ReplayFast.packedGroup 6 0x2d442b87fb10b9160623c942f09fa236c1f5801b002a160c2c081bf01c22374415882709863cfa2c0c8db07ee50bc2c1855909fe1cb4a5d8581103e20ac0d191968b0352ec28684790b8216a42ac84ff08c60e4c2e28507098a479c2e68ffb033e16048cb876d10ba23a405a91188b0711e4a1784fd07ee236c42d856d1f6e1cb48ee94bb0b06162c9cf94bd10a22e544104fb791b6006c00a81bf01c220d446ec4c5213d216e46e885b12ba130c7db5113a85e236c1f5856d0b7a1484096948f10421314889548f87ee17340b5923b079e52fa889d4bd10a221ac05a9112a85f1cbc1fb539f9e1a53228f3c85110422194a47886e9c4f239c36688f087ef0fdc4638e2721130e344274e279c4e0e2c4414f6f843209fa7a6c1e302d63d6a5cbcf6f1fd9214e4ae88298fea1f9c3d294a0903b032441a43f7918e236c1fb88cb10c2207441485f9072617d4395871109f617241f588d90b6e479ca3f86ab03d635846b284291ac520a61c6872b0b62118c0d185c5109e52d4473874111e1207621888d9086220d40d18f5d0ed21edc0c18b97071a213c39594b488630fac1f7942e87ef232c46388db082a23b42ae84c707ee49f43ee87df1dc63934343886103463d741ba881d106a21cc455838108620e3444e88e7109e078c7e0481d8b46068c23184c721290fde46d88ed118e214c1fb8829273e1f9c3d288c7294220a21fbc8db118e23b442984c710c2169c2ae83f70fba3b8c5e18f23025a1f9c3d287df294220b47e59353071a1bf44ae8f4d1039214e2638853211221660578858a11317d41c9801b052e0fac7af84f31fa2532c57148538bea0e4c00d829707d61c0c2d2918d0fba3bec38d8677211221642798fd110a6532e1438db6a1130fac95580ae9fa313cc7e850838b7647726cdc4c108c6105484144a783463d7216cc4c108c6105484484a705ba0b3c16c8d9aa99305ac91d54c7826e50caa62c1eb2685530e27d81eb1ce95306493913323d13f1638c8efb1f8950be2db84ef09313c660d185a71e321d960598764a033155480c53cba85e4f2aa5fc01b002a07940b580e303bd41fe83f90c2a97b06940d18850a9170324a454b958b8a118c2d88f5d016a1d8c5ca873ca9771c0c47850ed8e1643b2a5cc56d0a4143b62e681ab21d951ae2af812d28d552de2af946aa96b16d48ee54998ada52629f4c27927d152ce2ca858f0aa10206040811ca9630ee45a054af8b7a3c9aa56c0b90166255a67ac2cd05be33d275dc68b1d7552ae30c85fc8ddb188437654a983a64b629b7c0ef18514b1635c92c50dc946f600491bc8f5b10541f9846326de1eb42534f69829a3da27d6cee322313e7e7d68f9ea94f00bc04a510784f6441c14154a5a472007aa51c72d15a540f622e845907fe3b0a36cc6d9207952861778fbca93f1bd4a4ec31106c1526ea4393b69c8b02d49db8e45036552660a68524a92f15c40f390b8a92b157c0b29493818e405aa48c72f15a5076e0b583d303b5523e05a9012a91b52048138192a91702d46365489a31e44c2860c1d301c93a9675290c09dbf068435b8edf03854536285914ca90f39147ae419d833a0ed219bc6bd066d435e2e683cd0356167c86b83b0a90b17bc37b831906c14136016904ca6c3168c9b0476f8b4e06843b7507b83de41eaa41c08703f5520601a840a96a716ec5a9547f803600740d890eca8f7137c84c4fcf83423f3aa29c5ef0cb54e064a09191044d4cfe2d890b2a21f4efc072447b896e1a7a033c03b004a182c215847b01ea019a873c56d1e4d3be66a4829f1a9d080601e862904ba0802772c5bb2321235646a8c8c9a6b00c4862494f88fa03ec4a74c899dca353a14dcd3519120a6c6424d35854e0a7469a4ee5991a0a746a44d578be61a5a6a3c42701212da6361831891ab235415582a51a8d23566a5829d1aad08d651980af871a272c46a8a850342236446988d71dca2dc42d68813161252045b987f50fb61f743f380e70f2a3b8c3d283bf1656443c0dc812d026204ec11a8ad9015e2cec181833b07162afc9808adb16d20edca2940af815e0efc0d083bb1df20f840b1829d267d08d646a8a8511a6235c14c938116760eec8738ef907c202640b180ef04694e0614c830306760e2c9c0528d83e20562772c38d13963b945ba8e7728fd23569468a3329022dcc3fa87e70f4a23544ab8f1d07022c247728b7506ea0ee4a3d8b2a91ab52045b987f50fba3b8c2d388d911aa0e04584948307162afaa41c16b03c63c249a4907d025a050c0db801f033e01aaa40cee50e562dd2772ca33251a51fc38983dd0e621c4c7728767150a15c4a408375165552067818fc11dd22cec5b8812d28653b961c68ee5139551fe1c08b089dcb1c4c1ee8ee5150a079c7e18b72a8fb39f4292547ba1a22ceaa3cd0d10e6151de0f58f029edf3dbc7ea5475829a3b2a772c713071a272c0d08767263207c47728956a32300dc8c8547380be13240815471a01a15428d5c087022512ae20a84c9095515d68d58574a07b1c1c81e513f8b6644faa28c2e928a151be2d380b305e60502a36c1370a252ba60fc8ae8a8d71b3480a47b98f721c6a976c7690eda1edc40c871b0e2e15ec976546983d20f9297ed3410afe4bf281bc3a7206d4abe2d692aea00f1f1c2bf90068073053c01c54678b5a04dc0da505b8992))))) (q (q (q (ReplayFast.packedGroup 6 0x3276009801701bd0e9630986ea87470e941d149598dea3b1214dc29b286d1f4e06389588cf71b3449c46258c02189433d87d30c9532160128f42990713449ed48dd8b7e237242bc55510ad31fe05194a889db13b40404c7b83de46aa2adc55b28d931de2b4940e989b168c80c4c4180b2512260cc55b255d30462389426981b00bc9dd4beb8d725002468c70d11a11d9e389876697ab164c72a4477815211da5cac2ef05d22b4a5c7cea30bda3b224b9cd751d3925ae2849252800f0f9c00348df8b7a466246ecdc11ea9236e2dd90728a2b156428a44a58b8a129246cc08b1c75234637a8972919b4d8c4b548cba1fe41ba464c5a720fd22fe1e38fdc8ff713449f745758aea1fea45dc1a126492286386907885530aa41558c8484cf16ec802425984b238bc136826b18990966129825b04b2315a126c267049a094c12d8d7c84cf228412f82671b3d22866b9826d1aed077690c81dc90d335bc2418d6a90ab320c1918c7e83bb07740d4828e9087210c6d582cf19d1210e16482c71a1d20f6155883d05920b1c63d483d993a0b3c638482d9b4237a416e8cf2904b05dc96b42bd857a35141618d3e857b0b2415e8d4c884b109c212481d94fa1b3453d45f18d2213cc7e886b3089e045a0dac157003e05b440d417d8b5a02c409d81b4815f236c0be88610be202bc3fa87db01ce231c0d080e1819e4c9a057c5f1108623b446d817d107a21842f881bf0bf2006c2f48015296a1b9494680e1015e22fc45d88250d9a032466c85dd1a16131421888b6815f4a3441a928d103a16cc8598431015d207621880c9103a234426280b50bba31da40ec82d291623422f8c861107a1cbc42a85f11039216e0b7856d20f5207647888ed25c622743fa87dd1dc60fac57d8f7d1f3221a447345f18e5e05f443088db114205942f888ed103a4fca2f8c85b107a215444a817d037e17d400d85f1002a07bc074869f048e3562450c85b107a215445588958bea17e400d85f10bd20f2c78b910b060647741d586e523ae22261818ad7052521a62b68e5890ab236c0be88610e5e213c41f88ec890305942404845843239aa41ec84510aa1cac422817d11b620f43968f5f117a22dc2af8463098649f43ed87bb019e41c46cc483d82fa0684395884511b61cb45e188bd116e20942af883c90ab1cb442a48458e5605f446d88ed0abe21840d092bf0fb6039c42282351ebe507441a48458b4e068423184c3212920fe0ae8481819e4fca0bec17d11621204439801b002a20fc78188891efd20fe43488450e5e20fc1bd88a0911307ac0714869a112211643985cd02d6216c24085711f8e48ea240c8ed10e621140be84811c5222c2240c17d116221940f4801b002a1204434884e910f3c9c19c852090f70ccc19a852690df0544293486b879a51a2434c37b115521961e683e490b705f44584857826e4052422c87302fa22c42e788450e62211e2de90ec908b173c39888c711b60fbc283920d0abe239c46c886124fa1f747268f95113a43441ba88aa90874224463482b8d9a1c5a413c30321d520860d081c4903f022472947ff80b22aba39ac26d04ce310237dc1a10ffd16a63f387590205160e096909a8b033c843ee44a782ba0684874448181c63dfa20ac5a71f110fde09686c7172d05f6a1788ed09020fdc46d8861094e1cb40be88470b4e068c2af83eb26a63f2c99b88450d8e1f747718581036e210c096918482fb3c043ee85a7082a05f42618582882b0fac1f784f32556126433b85bb1df63b8c0d181b7026e450c46f417d8b4e1f747718f7b1df61f6c2af83930b8a0fac2fa801b11a222543818fcb26a644647ea86c70e36233409685250cee15ac4648415071e21ec9548295110e0aac1528beb0df605f429a45838b4e1f7477181a303721f6c0d1858329764ed22c1c3eb181a304424186af1831160677d8ee30b4e068c3819119232e1c6c2418c0c894f20d44308481285e0fdc46d84a7109e169c2af84cb0ba21f7472683eb07de3c642c0872d11e23d8c9ed8889274623322c0c5a70abe17443ee8ee3034616042df88d911ce02d4a3345818b4e3c642af85d10fba39341c985f5003623c42e08f6311120a5c8ba44a78b4e157c26585d10fba3b8c1f5872d11e23f2c9ed8fd50d8e04b429385bb11b1120643084a70902236c2c08bd50346157c43988cb082a131c1e380cf1a2e07122c0c3f7090207bc1c985f50bf2006c2f885e9052e1a7c2c083cf1e161cb48ee86e51c4e36ba2c0c16b0b9a48ec2b688db09022f541fb84a7119607bc26388e70b0241f409689250e5a23c22c0c8ab06f2220a253d42f11d91206a1788ed09020fdc46d8835094e160c2c083c710a11606265855f0b4e17443ed80e708721cb42c045838996157c2c185a70ba21f6c7fe88728b0752f42af8d8510a11606433886f21064d4c43444a7906a129c1fb81e50726236c2fa801b0be200541e780cb048e0a5c071869f199a333c1698cd6894f52fc1fb4481a85e236c24081a5094e157c41e8834894f217499f882a890312042b984a7291e2082253c4810ae650bc253948f10d5129e46d855f24fa1f7477184a710c1120623c942f07ee236c00d801509fa16040f294bd01c21204428882110ca21ac05a84c50ac64f6c5c7886f222621a2240c46307d620d426280c90e6a31dc68287db0902) (ReplayFast.packedGroup 6 0x35f62d39325204251bc0cf8d7c9b431f7c3e887dd1c9a1574858842d0dfd35f60628ff48b5316a48704d599d4a0d8a617c29321b20a440d7859e984f16cc8044c25a3d23bbc7654c1f866a49d2603c60b0056084a5edc0a301c52f4e5e98c5d19aa03cc6a94bd397a603dc07f8c2e97a730d407a8cd0979b354c61c80f9191d20ee41d8e71131d20ee738883a975f181c1348214974f16fc24e4b91861a1b125c6c5bb1ee52b962dd8fe490d321a46474abd8b4e4fe40d947b98afa15fc3dc848695731b8c7954a5587860f1c52a49bd834616cc9898fec9363002482549a3a83e203a4cdc23906c9248e77a841491e704f409a89bc8ff3002c81947f780d63f8a1b3c63d06cd1dfe0658d288ebb388c57247519a1e4cda09cc13914411cfe30a86131e4d18962d391a08c1b0034049460183de05bc7ad45079b5a0b5e16b8dd4888f4c04745411f823e009c3ae86b4881315a44d143f98ada268a1a5c04f22ed0d0e6ce82dd1ba90a363d083e0841f0eec7c240bd89ae3f92032cc2515a10016002820f0c022fbc10585090a0e15042a180650cd202f414683431d7e18fca558344868714242828d7d06850a36604820f059a307a108c3450e462f320ffc0fd200102f63558065971a001405e828d041e0aec0ff8c1b0696084423f848300c90d2e54885050c2a084423c86590811084673d865d183d07fe60d8b8d017a001415d831d13620a34108877f0e7e083c3008bef11e60c743068505183e30545d5865d174e07fc73d8c0f084e11e420485e51d910c9e1c98e66851b00145e740bd854e00143008bef1ab20a641078bdb274e2e42002c0bd041e18045f785410a860014146829907f21ea2146c005171a18045f78a91055e306c5c680051522089405e828d0a0a1424193428d8b0a18045f78b8d000a2a441578713041e02f42c98505183e305431284271d16127c60784830e5a08d45564005851a1d443d48219171a083c2ca85430a8a16141a58ae30e520cd41b1827300090d2e11080bd0a12141438983278dca111a002c5930a0a16146d08004851b1d443d48219043e08842c280bd041e18045f7820b0b26142428385050a1615042a185450a6e0c9c0cc8077010e4bfc139801f1d1618fc5f0849f0bfa248c146834b06360b2460343278ea21ea410c8505064e44023d4c2ab18351d4611085090a0a1d4439186e48ea302f4223cc150dfa308a1fcc61d1aee08ac3d3863e864f0e341ba899a817b16141938593088e127c5c6820f0a0a02f413c83d50532306c5db8c1f181e182c5d3802709061fdc55e87a90a1e084c6118427189218cc1648be0817b0c9c2238b8d041e0012032c6b1184d001660d8b89176e307c60782ab01f200843058483174e1fdc3fc87a90e8e1d441fc80bd0186001409b8064864f2e343008bef0416164c28485070b0a19a46bb82af064e193c9bf86ad1cfa12645c48c0f182610ac23e8ab8971b094c5c68be0974f1974241867c97230b3c5d34b8d975e2e343198bcf04c630525c6cbaf0492083c3008bef174a2e445c68ebf06752e465c882cd17b52e4613082cd17212e365e9826117192ebe5d78de904d62e22223c5930a0a161483a8e8b088e12726bbc20b0a12141c334861d0bf92ebe3198baf04de30525d7cb890c022fbc01785070a16082c024801f01462eac10788f3859e307a1a0c6a30575083e3008bef0cde389c10788f305320aac8178baf23520a4c1cf801118362eac1a08e52975f18045f78e2711e60a642cb8595175e0cd41d791a8975f18045f788f3053240bc5d7833f17c246a418187e491e7389c3008bef0cde082c284850711e618e42fe8221044a18845a48f47235123ce713860117de19bc10585090a0e23cc2fe8221044a185c5f38a9091e72f8472c862d1c4e18045f788f3205e38ba479cbe70c022fbc10585070a160abc10c82230512007c71780450a6e15140cc85930a0a161460a8c1b171235dc5e280f91b5623cc607810f093a41d272cc6011cb22fba717c2c717552ebe16282c7175d2f9e129826d17cd389e3008bef041638bc1a282bb1c4e18e4735833b0c022fbc1cf8be1058a3022735c60117de082c1a28e2f0576389c31c8e59a3de39565d58e53858e2f82717c60117de19bc105833b068a46a418187e51c5e2ed41538bce9c5f142428390da8c0337043548600976b09f41268a90936300a40138bb48ea714142a085370ea518063008bb68ea726c4984803108b918066e0829d0136009c7178c13183603f432f847f017a1d4c353873f182a180433e4e3b86a63fda717c6a31b810b4e5f082d3183d389e2848507219d0d0633b8663068137a61398ba497b3177439843418a12141c1048639048617f411083410c322f626edc65f254937061618c1e9b5f062c5e24dab890632126d0d075272e3a2a6cfc4eb08b93666085928e9083141428588408c9700c44d842518c0e09443254d858c5a36121d2c5090a0a0e92325c6290c95361628485070c22433201dc03b01e601a26bec72324d935de5db8181171135ce29b92869adf16ec24e4d6b9ba6328c1528dac9ab30a9c1558bd89a9b3a349ec8f26849f093c62e4d45844a0cf269fc23516b134ce2678e009a2f005400d80de9a1f3c3c21c4d0583421dd2679c935264229824a7c42b129d33a605180de99b3376c68a832d1a65)) (q (ReplayFast.packedGroup 6 0x396677d92770e3537ce7148a8b1ea22cba6a6c0c727e52bc627592ea95cf4fdc7e88aa59d1613da26dca37167e136c2e7873109b627444d98aa521a22d8c1bf8b0e954b136c4e88f010fb6039c5b18ed31515136e26d8b3e91131f7495f44db8e5a27444d98b710796136c0bb8f031efe07a454a8303221643e47ec83ab06ba0a2c90e86f50146013c44480e30dca187c30c8e30952b0e1c58744db936627445b88f010fb6039c54a8a8b203e0f2c1818f79018a129c0638b7909b6257254ac9d10e5a3c043ee8ee30df72e0454586fb161d2a4e10c84f6936727444d4c37b165d263605981b2931726cc1c38af091e743e41e58303148e2f247828f17035605dc7bf83af0c7a3a8c72d8fa30c324aa2448d217067d22161dc811e9073022472c411f83460eb42d98fed1faa44647d3811e86d717dc1b546e7879e117a313c35906b63a922fbce8d110d0dce8c7906686e33c0c313436ba31e353493a8a0c86d315c40f3816b032904562db8f7280fb139c06c8dbf022a0dac1b48aa511e601f41b8916d0dcd0dc62f5820b0bee26a415886a30e4641b434b407d89ce03646df836911e60da41b580d91b7e01f40bb837104fa09ec350916d0ffa152c919437181b20da46df84e704120dc203ec36901b210d41b5807d1b7e0dcc104916d05061a843fe8421048d0dce13d916d11220dec41c436986d604540f4807d152a22141b486a1169220dc4c6436981b207a43fe8eb90d5620dc1b48a9306e6262a552ca49022d221603e811506d607a44424a9fa26e0ac454844358d3a10d2442c0d902ee139c27286ab0d4612e43fe85870a76152c210841f0486221441b917d153605543988cd90d1e467254ac07d022a0dac0f480d909ca1aac35187fd0842107c54f8f7f048620dc54a898f13e22acc3128aa4953f091441b8369152922167bf8e7f23e120de1268259005e4a721b5c11500fa0dac41b86e703d24fa464a82bb15223e74569483786d604540f4807d01b236fc373916d27d2325415d8885106e0dfc56949a1840e082c15182b3111922168b68c95057622121b5c4e706d603646df89a109ce03646df836b022e325415d888d22d926a610682070649268606c88f3840e0dc68b6811686d723cc8e1836b1c5a0ada1b5c07d022a07a406c8f7f06e22c041b5836886e30dc44c6c369153523ce27386e7147e1acc64a869d152221d65d2824c8dcf03641c1c4e7022d04e6479813912dd0df626691c4822b0364273811880fb03646df84e709ca078c0b592091cc607640ef859b1a7a14ec03e8f55041a17ac2fd81150412081c396907b0d4e1b9c12693cb10e90456273859b1a7a01f429d915b1c5a37cc913910d022a44b439841158d460a8c7c7407d80fa04521b6cdbf22da046a1b4c36d06fe0da44c6436d953e0db44c7437186e20df47af436b93420e0c1b589a893432b9c1bb89a09ecb1aac15a4f5f8712267a731c0d909ce12e43fe859b1cc53d5606c801f22e2482c8ad4d8f9b1e375c1538cbc9e8f1ae437c4f438bce514a79ac1ef20f93c860578dbf0b960364a3f4629807a18a48a74dbd8a7614f431f4ceb9b7a0b3c6754dbf87de36fa78cc3ed07de12d40574eaf86123aba77fc3ed07de02bc2738e9c9ddf19bc34f4ec58e164ee274ec4b51cf740bc86c84b69ce344741154dbf87da34f40574d6ba4e22a32037c5c500dd232626688c897f7375c65e829d1b7d2fc62cc91cf1f752e7e5fd8bf1053a2e7a14fcd6b053e39c414e8cb89ce336ec14fc2ab053e327a735c50528c9352e1e18b329a7b139c25b41bd827a3e5472481bc9a4b063c9f18f9a82af004c0048156980335d44534bb39cf2486414791a91766029c6004c918ada3492507cef91a950aa650782a91a7a0a9c6484a0f9a6e283c6454ded851e48646d8c0a703b134962de8fab291252ba68fc29d1a3e0c8c6924d1d82de066429e83609a33346468e83211b61346619783231a31361ea448f269587169c5614d5da256196a695c63d22560932561d11103712a9e005919e9493062c0168150852b3fac14a4a478a8a150c1b04a4384ea3cf251fc02f044d27be07f80f3271927662f1903093274cdc61387dc919704b4935487f8c7a2e92412c87f11962094a05800d062d232e43f942d066e179c9698f3490ff357418f8323064235a469c93d91a212096a059275104921f606d8e3e904b34e41958d108f6716fc8f5432d9b0e1ecc196832b1bfe3b3469547b39b0e0c7c6f6466183460e62313d15502ee077c41294851d4514d654d8387132d0bf60f7807d032507260b69228808301045248a4113b2068c2d28703147e1c4c1bd897f1cd64d4c99b8fcb148e1f6c3ee86c70ada05343ca8ee31df60cfc79691190e36290c05c8677242e2a42020caa300822a9c4f781a11ec901065518713037e39c44fb8e6b0b6621f443f83c500822b0c17e880d132605340e442fd878a04b40e4c8cb0d8e41bc3b88797013b49a41d640418de616cc1e281a50e0605942e384ff0ab21b34a198fed1f8a0e6409d8131101e205c17e80e70f2a42ec29a87cb03920e6c330809d0082189c28886050f6539c69ce8aa29cd72a6c7358aa915463bfc5254e6b86de2a8272cc5731fcd394e1e58e2f83de0f926b7c6911fa213cc27b82b71d163b046b74e278012087c8834dd587e242c26d5d1a70325) (ReplayFast.packedGroup 6 0x175287fc03708b143b625b80ae9c8f3eac72343f79db20fdc28f50e995ea3fb45894fe39fc6177a3d6c55709821eb2552cfd11fae2a922c1c58302013e9e2db8fa6a1cb03540f8816b1e12139405790e4a11f171484750e59eae007c0a48368a1b7500c03e4fa19f420cf2867c3031e2a0d7494c8a47051618f48eb4d4585160a242fe801f0dee481a36fc6df1a89433637b8ea29bab375424f50bb8ae64c32859d483260d427e0a4822306753ea62668fa8a12b021c9835089877a0ee458c507f8172254a83cd4a115e941ce2c28593093d41c6159839f2029419e17782e71255412e2678061142d410606c9208a06704b47745031a64229ca80cc49b093a0ff4820501584322b5c7d0cfa106751bbe26b86eea00f154431e941698334c84529480b8b5a202c8038c18a0130ef478e500587a6117a7fec1791c723adc8724fad847209f23cbcee30f2e3eb26a4cded1a913fee2f1865524991d0e0a4945e8bc317843a14ff78b6e02f2688cd111ac2143c6b44f2f99da3cbc6d64343868633b26d8ce2d23de36c27fac3b9126d3eb677d8fac9fd7372c1a78d9c9fcf18f47514fe38b1607627eec13d22a53f160738795263e20827dbc6d925f619fc7194fad875a506c7ea4fa789de4daa4e8c9d11f1d3e7602f84c9020d27461c689d09f1f085c5b14f898bba1aca7c2c1e3244e14ec83e808702de3c249a4814308be499400f835316d7035402b4a6f834606e24c5c1bf03ea1d9a37dc4710ce912962d1855f28ad085e51b86fb094a38a4545821716e21bec252898b16d625745378e291f0a4eda5b5c4a50df6085c5b8898b14de4fdc5b5855d099a1dbc5974a6f8342394c5374df387962fde181882716f31bd41b04a0f8ae6022498148f3811a441a46ac16d0335129659f872d131637cc37d88f3042e2dc47c4895d27ee3e3c0f28f8912ba283c1db88d5034616c45c088e711c62dac9ee855f099a46345bc87db232e12943ca934517ed283e0f28f9b02d63c248aa81df01aa283a7cdc14905f93e3e597836f161d3e2605a93b70fba3eb45c04df38df626a44794a6fa93625724d4c1e510a5262e3978b7e91e71cb459f872f11e6085c5b885b111aa2e045bf935d15be1fd47e587db0fba4b7c3ca8df28df71cbc37d48f38342068c53746fb946e1cb437d47fb816a1fea470c1f707c91bee4e889a913161bec47081771efe0f3487c8303243a4c3c7ec8ad70dea1b942f488f28df7274437d8b7f1e023e163ed80e715163f3459746fb96fe3c043ee8ee30df62a2c4c583cb06063dec7bc8b7f1e021f6c073856102ba405c06292dd094e2de27bdc5990b360eba7afcefb1dc64bf24c5c98b0e5a2e0277cc1e910a52a560d19340931728dc5bf8ef9152a262a77ccb3f16fe085c5b889d10e06068c2d78f0126ba1f6c3ee87951be62b7a573c0c518f5085e3978479042e2dfa429c3cf07c920a61f18dca856b0a1493b42878cee4aa210bca3703bb077415a8ae7042e2dc44298fc30d1a2d8c0b58393105225740f18ded050e2b7a429c2171df22dc41c981dd056a1f8c4294ef995ce2d8a562c0b305e63eba3f1c69102d613cc7e881e30fc50ad65b8821703ba2b9c15a481f8b12166424c47e39eb63dec7af42b5856a068c2d38b630fea0e2c5458adf0fb62b141dd87e301ce408440f4d139dc61df63d094a0856b173c68982b51df2257215ac73109e605bc34885bf174e166415a877d0e510ad62798691174e11b42c68593126205bc15a85731fd2111c34f8af0856b3f4434883931d163b0415a4f7b823a046422791ef0d652b9e10b8ae712ba169c3fa87db0fba1e547718ed315be1cb446a8b811dd637cc96f4ef99516343e68787f49a272a2c597916920dd2b9e5b8821703ba05ec2d381ef09e61cb446a8d13068e05bc5c093370fb61f7457387951dc63bec56f8fd5023e1c6c09683b71df23cd48468119171e0d92689c217165e1cb446a8b811dd64cdc1e186c725be1f6c3ee87951dc60eb47ea82f91a253d7e74582b4941f239c471801e850f0a1c5074f5580be2aba6f9cefb1dc61c0c7ea87191196068c6f9839c9da7068c9924eb98fea39661e389b38fb61f743ca8ee31df6047a46ac703170107764d9821716e207744e8838d16c507764e88f010fba3bec77187db0f2a039c54a81a30b4e0e4c8638a8b079e1cb45c087031f963f5488c871b0d8e04b472c8adf0cee02cc4ae81e903ba235272cc6911121393e1dc8b629be70a1472c4d13825a0cfa66ec3c324892a56587862513a1238654a89d0842f085c51b44db83c63c0a10bcb3f042e136c47048e58d02504a470c8e10b9e1cc45b18d1321a22a2a470d33b16c5136e10b84db16e206845b183c10fea0e2c3ed8ac501ce507440fc82112ba031404391028efb48ac27b8fd127b2207c74545ff8cde18dc34f44479fa23a8427b42ff897a02ba10bcb7109b6085c7148a8a842f37cc1e58d7502de0d1c223831d06063c1491c8f17148e0eac1b083e5179218f437a81ef12ba1cb44138895025a052447288e10abe031c72793f3016202cc056816102c62b7c39c828905161df43c7801f0bfa0bfc02785ff044a085c66e44479be61cb4729844712b9398e0598140888f169c5878b810fea4b7c7be87db0fba309c8128ee31df604b45bc88bb0e2e13641c28adf0cee2b1424d84470575))) (q (q (ReplayFast.packedGroup 6 0x3bec33b882a886316b42ac8b5b0b6e06843e180e701c202f44e642b3820a238c15984310b8a15c440881f1114e1d5c53948a783e215c4471838109ca02bc45388170f9640cc99948a78d9a4cb487488af1f2120462b889171286079c3abd0332865171615988e3071a1b3408285ad0ab213fc47b8a8b136e13940d18703267a273440788170b8a423c39e87cb046a118428885b709e2438a218c38107ba1d6c1e98375127e299c57688a703e24ec48aa90e4856704142188381071a0aca218c38d020a0d1c21885711f8e245c0f8838b18ed10c608288f728ee2a2a159c8e706ea24fc5338aed114e482491c90e4820b4c84082857105662a3c0f38431016a42e411a443191c616b42188b431a2629ba218cfc706ea2cd2159c10511c61b342d6855908620acc5399199137a205c05980b50f961d5c52942b3870216b4366843114c20dd4533830302de48e443988710ae217241778ad7046a02d440883b71e2e0d84523838b0c7a1bd48118743046e007c1598c19249e205c3b587cb036619ec09692ff15050ace75d821905120aca56bc5590b5a1b3421882ef070229841ba8a67060605bc91c887310e215c42e485b709de2b5c1db8f1706c2291c31e86f511ca0e2c8118743046e3adc00f846f092e167c1f887011de6144256bc6cd0b5a156440883e101661e845298e4d0d222d6a218c57101d6079c85c8235016a26f477387a115ae22bc45893ad0862516a56bcedd076e0bbc408cfaf10220f82082ca8b11c604148a785ad0ab21b341c689b7267a26f440b80b3016a1f2c4ce8757846a14442778691205904163ad817711c60f440d58f7f018a453c2d6855907021b341c689a706062b5c4028757161e0bbc1c58f7906c2265c37881050dfd2c3e05980b5133a08d47bd8fa6820b0414080842f00b21e6c4e34ad79df61c6438083ae95170e344c448e786ea26ba471c381051a0f744e8857115ae257494688e311ce2a2c7c88b0e95af4c8414689d115ae2dc405a85b107ba2a2c1ba8b2f1f8e2cfc0d18e4f05de3eba63bca4b244e299a56bc5712172079c545492fa2360ec2496c2f91ef50a36395828c8efb413463b428d851a33cc3be838115ae3f0473a84fb126915d626985748bf324b449744e18bf213825d7cf1922dd008e0118bae980f120c6035117866a4a1263fc10b18fd156e2d6855a9443085c51042678ada099a608c4df18212f562c68bd482ff158c0bf5031803a4f82809d30f285525ae1e5921c89c313844b54fc58982404a45dc5b3117533ce1468e750efa13ec8cf4ad78efa0a3473a84fb234d1eae88b87ab01e64dba3bec28d26510eee37b903a86cf3b0c22e428d851a0eec0f38a8f1e964c844b1428d8776079c7a58367051a250c8c28916851b0eec0f3836719e616d47c386c70efa0a34818477d8efa29ca1b3c3bb03ce3d2ca5a85b50ad23f140b78cf31f0e053437186db260e3a241c58ad71062248490892f706ce4b0256bc16f0b6a3e1c37186db0ad205349838e892046484497b92c106ce4c844384367860616d42b485c90a0a3adc56b8b5306cd408e9908a4a99e70eec0f38f4b070233ca7e2c3bb03ce3d2c8cf83752642299a768c37507022bb21ddc38d13ae0e341dd443185de250a1ddc4311da226dc4c483bb03461c0c7e293c49da310c40f589b70efa23da682c23906b92b5e181835d047208dc75b9022833b06ac2da85690b921414181817707a24c3c0ce86278e1a4d42218d331071a0f7421881f50c4e0f7469f8989109e212c0d08375135e0c0c1c589970782450c4ce92e904320cec9a78f808c4f0f7421885b31312213c42581a106ea189c4d789cd06060e2c4cb83c101c2033c3b88d051dc60b9c0db899d025a4e12218c1eb086216cc2da85690b9214141ee8d3f11ee213c05a8375071646ac4d789970dc62ae41818ad7025a26740d9867925d910c62188ed10ad216d42e485052357212c0d58375135e0c0c0bb83d11fb21bd40ce43bb936e0eec4c451a7871a23da8a7c38d13ad40ee2a586f52075189e5a9859d0356453c0fa43678c4e4b1c811419d833a1bdc1b351a1835e11bc57e428da78a0eec14689bd01ce03bc410518583461c0c8c293c49f8b3f14146519f86ea24fa8cccfed14e5465e1c08934925b0dd41c0892ca30b039c3ca828d077650528bac12d0d8e309a8b8c6e3080247a2768c6e31da1456e1848ff89e9707c47a547558eaa51ca8a9c14524dd42f67718efb036e42f438b428d87764f1c1464115822a108475b514f89e216d4282846b022a4bbc9aa8eb6a2970c0c7ec514989d63a1e7db94468df713cc74345cb8d360a2c37d452f8b961bdc29751438b6202e41738fae9f6f11bc76c83fb09d60514a02457d88c615f25f4c3030dbe139c36c8d45210e2fa48b784350b161a6c7db513f804e48fa17fc3ed07de0bfa330c5b30cc1067672d819d0bf9444e889895c9d1f1b1c7475113a9360772888c2eb1535443605784e71e3140a6279936a8afb130481444898cf202e49ae913f0afa1222133c14b04cd3b7e1d591490761222635b8edf1dc614ac444477da78e1df2773cee31df63b9c7ae4e45a76e3914a4d910d0fba04b42bf83f11df64d6438c510d816a4edca4d87dd0afa1ed471051018c4a2c4a811ce5b2045175626185d522952b5617787fa80fb2b5403e45d58fc2) (ReplayFast.packedGroup 6 0x1c2c560888311022fa4490411f8b061fd4082838b0fb6039c1df8aa2820b04141dc85830fea1f9c3d2810507160dd43ee8ee31df61f6c3ca811f10560ef4a218a4b151e4b9c5294105911a0ef4539882b09e2160c3fa87e70f4a0ef408283dd111e05bc181887310e2229c5299377076e3c5c94c82370e863adc5fa48a789e220ac2c187f50fba169c2af92e711dd223e1ba83bd14cd22361de838b149520d610e82ba9057160c278882b070220d43fa87db01ce0f0441080c503420384a0e8b0d126a139c0438116906b0e2c54d48318ada42cc7b5482b877a0e04530477584ea1aca2c1c105086220ac418883516fe204c588858305ce4b9c5704583820a20ac2c1896109e220c40438105078206843ba80c5019e045c2738b7a906b041427884310a1a0e04985411fa67a047a415c105077a2a322c1c3bd020a4c8454644db8d1e38ca26bc0af01b236fa202c143060a3fe21dec4f109b6135c1de81e3080a05ac14c8d491056353a1dec3bd080a1fd43f387a50b06510c4a147a3835207822c1c7f50fce1e943ee8ee30716169c0b580b31afa3b4c0d984d3025a4d7a1dec4050fea1f9c3d28583077a4dda2c1c7f50fce1e943ee8ee30716169c0b580b31afa3b4c0d984d3025a0dd454e92ff16290ef61de8ff4880b1fd43f387a5080a518c1db9376880b2234447923903561fd43f387590fba3bec77185a70abe0a640b590670f460edc1ba90351802031445390d106063c5c7ec9299047208dc37a87430b06258c41a8f5f003e08d405280a311ca0ed42c487011cb6127c882840512b9160e05985830365229e3fa87e70f4a0dd444687dd1dc605ac8cf80b31afa06cc269812d25fe2c92447c88d0fea1f9c3d287dd1dc605ac1c08ed1126a02cc6be81b309a604b49808b04911b0e2c0b5888d0fea1f9c3d287dd1dc60e2c4908d7d1e3a0dd426884cb09a60edc551823515822aec81a8f1708d6477ca3d488d87022a6a415c29d19191d5e059907e89af136c08288ed11d613c43ab8b412962068c1c0838b06ea2c445638b3309ae3e1498589610b5a2b123abc82b020a0f74a3c8756906304149414575a18a0aea26dc4db10621fd43f387a509e215d447188a7115e24ac568888d111e3ef47c28fb0915f13c445387f50fba3b8c2d384310d1e39dc4578a6f12ae078c7a687e31ace08d4a4684831ac1255e1c592e7124122be1c588ae914f1fd43ee8ee30b4e255c791812d232e078c83e83b9114d255e1c08af4915f22bc45889431f0a2aa2471c7f50fce1e9407588e320ce3ef456848e385de238c21889570fea1f9c3d294a10b4e157c3d1838b018a1a3c2e68aa915aa086411a897717f23a4c89685bf08da0734756495791c610c43478e7702d603ac3fa87dd1c9a169c2af87a3076e07842c5819f0b361674394949b22261b1c6ea823491c71fd43f387a5070241e22bac3dd07a642242ba919f03c6357a2bad0890fea1f9c3d28f1c89b720c427888e30aea0f4426d8f7f0fea1f742d3855f02d624ac1c0893521a20c0c4778361219a0d722bacf7f018a0f4426d834703561fd43f387590fba3bec2d3855f02d617342ba90d1060648e494c8a471e2e300431e804f1d461d0c4779067111e2b8c00f80db01462b741da84cb0e025174882814d15bd23be1818e4d25ea4e1480a86c7025a05346138b808aeb15d41c08aca8aeb3dfc06283d109b606ac218870b076215d40278bdb11ba2b5411a457588620f440d584db1efe1c2c1d8828b075e0c443eb830f287a1a3c06287f50fb61eec2d38ad5070208d444e88dd11de2c345ed8b05008a15d46948a9b08c22e9c4a8c6b1050123be2b984eb20264dfc81e48e78b763e1a471c4311da20e2c1ba8acf25ce2a8a453c5a70abe0e0488887a2906320c40828ae110561a3c082838b25522b1a418c4f10eae20c426b882a910b002c57b44d7868e13c408288eb11da2d045c184d7071652845638f8512c120c6082882b07a23dfc0b5830324722b8447588ed25320d8478b86f71d46013c78a8743284520ae0828381162120462d98f6c8f433cb47464757820a4db23a0cced18a203b465145c789e61a3435944f18b8e13c41ee810503f205644c445c7820a171c4ea87410fea1f9c3d29443136d1d0608288e7263243441c089a68b8f171c4ce44f191ee13c43fa87e70f4a1d042e3899d13120f0481047418e8204144ea85a70fea1f7477188f7020a0f740fe8f030b8e267476989b68e8313c43fa87e70f4a23dc80489ae8b8f10c4347933107164aa44cb45c58d52045a278c10513a9135e3cf87a10f2a3b8c77d933d110910c608293188567023471e420fa04e52041b441058e56041410784d708620aca26bc2b3041e04141c0857112c62a3c47788f11f222c4a218d3af12c50ace107914e851b41dc22b420f8566238c082855903421b34776812d06ea171c2d683dd08624a3449f838b12424c044a8828d12864cf41078741102e419c23087cb1f4e19ec11a428d86ea0f74946893f0ae206841e0838b12424bdc1c0893502de1d0c9808831106a0a34181926f270a007c495906722861dd44ab80cf0b6e256c26b8af6886306841c686cd0b5a0f0421889b70e064cf41079419101d10c61c681a10d9a0e2c4cb8375135e0e044d383dd13161564776812d06064e144ce914326ee08d43d084f10862)) (q (ReplayFast.packedGroup 6 0x18b430b865a88f747bc3378ec108f525564f78c5d01ee30c24a4c02f17d9030e71c8362817f00dc24f4003817e000c061492f8d9a085a002c005173923d665a8e0b09063802477cc2b01fa3172475c8eb185603bc61848eb81e603e463a48e39846303c2878bb6915f09b41358c5e858333ac16182c119fd229e4538c4304de3622453c26304c2317a447cc7f1acd1fbe213840c807710b401d4213809e2f6a01dc0250c0a00ec3f791f2805700ac07e847d2196030a060c02b0182084a446c02b0556120c6038e810185220e124940c910323ec4b3805f13e521ce51283b9143521c66a58b40905723d44dc8061131d206640c80c7019e252240cc913019629e240bca3307e628b2409c6691d823b5414b48118d9a2882405cec11d59201605980b912a91f3633887108b6303342d885b316ad1f2e0ac8a7c8edb305c53b41bb8b5a4ccc3e687c70eda20540dd857f22091ede0668913016a29da3c7c15127664a9a3b4c2a71a711ce61558c808193032439c8b11070e03223b1c0b919711ce639783bc8ca7085c553828f226e44cc96786528e3328fc11380330325194e36993048b07250472382268a572ea480343f983d23c0a1c1c5e71aad0d7e0b4881a855b15b410b41df8ada3eaca4490e6837b033405980b9128d032606481df070627540668b650e5a2c440668b650342032414c8b830b661b3c1af83f912c214ac10b86e9027a06f47ca8b730f9a1f1c3b6881503761c5c33b82ad25563eac64c452b819a2d942b68b11070a0dbc56393a516650fe636780cd16ca02cc4de8b4106de5104599435f96222e0c36785b311da23ac0668b650342032414c81ef06be258410b80b3264a26f43b1876d16821eec40c924f0e2e1c645b986770af61c042dd84f116da0dbc59983cb05f6062c1fc44f184ce45221fcc2670b76141458888ed11d60e141b78ac716664dec11b8eb7018e3dcc82d8b7a87071cbc06689c10e5603340d08b01251a25341af8b630b6a02cc46388c316ce1b3c45d876d10321c5c927867716b2099c27790a5196a3a1c5af84c9169d077e0ef87391621077e0ef80cd16ca2a344ea8e2916820e0c10b813d28660f9e3968b828707077c4ea80cd16ca2a3447588ed0ada4acc0f2816b1e75077e39780cd1382033453f872b019a160c7e38382822b3b8480f40c9822a03243978b1081930e1c0644115877a0326064811515c107063968ae2822b04540ef80c90382085c4098b108383045406481df03822754588937516821cb45c186cf1022203c0738b83172e04b47b581ef087225820e0c11503be03241f3872d26ea0f2c7179375079605bc5888b830d9e23b447581a112c2031c1c28ac7020a51041fc8771100a070429585330dfe1904278858b1ece0c442b1c73b1d7620d2278c16f020a454c2b682fb06e6062c9b48283046e0874242ceb7003e396c93c43f996222e0c36785b3184e3b9c0968b730b760bea1f3c0c913a904561f380c98e56077c3978705019a2b4c27880cd138203345b3928d129a48545b185b50a0a1b3c0b785710b92032459b8b97137a04b405a83f91d96249c5ac86b90d7a0fec34880bd1ab103260668b67251a253490a8b630d9e05bc2b885b3118e230c0d080c91a7e4cfc05a8ee71eba2d7c3b888050ed21db491e84e30f6e206438c857b090a2d3c1b88653080224a2064c50502de15c446388c30b9213bc13380c9247a473481d8e5b022a1542242ce75251a25345b386cf0ac6133c24283f1124e062c0639081216e0702064c8c70d22230c27782671d0e2d3c2b890b90a0a4a344a68b670d9e05bc2e481bf16be032426480e519de342c85592930d3e34247c482c917d63a9467344f1819a4c42031c4f11232018c4a244f180be017455541df89e21cbc0ef8b108e77396c49741df870e077a330c6cd101513c61de81de88631bd41888fd8877b03341c38b0083bf077c39681df0e560f9a1b8c4df2076499a0efc1df15c2077c066949085f715b40b783f91e561bd435e836083bf0bec1de843113aa0f9c546816f03ca0f3c7868d751e16455476d837103be4b5c11b84f1206236ac9f591c7031e4a640198ed705060a5c7b244f18ada47749f5443193aa13c41f343bd88620ef433087398e5e1c160668b008cc31cbc0668a7f019a160e59b80cd16ce079c4089497101e205c5ac87bb0f963e545b18e7509ea3d2c2718b4f129a366c5af4431877a1cbc7e38394877b1cbc08f42fb877a10c45c18b4116222ccc17d83c30d9e1982218c431077a2754278ce29151910c61de83e7819a2d921dfcaff0dd235a21dec72f07050e560668a7e8707033459080cd06de2c02180c0cd129908160668b62823f03344e041058dee266a066c38d0199038610e8ffa819b160c3fa87db01ce04141e08821018a06843f387a526ee038427880cd0862047c102808707062b72102c58303421fd43ed80e70782047c3f387a526ee5074495413f8606405208fd2e71055033608285830fea1f6c07383c1104203340d081c302c605843f387a507160efc415831d0fba393477187950b4e157c08f8aa914de3c8c7de8027025a0b041cd83950e0a0be41028301067e1e3c363873b0e720f9c09f411f8b061fd43f387a5020a0f049bb838b1522047c218882b09e21f6c07381a10386056ca0e80e1077a0f7491c8303213e) (q (ReplayFast.packedGroup 6 0x268a1bbc7dd266d0b463b5899c840717bc2f9924d0d563a4a0afd46911ed04ce76e839a80b7016c770813300862aa41bb8b1882673b8402d809d025f0dec58c409d9e021f7477d87db0f2a15847738d7d1fda51a409686c7076e027202dcee1079e51a47758043071e2aa2021c5610b4e170c0d18703190649847808d7d26ae1b1c3ed87dd025a04cc09780b3015a0cfc3ca83e91df60be438d83ad073a1824101865f0cfa1fcc39982d502be016c16880430a5a105c234873c9dd7250c773cf010fba3bec3ed87950ac2169c0d187031afa4d5c7f6871b025a1b1c19f82f9073a0a9415a892a9dc3232c572c9af06f2265a3f8c7f115c9232e1e7946911ee4cdc3ed87dd0f2a3bec77089b7056b157c2d38fcb1afa232c15a4ee1936e0e6e99b87dd1dc6157c2d3870319063b4c1cd4edd84323b72403c55f0432040c4038059025a2e8497c8344850f1c0c143871a856b068c381871b056a0e7276ec55f1f9635f476dc6c7025a0d124d1c9a30fe91cf62d9873c9aab16946aa4d0b8ada342a05ec5b701793b5e2378f449a4b0fbc6924ed1970245ca767d31525e10dae2da836a9d5b0a645ca403b84de00ea0ebc04d03ad172e38785ca9d4f1cbc9464913842e244a4a4c2731291324673b8c9084cb486c1324d45841635120dac1b502a12ece9dc8bb2803300648d04e87a71e4062740c0731fb5209618e88249a4b099c7db462984ba18a23dcc02d1a4915e62bc87b88bab168c2ea4aa5a6862a9241bc249106d10262da840893db16cc9924101819a27b2003c007020125ae0bb896b1efd39be1e68219220e3ad40ba903492e315cc4b84e59929a13445ac4415952a1052727c9e9026e261a536c69109e629e245ec85d019a22f21cac39513d5239e2d28d551dd619e44738a6c9c7b033450d4e27878e027a704c07f1c4d2d462658b509c0724843b289fa99bb1d9449f480f86f2299a3d1c69f0d651e6690c87a3051d1dae38189af12fa068c9ae8cdd13961e643ca8f250ed6203c5be8e251faa3fb42a98e8f042d13b693e91c9139613b44e3408189f202026eac5551ba938062c58f709bb3339c5b346e783d21b9a6eac1371af936ae78484d71ead36260f78fc09afb4fb45be47379e6a2aa235ac16b1ed10e6e4ce8d7d15b1027e0d187030b86222495f92610fb61f744d980e70f2a1cdc09d813121860e6c1d6809f0d6a058c7d2474f8aaa1d3a6c1c20b21f6202220ac1dd034610524d1c7970fb9140648886b282ff017c0bf43e987d2140439e473789fe16ac39b41a5878e3c4c0d289a295d306fc5744d7d9dd6239e36386cd11cd3586096814d2866085a6afc12d029a1adc77a82168ef704b40a6877b042d239e47382168ecb16cc3b293369ab3017c269817e917f069445f90c69aaf4e7472c4d55a1a64cda6a8d2991e4d352e99b8f5f0fb9352699b8fcb09a6017c3ef86870ec205fa69cc5e3226925c60b78149010a066208ac1a102291cf638181a30e79220669c888100c225c20dec1bd15a534e60bd805d110134de7898fd31271349e5848387139534561768ab69a17062ca084a7b825a4602377d0530931012e0258e348b5f16ac2d740bd817a1a8c3774a758d9a342a4f2c5b3217922de9078a2290b3216445b491394f603344f248f99226033447c49e194ea03344f04d13928a033448249ada5aa26941b789ac84d330d46aa82691a6d342e8938f629a130e0447e498b87ba262a1b8c40106e133fe2378fa699e71a8c78c4ceb986a35442168d54994b133c79f4c539bb2329407d8c52987b35c46ad80ff187916be2d78b7099cf033451e4c7381f631ca3ecc7d9107512262d98488931703344bd898b12c932662d5910498bf0e3462d4c5d819a285262dc0cd12f930c62678a2c980f301c25d4c19819a243a60bcbed0c923002603c4b90a76161c2ef4c01819a28b25fac0cd14052fb606689fa97d319245a74bdb884e196a5adc15d0ac2405a18fc31f16b52f3e2f185ed0d2d2dfe33482af0c3a39c25a3c1471d550a861508c2a8983130426684c3168d2d7626284d116b92d6e7048c5d085a3802150cc4f0542310a078cb7f16b603c25d4c29d19692e061f683ef21d92dfe5bf8c7481e333b40788dce965f19a459787e896ff328c07b8cb496f7004487e4b5b81fa03bc67d4b4b87960a4259fcbcf17f20a9c5ce4b2f8e1630ba002c00517f12c566408cb30a1e32f2477c8ef18a2328c07d8dce89832d2c2608b5c961f0e4c18c4af78d724942572cbe516920b061608f2e915f22bc6e8827118a1229e4538d7b18a209a46e84a7783a64ce24aac95514ee314256fc63927792b762f185e51f7e090a56bc1f91acd23ae14c82928e8323ac3a048c98aba232256ac59f0746029c7164ac580be30da53bca771b9d2b0604a8abb808e39ba54ecea10dc241d2545c229044e179488e4a7d8b123a9a53cc58b21151d8e33c87628657263c767431f863e380c2178c5a863f10a42158c5e848309046c183211a29090618f832b1a4d08fe120823f0bc60024115436b8ad20daa53bc0f519d929be04681f6944706440c4855094430044005809493733a345728e8a92b726e417782eb11f523be4ad88ee937327c4176890290232044511499b85320a424c7c5cd28e125de80681e092cf27041bd8b2083af028c0eb80e892b703fc07c8cb492af) (ReplayFast.packedGroup 6 0x1f745ac84c121c1076e5ab9011169906de02d84d7080a063c0a4816b03c63c2400f806b0b36162c2799084831f05ac0f18f09080a135c0c992471ead042604080cd031e068c0668108831f3b8c3ee894d276e2d6209ec1e303b50206396813d031e020402d8e290bf504f60d1805b031e07940b585a70fea1f7477181b7025a065c2b68217027a066e9a98b12831f1cb402d8081031e07940b58f69042e38940cd87e70eb238a44a18b19168652dc1bc812d1552064ca2280591672134ca288ad102be086410186e52599066e396805b03ca05ac7b482171c4a1f747718e4d0aaa063c0408e290b4e4d4c4b18ed315c6057c32f821904062efc6bc8fa0831f016c0408e29031e066c27685fb95ea17ae1b78b188337063c02d80eb010e066a276c05b01021cb40c781e509ae05ac78484ed0bd645049a988991036085a276caed22822cd20c7c05b010238a4276818f16320de455444ed83ca021c83e81430ed5063e02d81e502d63da410b8e250fb61e54396808107ca0edc26b84ed1f2203ac2fd8dab031e3fe417c83ad0cbf17ac59a419b8e5a016c0f2819302d6066c2b68217025a38a432f9123128644a43e388151fda258a32fc05b03ca05ac0c9819b0ada020410b812d1ca238a439e865f28661bc239ed34d0e791e4610186e523651dae0f2934927f605ac78484d7003e035463d473d963250cc5758b2324c62ca2378c36f15e9197e1b78b128bf7016c0f2816b033615b40c98e290e5a13b42fd8563128635844b145638326052426b85628bf7016c0408e290fe117ae1bc8ac8857b0af479441b58012004c0da45639f2214ec0b58f0903262dac79c44ed841a17ac10385fb0dca0cf20a0c5ef13b246ca040c9a900b7016c0a08ecf00b605042e7808103fa13b4781865e89db03344e081418e5a05021dec21d0bf905061de805b028212ae1c38b1282ff4c3c2b14141877a0e1c39e86f1077a016c0a08b091a962b2c95184d1016a226444e83cd03563c043f3875902ee3dfc06287fb02060bb402c805f15362c1432c8105050610c42764141877a3c043ee8e4d00b61bc439e8f63042e226444e83cd035602045a98b0d02822b2c95187df113a22640d58b53161a132c0bf86911efe12ac9258621057512ae58680cb0fce1d643ed87bb0a3e2c149e9805f1b5212ac1668c6482ff16ec3b086870d8e147c0bf8b048e7b0ef4040805b070e24d2378c3bd00b61bc48808b428de30ef4040805b0de20e1c78087dd1df63b8c2b085a715ea43dc6418d7d1da63fb410b8b09025a2b2c36385bb07ee149c34890a5160a0fc47aa8b0c8de3250c31289348dcf14145c643bd8e5a1bc494f86f1077a06ac0408f7f018a23dc4eb8fdd0fea3df436782170fb61f742bf857b0e02309c28287bb293604b44e585bb1db23dcc4e3905b139913b610e873a877b26dc39686f12282275a0b8cafb042d047e09e85a71dea3c8a040c08100b60ef408f808182e20e1c02d817125463c043ee8ee303d2169c786819f1e8207a48df80c5079e3c2c1fc8f010fba3bec3ed87bb0ac201f4057872d16262bd458688991baa35f47f686e7042e04b436380810a4e2c14203857d161105c637884ed253d01f6273873d0a9a05c403e473d81b23c2486d44ed89ae1bc40f4872d0b4e0fe4a1a89d7136e212c4e686e70abe3db472184ec8de3016c4d3465f819a2c043128b36882f033459b4415a5522ada084c65f1a7d016e20b8109082a016c34780cd057608641f4465f9eea2532304cfd107f635ba2e1c0cd16cd15d67468574882b1054066805b12ce14b61e887ec882b105c084805b019a3c0459b87dd1dc603345698a95082a1b842de8d3f08d31a3439493b9053d105e02d8fc287d30e3c55b4109819a270402dc72d00b60424168c35113ad04261f4810900b60f3c0bb8d75020a0e6c47882d087d31cb402d83e906a22b8c2d390f91df22d0c4b190f51da50fa602d89d687370c1c5bc435186f62cd20afc5e5044a04be3458e928213016c084872d071e2b22084c72d13ad027673e887a80b7016c1e6930f0356042409794691e021f743f38e4d0eb2057c7b1837b042e027473788ab127e01645498b2b09a202d408180c5019640d4596853f0a9a4b742c384731d1225da04ec10900b60f340978f010fba39347b1821702be08643ef87d128d215848a58f1525ea3c147bf8f170606027437886c70426476c00786ff0c8224a4835415f879a3c043ee8e4d28d24c3c0d590f91ec60dec10b8acf115624fc7af814116562d4c596412f80b604244b5837b071e2a8a084c05b079a04bca3493370fb61f743f387910eb2213c47b809d224226bc0af839b139613447af80b5133a39bc02c81030212031406582c7059640d44e6815b0a9a4b74496835087370f34a3488f7109e4c3c0d58b53139a0504549899c8283032c26585a701660ba40a0415f8e2627440af94b70afe04b43b281331339057e99b87dd1df632644e8413384323fec5df412f80b625ac572409d80b60f34987871321f24bd49e884310d8e27449d0882680b704cc04e812f00b604cc04e8f010fba39341e781771aea04140af8f63042e22c41cd86db05a10e6e10c833d060e0b4675d92a882bf057c099809d15a202cc1748ca282bf3be40998943013b010c04e4133936e016c09988cb00b6057c1db82d10432)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c1a104c1ef034208221a6c3031f420f2c78a813f279e006c5d6420987ca0edc57381c483bb38dc507413b807e04ea0dece23127d06de073875c823f047c10b816712861cb45a18e250fbe1f443ed80e7034215540db81ef07ca0edc86f81c3163214cc30086cd296e2ce437f812d0c921cda0dbce250fba39347b189b683370edc7a489b682cf00fc539411f8e5a059c10b811f0335059e39681b702ce085c0ee81bd0d9a258a0eec1a3042e07bc1f283b71c4a1f6c3ee87df01ce393434381c3038a056c29880c51eb64d4c5b7811909e6428c5ba41b78e5a059c10b831d078e06da0b3c72d042e00fc0ee8167007e07bc1f283db007e2a3c0f7816f07ca0edc0d182170b4e1c0c3bd86cd1e6a064c846839900e20be41b1833f13b2090a0eec03f1c4a1f7477d933d0207040c4c341db9e92267a0ded3c312c506de0d1855521be027e7a489d71092213404f418f807e295c7ee8a708307388c49b4167a6a6245209dc98706f62992081c1a31245016e75d85cb077900fe066805b010200fc0818417027641040d5856d0a0a05ac2e688c7118606dc5808b530fea1c2c7358b591cb21f7423881bd0dba1b5c1b785fd0a5e2c8209dc13b082e06ac02d803f0ada02042e680cd118606dc5af87f50b7a1c2c73584cb0fb61f7423087bb0f6a1dfc5a7820516b202d40c183f10a4204b455e413b815e016c01f8081019a230c0ed410380b6077401f407d8ada175c3a191a4807f00fc04080cd16c62bec580403f819a020403e81b708ce1fd43f387590fba39343da80eb0abe016c0b585a7166e2d8c0d5803f16be23745ac8e59016a040c0629035027642ec0c78b4f15a60fcc80894511c4204b402c846120ee4b7209dc07d0102033459b805b007e2d7c0d588dd020603145ac90d10fea1f9c3ac8ab704120bb45a785730981040e04080cd01d63964276846925ce2ada01fc0cb09960334040807d166e43445b08b21118a23043fa87e70eb21f743da87db0f76016c0bd84ed156e04ec36386c90da24dc45ac80b5030617547ff857d02062ff41fa865d0c56178401f413b89fe033404088c511821fd43ef87d10fba39343ed87bb0abe016c0b588010dfe42c4096813b0262181497f8b4f0f9e190c0b3834d08c913b604080cd00fa2cdc86887b088cf033402d808100fa05ac46388c3166e25340d5923903c63c2420a8f57268d1196694857b08ca119c281441780fa020420b44db8dce10847da418f8d1e063a234c5a7019a2b4c5ca8e62837b16f4066846909b606f2260c4d109be1fec50b80c500b23e343538efc88d315b429194af025a0fc4821441582d6078c3fb440582d60f445fb41db83b6253216cc5a71c8908f6266918c8413134c0668b21156e08241198b5920da13645a48da2831f08648384109a90e492203ec1a30102169c066807d031e042411e88230fea526c3ee88b51dc64dcc76c423d8212063c040805b040a08f40d1949b1a7d081627585bb07f6349424c41dd9cee06de0408fc28213020406688c3021201f404080cd05b22c02084c205036e016c0c7807d010205ac084812d25fe03343e441b7819a020411e85a70fea1f747718ed315a639340db855f031e11e40ee84eb0d1e3e5c53e83f120be1eca102c1b70abe016c0c7857300fa068c040816b0b4e03342028971129a1fd43ee87e71dc639343ac8ed315a6081469f84d11eea04b497f930700b2345450b42058b4e11e42758bc303ba081400881c926565012102c68f09d62f0c74c8ba6836f01f40d1808122264d4c2e1418f80b610542b680cd010208f42d387f50fba3b8c7698ad3040a06dc0d1816b031e2c048a08f232936170c0968b590b7a1a3c29090a507e20dbc58e909b155d08160668081047a169c3fa87dd1dc63b4c569805b082a15b4234820522823c8c09685c30b7a1a3c29083f109824294a089306898304b45af87ff260d11a60668081169d105603e820505b31fd43ee8e4d03463e54889420581021c140dbc1b700b605342b682050d8e52647968ff0840b020402d8e771f96170a0dbc081040a08f406680810b4e1d3c2e987dd1dc63b4c56987df0d0e068c0db9109025a2d3c62688030d8e4b3455b41b7819a02040db8b58847b0334040807d12990826176904a836f0204066874f08f207749a981b708d613642e182038d1a2e9a0dbc08100fa03342d393530ba61f7c34387dd1dc625342e18ed30d1a2b4c5a78b5f1f2610520c7c0cd169d01f602d81e322a2016c2af81e3010203340db807d031e080c104820b116622d445c927d0fb61eec16c41db83c6076a0c7c05b03c606dc03e818f0ada020406684f30406083444988b31172131c1c28877244e37bc44f420380b6063c0f181b700fa02bc0edc16b1e12206a0dbc05b031e078c35a418f80b63d340db818f0102081402d81e300fa02040668b590abe169c2e780cd098217443ee8e4d10f106de1c9805b03c605ac3f18ded0102033456984f3031e173c39891f90b7e1a3423489410545063e040818f019a230a0c7c18f00b605ac0f18f090726020409e858b0b3a069c7908f57036e052480241b780b6078c0c9418f81020334461805b031e04b404082052866052426b840502d6078c78485cf019a47f400f8f570a76035403585630b16166c2ce823d1a7a06dc0ed86d90cfe1ca436391291c9a) (ReplayFast.packedGroup 6 0x4c67a989ca813700fc04d89b702623d2204dc2090fea1f747af87db01ce00fc2e7819b1aea0b2c4db8f49203e0fdc03280c505fe0f940af81f709ce1ff421a84b90a9a11c404d43f7907e2cf2165cd75136e22c456884a7167a1a8c0af869b0d3a17f4749830704324aea104c0271675076e1db88c881370e6c2fe404391922c0a013c1db1686076c04d802702fa16ec02181a10fea3df43b287db204a2b4459e86912149010e0ed804315e9076e104809a823f45049ce8a5503b5026e01f8a73007e2a3c08f809b02f9047e021802702fa16ec01f83f72282296c6a489828087010c5a1811f0413343c013411f86a2010e021817d0b763e1c36380270b4e047c7e582cb004e010c0be87f50fbe1a1c08f855f0ada16ec0a6852107e24c1c02c820909a610cc2988d4c8413010c0be814d0b763e1c3638ed91f962ce208fc17d029a16ec2b6852107e23b647c386c7007e3f2c53587f509a61f743ef90931dc619241048a4115262942021c0270086047c1fa82df1369047e1a88043804e13fc02185cf007e03ac0fb819b07c9010e021855f023d13fe0138167007e010c4c442df8ac20574a4942cb8abe13b2013c2df0596009c4a1855f257e1f7477187db0342130427f85eb036d13fe0f7936502f913060f7855f257e1f6c073817d0ada0534a2a90c3076e0f9216fc167059705f4013856d0abe169c16592bf09821f6c3ee80e71dc641bc4b18b3505ab07bc9b98f6a859700fc547817d004e026e2b6855f0981009e04d802702ce250c7a487f50fb6039c80f817d076e16ec30482df05aa0b2c5d98dac813726dc013c09b1e021f6c07390c706a2026c78087db01ce431c2af809b1afa04b47e586c70c4a11e401f802705f20cfc530409b93ae157c0be850d0136355c95f409b807e2622013c55f1afa068c2d387f50fba3b8c0dc80270fb61e547e586cb0e0635541ce809b054a376a265c9b7070e2bd2260cd7d1d1e4982232c2ab1b9d0fd67a989d6831f1604780417d8e5a040a0b8c219039223ca09dc0130c1904c68978b18823f169c0b885d2800f085c7ee80068207085c57d8006815b031c78d876f07924d843b984d309962c1c3c28b03161642ec26a818f1531001e0998b13042e15542d3811f0ba604ec3ed80e70266040c0038f1b15d9001e2aa85a70ba61f7477181a102fa1f9c3ac87df0fa205ec0668347112e226c06394b70d9a406c80b812d026214cc0b186ff000e2a6c1c893010f262c1439984d31b4202b42d4413b87ea04ce10b8555023e04cc09d803f0b4e2a3c171c5d30fb6039c78d8b34827704cc081813b06060f2c0b78895073643ac09683cb1e2a047c01f83031ef6442c10b85550b4e174c40087dd0d8e393419e8fa30a262dfc1f8849f151e06848848b7482670b8c08f82170aaa169c2e987db01ce3c6c2d38217023e0b8c2aa85d30fba3b8c45d84650fce1d643ef87d1159e031c80b88a50a66058c0b094b70d9a406c37f812d000e04cc5514465842e15542d385d30fba3934081813b06060f2c1a692bb1abe209a171c1030276047c10b8555007e169c2e987e70eb20b8c23294b70d9a406c3798379025a0fc4525915d1506134c6d094510266294a232c03f14cd0b8e2aa85d30fba393418183cb069a4aec232418f8d320b8a09dc11f042e155401f85a70ba61f6c073813b031e2bcc21c8a5e831f063c09d8af4831f085c2aa85a7023e174c3ed80e7087204ec10b85550b4e174c3ee8efb007e063c52e8fec827713fc5a184c1027513fe10b811f027613fc2aa85a709da00fc08f8103042e15542d385d30fb6039c3ee813b03423b8c45d84ff0fce1d643ef87d102de2b440af90af115a0edca5b86cd2036031c1cd812d0262405c372853302c64b3437f8007289913fe2aa85a72039001e17686470c9209c400344ed8ba61f6c0738f588983085c2aa85a7203a047a09dc13b06a300fc547413b8276085a104c03f13da15fc473413b807e4d4c5394103842e155408f81031c4a04ec1048351134a173c01f80eb03ee1ba498d42098206085c2aa811f1c4a04ec0b8c7db01ce10e44db413b8fbe1d843ee8ee30fb6039c0d0813702ba407c54494668207040c01f82170276260c52e88568207085c2aa803f0b4e174c3ee8e4d1df605c4999810314e105c601f8e4f026e4cf44c2411f8e5a047c104821722463bc41048935023f05c410b84c11c4a1f6c07381a10412047c7118aec823f1cb410b8209023e0f2c7179323296e2c4a260c209042e00fc3968a5d1de20fd601f8a608413085c08f820907ea13040d08e250fb6039c0de83cb02de0e6c3968827025a52dc4b144c1841200fc48b4465a66a209a1fac3f5127e105e1bd88f68413047c10b84651c4a1f7c3e887db01ce06843968555082e07bc729820907ca0edc7f790c302b614cc7ad8aa3166a2c9436686490dfd105e232872d06a3085c71287dd1c9a1f6c07381a10b4e105c2348f6306a111a671189ae882f0f2c20b44658e5a085c01f813b03de394c5478465010e3cd40968467924a12fc08e4465807e11865338379149504ee10b803f08c20f2c09d4461842e00fc2d38417027704ec36688571311105e10b855506063c1478b8bc9148e174c3ee8e4d069a3e8495d8827235e00cc121815302e618f21fac5cf007e0ef60fb944087332dfc6f48e330672)) (q (ReplayFast.packedGroup 6 0x86c88b8af721423ff41b04209a61e228410482a705750ad6141865503790a9e3558fad1d750826450930f043a086c10487f9276638e4082873a84130874450820902c10a2e6df80c516b6213a104c691055e45ec50641bda61e1ac435386ab0c9e3c642fe873b1cb60a2c7e44183804e060404f8183023f068408f8171031e06e61e48aec8307009c04f818303724f6415341b99362173c01f83e503ee4c3c0be88a1037208241a0910d05761abc75d82b5236a06f47d98b5a856b1bdc3fc856b0836115428c803522fe4ac20dccea1006605443c7830f0b1235420c1c02707ca027c0c181b9054f0a948c482ba854b0c4495d41b98b9e00fc0fb930f0b4e33644508209134e45ac5ad87db018a039c6df8341037210d475d91c284131aac15d4183804e027c0c19251222e4aea0c1cea10b9e00fc1f281f7088e06840be85251142283429e853f0aa615ac2c3917b06ca2df41459091181a1f6c07381830346470c0dc818f037b22bc4cb41b9934e129c58641a38d52478c8ec91fe8307185c5de4181876e0f2c0b8c1a103050596771837682c34c3c15b82bb05120a2c10d85fd1c72041204fc1a1004e05f4039814d00fa058c0b08f35266e1f6c073809f1fde06f43b281a282c305f4039807d004e058c0c0816082c70534923856d0606442c44a930706762ae49e88bf282c306840b2809f83423374567407d80e605f40a68027247206e404f8219270a01f4058c39f056101f60be814d259a1b1c10c818105b615b428283e50abe4cdc3ef87d100fa1bcc37f864124b22e8492681890c7901f699b87e70eb21f7c3e887db01ce05f40a681710492491c0bd831d0342033459281bd114a22a445584d3018e4fcc0ad853302c6058403e88070722025c0588eb0813f05f40138073029a06e40c081a104120edc99b87db01ce027c0e2420982fa009c039814d037214142b6818107ca076c36d86e3266e1f6c0738fcd05b64b0c99b87df0fa21f6c07386c70412062491d82a5154634ac12686f91892110c51142a580b24cdc3f3875905b6491c91c822328960a2414582af003e17f4a1c912b0c6a1acc25f893f15460bb486e42098abe068401f90770332056c9f990c3018a2f7412c86410d621a9c37f84bb224a432459641dba47205342b68f8729320d1419f858907d6088c08481c9033506e61e58303270a01920c0c17d03de3da41f2815b076e4cbc861416586f2380c54840ad868a02b419f409f818e06f2039c073013e047e0d0816480e7027c013811f0b4e173c8b587dd03423cdc01f83b703463d7c5ad80c507ca07dc6df87db01ce4c3c0be838f03022f7470480731d6e06e45a983c9094e2cb20dcc3c91655068e1e48ace8303169c8b587dd1dc62d6c06281a1034606e4881818118a20a9c14e82ab1886313c8488c6083470dec567411f834200fc2e7811f03ee068c1f2411f813e009c01f81a10b4e3cdc5ad83b7018a4c3c6df81db00b2047c1c7812d17ba382410c938500e60ac4184942283b7068479b803f071e2f740dbcba10d564aa20d1c3b71e6d06060c086b683374c3ca1441839e6e059699784688263436456684bc823f15840ae8f3122d5042619987a10a4902b6199947c813f009c01f85cf0796238401393370fba05f41e5830306ba3c54987809b1dfe4f443d38add04563e7c8ba833a81370f2c987806527a2443435192a880cb0c0c1ae8065002a4b82032cf1505160a24181862700860cec19e814f028e1b8c4b940439e2a0a245e4930f0446089471c90ce80830f2c1818f7b1e2a4c3c88584f320523bfc24c93d11cfa476a013c04106a2019402080270136027c084855f0262010c08f836f015a24ca021c0270082019404f8109013604c49fb8183078a0dbc0b280428307026c0f7802727ee0104032809f021204c40be85a70abe15b459183c7099a23246c085d102b604b43ef907b032a1a1c550805902cf192421b4131960e0dbc594410980ca068c02080270abe2dd4098810912c504c6020802700ca169c5ba855f013605f416a86011dc62dbc3ee8f06813f027c04d80650082009c2af87f509821f6c073906f1652047e9c1893c813f026c0be8fc103de0194020802716ea12944b1409b80ca01041fa406596860106032809b008200fc8a08a6080cb026c3818d55266e1f74771911903461f6c3ca8fcb0d8e157c6be812d067e0be41ce82a5075a19dc01f889100c9026e0b38041813e05ec020809b02fa143401f811f266e45049ce8a551365047e0be817b0a1a0d1c75c409f813e010404d803f023d027e1a380410abe45041e3809e808305f40cd856d01360684013803f02624cdc0c187db0fba3b8c0db836f0d6e04b402082d9126d01062e783851e6a0102098c17d033615b401393370fba3b8c35b8b3b026204b40f78f6a8337026c265418395de0dbc58b413185b2250a04dc09b026205ec0be850d1aae4cda098c1310136068401385a70abe4cdc59d87db01ce066c2768182833705f40a681ef27e23da41f28b3902b6076a098c09b02f60c740d0802702fa0d1c7e081ef03360824a4d8833105e04c2104c34702f60c7446988d70261066e0be809b029a15b498380591f8207bc0138b3b266e1f9c3ac894309a202d483041318abe389a04dc09b0e060684013813126ba3d4c4ce93370fb61f743ca8efb0569) (ReplayFast.packedGroup 6 0x19400383cc80cb01940038b8280cb0a2c032944103ee001c01f8a3c80cb0a2c0038b831c52010ca2083cb000e0fdc08182cb00ca2c4a145c28b000e26b21fbc00714790a2e003828b078628f2145c007147a03242d38e29000e2a3c2af828a879b0f341f6c02714790f360648a38875b202c14b439b9ef61262153c07b250105fe72d8eb7003e0ebc189873a800f1cbc003416180ee23520a0c93f0792245a003c043028208640b0800702ee0f3c1cd8d7525520a9c02ec6af19e5001e02e8141000e009c0b0804302fe05c216dc37b1665058602e8007008605040138d6b0432258423887970ee210e454640078282010c0038e29079a058478b8f051e2a10c47bf82370512038c0ed85e9001e0fac1fb41db879a10c4987821907590586003805d010238a40b840078282010c00383cb28820c0c78b8d751e2a07dc84f823705120b2ca5240078282017400381f707ca0edc0b0817196660dec4ea416180e605c4070c37b1311001e021805d0282058416d821901c2076c0034341883e38fa16dc21902fa076e0a680b181620cea003cbbf025a085c5999333000e457c3e141618282010c1f281bd0086050402e8103042e08640708bbf025a062c5d0864102c106f61f282db0a0a15b40ed86e30db606f45d0925900ee0ad60c4917682c316cc36693330a2a1f0c29986f301ce298c828893a828301741e1805d02820204064414180860504a20805d03ee03241e5817d22a60b2c15a814b02c21c3437a8e9b03350b2e1f683ef015e345c96e416182de04146ba8ebb106a058215ac56d22a64c1c17d92f7010616240cd4065856a019416588a080cb15b48a9816f020a0ad410e8065037a08dc9b492f6828301741e1805d0192050402e803f03ee0d045768935007e5254530434182fa0dbc2b6893f05b200fc3fa8f7d14ce2cac3ed90250d2216ec8528b2c8283017406483e5079a0edc02e8141126a2984a4a844282830dbc49f87f51efa299c3ed857f018e42b202eca3b00ba010c1a08140890b4ad410c83cb06064bd478293850d8e04b44008217029a4f4431391db0dc6053c05783f7837a24a492d4341a56a086448788610682286c3a889eb02ee0f3c1cd83ad854e4aa21a0c30327a24e14a35821680bb082402e8a3a82ff08640f286b5025e1e4202ec17f0086050450a86f3075a0d0435a805c875b07941a0417f82fe082650a837b12f905fe51d8e29121e27ac50a8bb90411050651d816705fe05041e7804302ee041421881ab10c205fa1a0c34113d5050651d83f70281059e1d68a1a8283243c0a0816687ef0bfca2081f713d6010ca2083cb121e05bc08292b510c2282406386cf056a0b2c450805b146a03942548cf51a050ad60b782b50dd2454c1fb8283010601dc0c5819b0b120bea1fbc65517d652740de42b5914233640c582b482831d4450d4065a61e087410d848480bb085c2d58219042e0504366924d0c820194422404380862b2439783f70086160402184c10086158402e81f707ee0f2c1528ac71242292c0be807d0fea15b454d87dd05b21b3c6138a7b157d158639780431546010c1fb85610b030204563456180860fdc5638921292a292a1fbc04313f5059e4f389e913b645044ee40438e5e1584021805d071e02040f289d480cb04b428a404380ca01740218d6b10520bb44b0404387ee0f2c02e81f700ca0a940b7856101920b6c44a90cf00861a2c15d406587ee01740fb8561004e0f2c0be806502ce0e14530457b870a2c4a0b3c5610fea1f7c3438027079605f40328167070a0bb449a41678abe009c1e5817d00ca35d41c28935113a031c80b87fb16121a442788b0500c2134c0b343f787ee15841bc83850abe299c17c8aec8ac31cbc2b08563871e25f22b0ca3b00ba07944f5890f147a169443083f50ea24cdc2af8a1b0fba39341bb84a5870a28221bbc3cb054a019418180431f42085a1a0ca3d142a4e7450d405d86ee0174a2084a480bb1cbc1bb88530ac20ddc1a09441004e25844ea805d151915861c7834112f9140e744928e86ef1cbc1bb8ac706ee0d04281803f17ba14647a48a4a8a3300fc4bf811f1329140e1bb89fa89db4b6c546437786820ddc1bc84ed071e26aa27fc02704d113b60138a1486ef21941bb834107ca0edc1bc84699666169c2af8171051629920b8c17114cd0dde1a083e5079a0dda1a0c34108d2129639784c086831cbc25289a908d213b4013834112c113b651e8a1b1476243c3a889ea8997358406444a58e5e11a425284c193f6009c56344a588d20fd401383f688e3009c5a04469a88238a43978469149638a4397880f08d30f94234882513f62b1c2af82f9153511a61f283f5104a0de4221cb3315da157c17c443793f610ce0818ac687ef0de459943f586f22852003ca8f151a001c4f5412f8bca087409743c3804e03221d6d14114110e761768c5686ef0924487897d00ba27aa1a0c2ed1a9d09a650a83c3143506061348181186609bc69d405d80ba0bb40638c35068233421a8c49105750d06a0392d885ff28541b78a0885f3169c03e828a85c726241c38a6085ab2e2c55a428b85c6258a104d3371479060e016878e830309a413182611875047e0138181013e047c2e7803f004e0f940fb8183013e05f4145820905960aec16592b7261e1a2c355924b14220a0a165d30f043a))) (q (q (ReplayFast.packedGroup 6 0x90e00383cb0b06089c11480090bc6090c25042a580fe3dfc0038c95274e44da0c1c0a321b2397c2cf407f830601fc6b641db8e2e1b3c504407fa882001c03f8fab03060f2c152871302de15b49d281df293e4944292818b1c3e243c8bd8ec90e8101fe15283e72882060c1e58007192a173c0fb92b71aea1c4c35186ab221a09f4141823900fe3adc89b93c103b63a4434b87f90c3233645044183800e060c1f685cf288207dc1e5871307ea118416c81b79f56063c2c481b6861f3eac521865509424e441e341c3875645ec18781c288c33eac95543f5800e3eac1e5927b0016003474883ab22f6070a0c1c3ed0b9e51040fb82a50796001c64a92b71aea1c4c35786a30d563c6413e8283047201fc75b81db27821a5c0c182d98aa60b645be41db9aea14142dd86890d02239472d81da87db0a941e58713000e05bc2b693a5293e51041f381df1f5649442dd85250316387c8bd8ec90e8224d436794ad19790f9ea2083cb054a05bca4f8713076b05bc0828d75192a15b435786a30d56462478c828311ca02340c58d350a490b663ee8f5f1a4d0a9616c82a506ed0b6672982d8854b0b64003944103de0a947d58583147e467479e855316fa4aac3ee8f5f115e2a5c1c38990854b0b64a2081ef0796001c15283b519290f1e29085250b16184c92543b58e262f3c3558535114e2e9441b41838c3618649b3858903061492152cc950b7614142d287130cee1a04351910d054a14e42a98b7d0fba3bec38d91370e0230ba152c2a50b7635d48c488e50dee15fa1bbc56313f50b662e783bd05b251041e5816f293e001c2b685830e26325489b86ab231219a434b861b0a4a062c4538e9101461d0449042d9879635d438985cf288207dc0b7949f06ee420c16c43778b760f2c0b7949f07ee3254841856d02de35d428288e50dee14bc1b291671d490b6627891890a3d042619a8108850f39f444341c3a22e070a0edc311293e0ed42a48c2e83af1adc7cc8f7d1499070e8c8886e836f3d9c88b85251c8e1e3a0c7cfab1b0d056e1c2899881c3009c501409b95b20b64495407d83422b2c0c7899c800f01f439783e7000e1cbc03e81c301c2026c77c8d6b036e2754397815b0b662a345a08bff0ee20e3c77d8287158d06de0e1800702b61cbc03e809b01c207bc9fb8fc107ca075c10b85b316822dcc5b686cd1a6d026e003815b03863be4070807d0e5e394c04d89d113aa056c3978a8d02ba1f141c78059036e2b1a0e1c07d0e5e0b6c03e815b000e1cbc59989d503de0fd41bc8ac681c31cbc51d807d8e5a01f40408a3d01c201f400381e910a61cbc0d1c37b03b50386070807d0e5e06f2070c07d000e07a40ad808128d23d3435a81d7034501f603e872d07da056c003807d0e5a03840f785d10206026c28c40e180fa1cb4a2080e10a321742070c0070e5a056c1f283b700fa0fd4070810303863da2070c9f906f2284a03ec0e100fa1cb40138209878e12a203ec07d000e1cb4070802702b607bc9fb8fc11ade068e10b811f8d9a28b46268a3281c316940ad872f000e01f472983cb0606026c78b8f151ef6085c4e78e250fba393480a81a3221a0dda03ec07d0e5a082408f80e114cd01f60ad800703de0fd403e41d789ee13cc7e88691138a26e474582b703ae3da21fac219010e0a0c75a8b8680fb1cb40ad82e300fa1182171c3f513f508f63978a3a82b71cbc0ad80c91475056e39682e316260b8c0ad872d047a00fc08f8a6085c71cb41718027147a1cb41718167804e059a171c15b05c61cb41c389d685c716040ad872d047a047c1c38988847b35b40adc00703de0b8c043934d0e5a4fdc0ad80270479056e003872d05c607bc04383e5076e38a42e1934d27ee2824081856d20f6056c5308b0511922c222e1c0070e5a170c01382e303de021c9fb934d0479070e0ad8a8f034245a40e145d18e5a28f22e1c0070e5a0b8c0f78e290492170c4f581030ada0dbc63b45c3800e0b8c0f783e5076e3cd40968889000e394c242c36f14290b8e17180c909490b8e25280070e5a009c2e18e5305c62c4c396838509090b8e003872d094a009c2e18e53023e00fc17145c38e5a170c2e884ab8956275a2e8c5c3094a1cb408f803f234629822e1c00703de0f9441293e4894b12944fd423d947a282450d8a2d146616947b68e4304790f1e4f583c7143516a60d08f491fde267a2c0c86b000d15fe8be917f02e60d821e2ca15078a27aa2b0c5bb21cd146659a8a8f0792146216ac2d5049914ce4be905d141114664eb8f49151d0196032916a8a2b0dec53344c186f62852254ca1b12fa513c4f54485870e1462238c0c70196278a234c86102fa23b2221ca09007e2c42218c907007e254a182c30506b90fde2b68ea1231e49d487343cda31e0aea17cc16f293e0c0c78a92390dbe427c6a2428b91fe00fc49d41db9666020450a41bd93aa02044be40b1921e05f44b040078e5a001a032cf0f2711010e49c8edb2021001e39783f7000e06f414580b100ca001c021944103ee121447481da8517001c1fb804300ca02c40de923907960c0c78a88951aea3c5c84f927e81630fdc00380b101022e0a058c0071706019405881f707ca0edc1fb80070abe11a417c837b130d02c61fb8007016206f60138b828163001c5c1804300ca0fdc10c817d029a02c40de40658e5e) (ReplayFast.packedGroup 6 0x1abc9ad429383b60aec14942d9863a032216ac00723a90b2e00785490a8a013475b8e69003d0ae612482d4856f3464197829e854b16ec8c48526853f347c42a42959d9231ea033cbdd00ce2b1a13dc68f034906d61058207256a06d2121c20b040e001c0dad137034902be2c49162803b003c10590fa8037021c9fd801583de001c79a80870036005400e910680bb3b3496486c30e51007692b93908037003c00881b4802b0a049c9827a801f007400781a110c1003e007872b002a1cb445e855f0036168c00e85d30fb6039c6df80c5038a0f04463401d802a135c007872d053d006e007872d1786216200ac015056e003c2fa801b052e211c165401580ba0822007c2a5118e02bc0078007034a17d42f48697002a23a442e8763119d005615b83eb2982090a007c55f001e007400d801501020a5442f88a3007e3d3c436429585722182057c2b7015e0fac1f7829485730adc05783eb07de0ae414ac5bb05290ae601f8007034a003c2fa85e90d2e0ae4117809f0ec6219a15cc00704850ade15282b70e5e231a15bc469118e0a960668860853f218c0668850852b136424c42438bea006c14981da84130a7c0eec2b70349076e15c82a30349075e2368e9f092d06de53983c1166d069650181a501920694501803f036e293450180cd15a6020401f836f149d06de50180cd15a602045678f51140506960d28ae1140600fc0db8a53019a2b4c04f8ae283ab12f474e84e72671070e4b881dc8383078c20a81d508bd06de06694a2834b2fd4a484167887e11342a8416596aa033451741638b7a1a4a0adc20b223504d62378ba681c31bdc2f785ed02de15b473b850501c2324409a836506c6056c8958bb5226e0e7c14a415b82de14142b681351796459c548864f176904d637b863d047214ac73241038c7a0d8a070c0e1000e1a3c2de86f702de39dc89c82b707ee08e40828c0306c5038634782bb1cee16f41fb856d02de141431e86f706c6041434785ef0bda39dc15b839f0fae0a5a04dc03f019102063968067004e038203ec11102162e048b640678e5a019c1e58007010201f478a809b1dfe4f3a04dc13500fb01f40ad84aa810301f40ad83cb000e020488581350136040c4bd838f13f104d61e58303148e442c5e48f15000e01f4571806706760cf409686c71002085c02086e30269020603e815b0af602020adce5300cf001c2e7806721f2056c1de83cb0606291c8858bc91e2e3c547828e7702de085c31e85550b4238943ee8e4d069a0e647d0415b80ce001c87c85cf077a001c033807d02c6040c51e40678e5a019c070c07d1479019e01f85cf00ce0ef2040ca99070e2652033c07d000e070439683cb02de527c0be856d02f600fc03e800701020f941da8fab061e063c928856122f6391c2928805275204b40c5936926722af46598c2b1972019c63a4081800e05f42b68583079601f4040858b0b7645ec64a86ab27821a5c5648add106d02061e5807d02fa5104003856d0b060bec0c58c950d56229c564407d800e1c4c03e81031406020477c807d042e1c4c08180e10d9a15540ad40e181c201f410b81650d9a001c1e58f171e2a01f410b85550b4a38943ee8e4d069a2e3c1818fa101021c4c0818801216204b441385e717e6045c88184f9102d059610b871302061b344be93171001038603e80e10e26085c08186cd0b4a27ac0d28a1a81c3394c040c713010201f410b855502061b340ad40818e2602044d4807d042e040c00390f901c10206003871300fa040c50185cf010207dc03e94410e26040c0eb408182de01f410b86cd00fa085c04085550e26040c400812d1be6056a070ce250fba3934299408180fa085c38981031c4a1f7437486cd1c9a3bec40090b1025a0fc436681db246201fe1558cbc80fb001c03e807f010203841e58f15261e059477f93d081c3001c38980e082cb01fc0038a9100fa020477c8d8902ca0e3c4b441658e26001c04f8a52810301fc003816500fe01f438980070b9e038400383cb02c6238203fc07f1df201f403f800721f202044d4897d266e1f7c3b086870fba3bec2af815b1436497c51986c70b76147c4878d591459026e143809d253101fe03e816700fe026c6c4820882cf01f403f809b0386157c0eb856d242205340db810902ce0cfa0ebc5cf03ee0f941db84a8838701f400381c302de15b40a681b7033202b43718bf2838701fc1bb41b780fa01fc04d814d068a157c0b3c6c702b7498450d409b800e0f2c78a930f01364f4477f82ca81370f2c885830317923c54389800702c63c142828287067a1b8c04d8041026b04d43878697192904d661786691929026e1e585cf11c101fe03e8713000e009c1e58f050606442c987807f110e0a1c1f593d080ff0cf419d86c7025a264a03ec713000e01fc03e8027140245044fe407d82b601fc0b380070136216c03e8a02813701fc0038a0300fe059c1e58007013601f63fa87dd1dc6075c03e8acb026a26020adc07f02b6059e00381658102280a0adc07f079605941f2800703de056c5484165800e01fc50183cb0b9e0f940fb809b82de527c2b6871301364604096816503ad01fe38981670e26001c1e5807f01020fe471481ab1efe243c15282071f56090c18781b70386154c250902f04260fd45be86b311b61f7425f8a330cf202dc38a86fd1991)) (q (ReplayFast.packedGroup 6 0xc36233868d09e60c3429c802f0e390c36355868d0e2613cc186856f0de50c3638982070d1a034406a821f003e1c64279830d04e61c7608e86f183d61bc238dcdcb19620a746d947198672445c7fc430d81a2035400f81a70a6e1a0434685cd0e32064c7fc915b0a4e0c343888ea88e3314f429d84f3210a1664351863f17220dda389c68d08f21c4c08590b90e2b0104398471389e61c3e08e81eb03d21bfe34687308db317348a682070db2007a379c08b023a1bc60f487308dbf1a8c31f46d9806e1262368c605085a18a2365d36708c1105608c8bd7022d0a6614c8414834b4e140d246c985323b121c1c2990705060e14c81828d6f0a643cc46b585324e020b1c16303490a1e14c8286879b0f340d241d585320752007c00f03490be617c81a4831f0a640c74697a73206920bfc17f034904be09781a48d2b4ad40d24693a27a069202dc05b03491a4692e81a48d1f40a40d2409d85320272098c29902610d461a881a48337066c0d24007800e06922bac575034914b614c852c82bf057c0d2468ba5520692344ca6d03491a1667f81a48d070a6456f467f85322a2a330c29915b9197e14c8b2e8caf0a645a5465385322fca323c2991dad190e14c939083bf0a640ef45cb8b960692315cf6f03490ef61de81a4827f04fc0d243b5876a0692312caa50349184e14c8e908c1b0a6473846099f4e0692223c4470349180614c8e7a8bfb0a6474e45fb853253022fac299185d17c649881a48bd70a64a1f45e985324ae22f0c5f103490d361a681a48bab0a6479e45d185324e9a2e1cfd10349170614c8faa8b530a6486b45a5a0b206922d0c2991281160e14c93cc8b030a649dc457f8532436227bc4f7034915ee14c91308ac70a6488f4555a6fa06922a9d159034914e614c927a8a6b0a64967453385321fa21eac29907a914ae14c8be28a4b0a648d4451f853240ba28cc2991599145614c92188a1f0a6489944f1a272069226dc2991f3d135e14c87ea89970a6476444c185321f9225ec2991cf912ae14c8e7889530a643d344a185323a5a24bc2991cbd01ce03981a48437086c0d2422384460692117c299045d0abe15781a4843308640d24229853208a2115c2990455089e14c8226851f0a6414744698d060692233c6910349118614c869685770aec0d2421d843a069222fc68b0349089611281a485630ac40d2428985120692226c7b3034910ce34a81a487eb001c0d2852507e91056443818e87230d243ea878d07210fe637e8e0e87eb0fac10b43ef97f648c458a829d1a36143c6da43ed923e00fc47d43eba4622c541558d311c0a143c70a415b8cde01c2007c00f02b50be600782f882ff003c0bf405b801e016a1f3c00f09b50f6e00791928337003c0cd43cf801e360a1b8c00f06e10cae007832a8187003c06143cb801e263a1e3c00f12ed0ef6007873a8777003c1dd4019801e00620cec00f03390ed60078ffc8733003c5f84377801e23921b2c00f1d010d7e0078958869b003c75d430f801e45b217fc00f210d0bf600792fa85f7003c80642db801e4f3a154c00f27a90a6e007937e852b003c57e4291801e31aa133c00f24c9090e0078e38847f003c38e423d801e2b6a0f7c00f208d070600791c6837b003c75b41bb801e195a0dcc00f1f75068e0078f568327003c7c04171801e3e0a099c00f1cb5047e0078808815b003c72e4073801e1a12038c00f0bf9007e007801e808301b400dc01b0e5e2e0c51e803f002a020428c401b8e5e01c451d80c9003607a400a872f13aa2a3451d8661042e005439789d5000e069445f8b4100820b6a00dc01b00e31cbc00a807112fa06f40408989135e01cc1b789a680e30204038809f007e145204fc081098101c600a80810b4a45ac3ed80e700e20bfc1c381b90b5101c6040809f098101b6397801513962dcc5198b75070e00fc584809f1509006e3978a3b0e5e1cb45c1872f07ca005400d83cf0346275200dc007034a1cbc1f2801500360f2c94489d5151a50845a0401b8e5e05c400ac00f03de01c404393fb1e6a0f9400d806d01020f6c00a8f9b0286070463d406d847a006c396872f004e2e0c038801b0e5a009c3978f3509962d0200dc007034a07bc038808727f63cd4096872d0e5e0f941e5801500da085c056811f003604cc0dd80b9269a2dca08fc72d003601c404393fb03de0f941e5801500da3cd4096872f042e02b40998b82815b021c51d84671479006e18e80ad003601c2056c07103de0f9418e8f35000e069442d83cb0ca501c6397872d047e10dc12181ef023e4d3403884f30232099c00381a5015a0a6c00780a306be007208fc1930e5a085c0f791510e5e08fc21989f9023e27da0c9c193052202b62b681ef000e1c647cd814d015a1b8c115429183de001c15481a4832707bc00391510ada1cb411f829105fa064c86285250c322fcc34b8669153d0a460a6814b03de001c17d927b1c3e1c6414a820884ef47fc359423f8492001c13b8e53047d09de1a68f9b061e08ac13b861d041108fe1248007069a3e6c187822b0bca187411f8291041108fe0f7834d07ca09241879239000e3e6c1158617047e0964038861d0c4239f4a4c872f17be1cb400382092556007486c85c1074639545fc434d849207bc0038719061d0d160038c9503490c3e0f782fb800e069489b8c950cd2) (q (ReplayFast.packedGroup 6 0x15bc14d922d0e8639d2107c4e30b92082c1ee820f046a028c118821501be4b649218051009a40e4475829305c20b9435382bb221e164c171856f0cb2488c26e843d05364fd491681f50d7251d2171c2350462085427180a3041e0b84353910f0b3616642c9829301be014481c88eb0576185c9eb804d26721cac96c85c905c6003c327912b0ae2262c1c48bec85c717841ee8f4304320bfc45083d905c617e217fd11715ee47b2172c2e1046a138c10780a3046208542c386a7277d0b861498235041e028c118821524864b6492082e10b6a102c17292410e56138c2ec83dd072a03343b38a2b1462133c43442e587ba1cac066890d11f217643b342e1846a028c1078231042a4b64920829309c6037c028903927ae23ac92185e1019a172410582bb0d6615d434e84b105c2086410e805b0266142456a8d0905c70bbc62942e1819a0f744ad8c170c350a4e11a80a309c6083c118821501be014481c88eb26724b6406682af0d560f82118c2350146138c2db846b0c12184c7f24215841e1c4c0668d6d041e08d4270821504620dcc2ed86ab0576185c05185c904161a2c111865b1fc20bfc20f850b0aa2090c080423189c615fc2fe8541046a028c30988eb0a2a085427080d7041e17241058c95246e13c42ec8183070206f410f8614842b08d406b80a309c6082c17182150b6a15a43958e750a4247a408581930e6e4a4c47582310526470c1e68621096206f41484231846a028c271872b252623ac855820f019a0f7410582af08be1dbc8c5837f0266166c2578f7b23c239841ac83e0842b08d405184e3042a147c30986b2842b083c2f08235018a0a1410a82af23861a64278810b03e2316c38a93890ee61e1417082e505d608c41408bec89e31c4c1b94215841e08d405184e3041613c434982bb0ea61d8408e85df0b0e1a8c8e784b5069a152c1b981a324720c4c37482148ec3042c14187628ea7083c2b885db06e703341ee838d0ec10b8e27082351d1a0dcc34982e3057615a498443739d1a028c3098c9485c713847468235041e0334271820b0aea13c415d803108be4c243a985b51e9630943b784af0ef61dfc7bd830306e60b8a3bfc39f23b51dee2cd859907ba17241bf918b0aa23dec8f0835904fe4d8a3b7d1cf069a1b6c3b54615819a2822270c23501ae028c10783dd09c6082c2b78c1111d64f5c270810b1cea488c2c3947b0d4e1a8c494907505251386608856f2482137430a829b0c9a138401b87658d560aea270c17f09c20f621f0c27f187e27ea11ac285041e08d4271857f0972178434c83dd072a0b9c06683dd07c21e7c3c193870ef508d610783dd09c61d9420c8395046a11ac3044235819a28b41ee82350ede1dee487928d26f11dbe17780c7099e33ba3b5c0cd1f711da610d82ba8ecb138c25d86a3019a1d8c3458fb88ec7033495e476182b225922f0c3dd07820e52107c4e5019a138c62f857103ce05aca4b8fe30bbe39d42c385e11b62399ca3d820f0ec2243c11a8a2d102e34ca3b0c0cd12ba2dc451484cf11e917867e380cd06ea28520cec2a90dc60672068c0d10bc11d7655584cf15591d466a7876919191d3e334861108c11d0e0fa873d8db651d239dc129067d17a62f482ae861b08bc29c830c8e6f082c7608e2d052e12e425a928b252601440c989268e67028c2b185148e3b10cc24d4719807e27c2316c1bd0765056e316815a834b0c0c0d2471587ba0e52389c3dd1d4e0e52387c30306751bc658f803f14151bbe28f81188db3174408b404b8dde0114025452981ce1f6c3b987bf24fa14a47ff46c58d861c42347c427012919ae0c581fc8c4b25744a283f3128d0dfe13d837e8c3711646f18ca91bbe253c62b46058852181401540f596e2257426884c516ed034607a80d08bc34e3407f8c728b8f13342618a808773133426189c2842b117c1a681330d8906de0db83b9240502ee05d821486ff1ae48c440ef9aa6323c0778cd483df3a7c30d846083af051400f41359c922632095cb131e021f747af804081db04ac00f40d193de4e340768ca6813717b423681ee80fb026c0eb807d138a07ac068407d89e6075c2338a7d0136045c1bf85c3040e17342df8135174e0bec2c9846d00fa3a847bb87290bc23a2c17e863502cd01f60eb8689040e026c279837f08ce04d41e38117138a170c03e808b04f23a2c2e388df04124eac7fc41d7813613cc312868d022e4aac53e85c1097a3ddc0eb462581361bc44e2437f805e045a186c6170d65075e0458e8a834f18fc038409b813616fc2db84790e29034600387308137026c068800d01aa069c003868f0b8616642368ea104124f5c757915b03a60ce43129204834f026c068800d01aa069c28580d909e6173425e822b03ae178c30b87a281ab1874115846681a313cc10380d501a2007c01b802f0e1e126a04dc0d101aa13cc103830d0136007c01b849a8137081c18684f301361acc327861706fe09e406880d5001a08bc9a681d30db10dfe06a80d1061a086410f8207003e069c2e6850b0306082204dc30d013608641b2c51f0411026e18680d101aa081c336821b05f6007c335864f0c72026c8aa83650501026e00384f303a618948fc809b144a25f41bf84428cd713cc33580d90d3d1b660bf85548cdb13cc2e0849a8cd7034406a866d0cd61b62379c03f16c9) (ReplayFast.packedGroup 6 0x81c06d81b31ef63abc18580bc8367018c233860908da1a1414b81dc81b7018c0ef9497042a074c27b82250c12164c23384ef093607442e48e8b0ad204246ae8f7b03ba47bc7c440bd89de15bc14d903c80c7077c0e6872f292e16dc27780db017a06cc6cc823300c644dc149820b0bda17cc3348e868527132c89b4063a10a2214236829301d6018c0668880852723ac15041b38366325411ac5d1226d06ce11a81df017a07340e980db0e561cbca4b85b709de0a4c104871b07560ec429c86a3066a0c0c2cc8bfb09320fc415489d10366204409b89c085530bcc283429383be1cbca4b80bd01d613bc4778949008a08d40e681d301b616dc28f801d061a456c1828eaf025a166424c83f1036603341798feb12d906ce4e889c103660dec50541b3816606cc724855a846b077c0e9872f09de23bc13c82350146147c2f48f88846b1c6c43980b31d5a328a05ec0bd01d646f2102c02f11dd036e05e80eb237a14142db85c901b6167c2368205226e17ec7548208840b14142e485f481b703ac27781df292e16dc2cc849907f6413c47740bd83be525c07585b709de11ac06e80bd09320fec82988ee817b077c06d80bd08d616dc2778fe50932184c1ff8e8b226d02f623585b709de02f484241df840a11ac07582350c1213bc04280bd08d6473c2db8fe5093244dc74581df0e7a06d41bb423589de16dc39782351fc902f620c80bc846b1a8c0fa921e809711ac2db804a840b08d4102872b0e5e2d9a11ac72b19ce081607580e5040a033423882ef19d90816075872f10320a4c07282a9072a2894397872b0342230c1028b630ab21b3477b823516022d8c776812d0aa62adc1768cec85531cbc5a7872f01d620645af80e509de132467d42938e5e13bc07581f501ca03ba11ac2e919d908ce25e80d50935085639788cc838b336449386e8833b1c14504406380c620aa0adc3a90f99053e180890e81bf1cac06886e9041e1cbc0a7808503ce055406f414f841e034439783be81ef324c6b880fd1ab5034604284e30b92082c28285b50ad21cac73a81e701a240e407b814f02ee15441dd86f526ce10243fc88eb05762bdc31191e8829f021439784e301ee39d40f38ece828f12d425d81d31ef503de27180d1207215a42da80851cea079c3978505041e172410580f7028e028c06e89ff27ae060c0e881d303260aa4148819d0aa23dec8ad89270db645dc19a83db2336100c018862b10762fa4623414789c612ec34e847b1efe056a07bc4e30ad216d41058ab90dc6051c0a791e907b6188c07b84ba82b7138c73a81e70e5e082c0ad860101ee05be10c87d882b739d42b485050b9212ec43e81d10aa23d1c06e82a881ef180435182ba81a315a42da808509c639d40f3872f041615342a58421083e03442cc8673095e11cc76090351efe0e7c7678193217e2ae403840d1883e10842a685690b6a02142718e750a0a172410580d101ee06ac1d1859f03c204cc25993670e7e3e2207bc2971c5a19c48d684b881a31064210854d010a03442718e7503ce16d42b485050b92082c00580170146400c1e78baf0ff20e8c35185250bee0aea068c4e31cea16d4105846b093247348e7840701a20f9c338813313361a1414b40d189c611ac8e7820b1c6a40e42fe80a301ba4f5c0e9817e810b0214068842101790346271846b19d212e43518ff6810b083c39781c516c6083c3978a250e5e0e54397820f129a1cbc1078b5909c602d4063808502b632d2042c4e3041e034439780f7010a05bc28285710b92082c92090bb125210047ef807910fe2adc1dd8ce918e208cc59041c58e5e1cac1078b670ab2143404280f70ae21cbc39580d1041e138c2d786cd072a28945ac894d018e3f3c0d080b51602472ca2c812d166e05bc10a87c301ce3f340e28b21076e2fda10ac6cd0ab2144433d83f112522d3a0b7c395129a031c5ac816f031205b41ec8b21248233a41e4815b1a010216397820f129a138c73a872f041e2d8c397872b041e2d9c397820f16b21b342ac84e301ee15c42ef85870e5e0344107821513be1edc77b9461137a29644f08a692472490404290650463011400e42158d9a156451281a1016a472ca30812d169e4894674906481ef0854107872f03ea138c73a872b01a2253407b80ef03ea2534051933925b249045e682590eb903de07780a326724b6431586e915fe30f2077c0ef01ee31b407e8cd081ef03dca04421589c61cbc0fa872b041e15fc10a85fd0022002c05184190122301c3518955128e252c33c8d66842b15fc28c93be81a31cbc06840df96ce28945b190b51601034639580d101be1d920adc4cf169d037e3a78c9481a31cac10784e301a215fc1ea85fd0842106474685fb19d212e44aa86a1128e252c31286791c09034606880a301be01340ad40d1841e138c2e7820b01a2085401786a70277112c09d8bae842b083c27189551299034632c82790432032450f8a1d120603442b2415b8e56083c271820b0146037c96c805120724f5c0ad879b0c9e086402d82150a12037c028924325b2185c2e4832b15ee0d7c3608c2507b2055c7b3819903ea177a10ac5690ae21ba457f81f51ad1056e27180a301be014481c93d72486327496c86170e56172410593e7042a15d41b58f4302b6003c887862f13b2164c19585710bb627440a98d10842b))))) (q (q (q (ReplayFast.packedGroup 6 0x77406683df181e2f14604860b044e2e74060888d005602640758c131756137c86042d38b2a01e4002830106721614142c27b0e51077618081dd05a62fba0eecbf900f2001419982850a8615140ee83630066081c2a0853718360e9422d845505ca36bc4a443a59b0a37020eec3a503ba2fba1d2c30105a70abc60d41dd840e01e4002833906020864169828503ba150429b91e50d5e1152169c00705a604045fc8be70a0a0ca65588c2285a70a140ee8d8505a50c06002832906020dfe1e08b9c8653150c29b8005077a150422a845b06522fbc019850b252a09cc00e837f07820e946bb43c18f522fe21dec0050066185c32c822a874b1a9431f4005800a01e2113cb9d0906303a03cc50510820e9401780790af6089c29c808d07d62742172c5970b26142c03a810d0156007a03cc5090a0a01e431086ea80f321041d2802f0a0a01e494e808d11c6274203cc8410b0a001c1d2802f040e1654282850b04121ca41de8079003e0a2417243bd800e150429b83a527d211545e2811120a90e961de800707490ef629b8541077a116a1d2c5370a82115c22d86ad0a6e150422d83a510821654282858504121ca41e082e598462bfc285850906320b921e0c5090c2e193400743bd8cb21752172c2e50c290e0e1948bee86ff2e6c5cc82c717250ca65ce829d17f10b965db8c230652301216ac533000d0ade6dc829d1ba10a7e1978c8083e70adc68c829f079e0a741908dc8816f0dfc172867705aa0f0c39680070706077c30e84610cca02dc0f9801500da0f8c3578a3d000e077c1de847d07ce00dc2068c1107ea159c51d8081098643c41e08a1887eb25e4261897487d3284c1bd897a86ff0b9433b82d507861cb4003838303be1874230866506fe02de1f180b687cf37341f0c29d1b6902de00382f303be1cbc05b80810abe0f048788900816f1d5c51780b712150f0e35183c2879f0adc42a8321195d0f0e16a8cbb193e0b0c65143c1800e0eac8bd8edf222e0ccc7f9821720ea0fba1dfc081007e0502179c2f3100a28c216ac66905aa1874308861906e7001c6c786fd236d0b9600383730cd21cb4230861d05c90ef66db8ba91b9d0e6e1cd8a2709a6241a1cdc4d1099a24121c4c0070eae0dfe05c806c86e73224003437187de085a1b5c1bd0142070439d81b086bf0534a5c427184e21cd2195c72d00350c3654387d31229048e28581231d510b861708dfe811f2aec04743058b06167a02bc53b0a7e015a180c61d05ff00cc11542f3900a02dc48642e38afe0e8c10a42ad870649b2147c6690c3a118210ac57f0b023b54147419d8c2a2812064c19d0e5e0322095c6690429032617f82ad05c6067400383050b820c041d5917b094204ac17980c8825706741f28443184204aa179d0e705e50c060ce82ad0602001a182c2ad03bd0c061f18c8885ff067439682fe85cb1d4400342b58c86179c70e42ad833a001c15a85c105ca0b8c095867f05d20ae4180857b045e178c2f2865511d600441238281055a062c6a742ad800e0fac15683f48603067400382b5025619fc172844305c603ac004800b2486020c47589550bda091c4a842b98c26002c9d442b5856a067400383e30ea10ad617282e3033a001c1f280c905e614142b6805f22ce184c355801105722a6c88382b504f90bfe0ce83c314110bce0ce817d14110b96221812b01d607dc0ce800702560ba46a742e3833a1cbc0ce8081019104ae095819c81930324503412b926a1cb450480c9002a001c09589a6838f118c26183c1019e14a40e38af90a624e2a170c6fd1bf10aee60885050ad6499c29786f506e20a6c49442b18aba3ea204dc5e501350aa62f08a24827b005409e42a7a376076a012c0250da10a1e143818e813b027435a42a18c8e001a0adc6c302b50a4e32b8006847b11a42e5421591d6001a0efd1370561074610686bd00e106ce98783bc822b053439e85b50ae217dc68592c106764c1ca1840bd826611d403840638ad216d402586af09ea17dc02fcc950575012e025872b0e5e3762025c06300be012c00384f7070e2c0410c83e88097018c02f804b0e5e0fa2025c063009602f4397894c817b017c2b3806302f613bc3978a250b660dec1c38b21160202f41ca815d03423d844e881b30d8e3b2c096875f022a01647d941b380be16cc2db872f00c613bc0d98b97101a2cdc1db8303047a476c1cd41b389de017c0d080630b6e1cbc461812d1d961b6c0e889e50ee245141db81b3020b1a8c355837720ae153408241d18b6e13bc33b81b3893a15fc10440bd80be05eca62807d13a229d433b8c9480c7017c0bd8c5e80bf1cbc02f80cd0096018c799890e80c71cbc62d805f80962704799894c8097077c3979497017a270405e80631fae13bc0ef872f292e2d3c7eb80eb00be358c61b84c900962d7a05ec1df292e018c27780bd1fae03ac60081b3158a316a0d9c04b27a5036e0648a2480c7018c05ec4ef01e1018e0ef80eb0b6e13bc0e881cd00c6119c34280bd0d2a1da406d856f0cb20a9c578801f0a164ff434e8e311fbe3dcc1fe83bb0d7d036e0ef81d300c602f427b82190b6e13bc2aa821d08ce1da439581df292e03ac2778ff727fa182424d8f7b081e445c8c340bd83be018c277949708ce02f48228d98817b018c304846d09de119c53e81df292e085434281d309ee) (ReplayFast.packedGroup 6 0x1c2798e0b01d63184881802104de0bc470786b3085e477c6d38201058a0d1c1ec8dfa85e31a9ca0682f084df09541378da7281a383a001c17b09e6382c23c80eb0cda111c65c8249010e31841a78e0f085e00043a287490e9a1e2c00180cd05ed0d3e353827505e3384c150c2c91b4d09c60598ad6826b0e4c29240b3826a001c13880b3197109c6138872f05422582174c2cd1bf50a86138813501620f8c1df8dfa84e302c41f18dfb1ba6001c02f827105420b541668e12854309c46e980b1000e042c08883d519fa1acc1638da704e61a0a138c0b107c637ec6e982bf1b7504d6397813501620f8c6fd8dd30e5a1cbc00382711476243c040933705e228543ee89fb06920d3c77d8df11b4e1c5c1a2827507f109c600382e9121904d600a809f9476027c4be407f80fe3852091c04b051d00d636a8e0c803716b409a85128033186428781b503be459c59f86690e46118413883c106ee0a8400d83a307ca276437286af0d561a8c1b9813300321ae41cb8035024613547618153116e3a1200dc72304e20ddc00d80b107c63d9a1bbc50f0a66077a1b9c6af05421262138c50f03be19a430c872308c22cfc8b386af04e2109c1cb881f06fa1abc3558271084e0e5c1bb831e84e3143c0ef86690e461abc30c8461167e459c1b98397103e09c41bec51b0be909c61b9850f0d5646dc1bb828304e227cc0668aaa86ef143c0ef86af06fa17443098119031646c21b9c3c106ee0df428786ab236e09c41b943c18a1e077c33487230d5e18642308b3f22ce147428d881f0be90dce28781df0cd21c8c355861908c2012c363812d06ee0dcc1be8283078200fc40089f486fb143c0ef86690c321c8c230804b0cd61d421bbc50f03be19a41bb8089236223aa1bbc50f03be19a4391861908c21744881437383f61d420f4c1e90161063e2de8e6b1ae6151c0c78b8486e309cc0d3c543034d0d5e0a990ea86ab012c3984343a7960b4a18dc20b096a2ebc210801c860f1f841be40bb8d721baa014c02901750c162f785e703721132170c53d213906b600b857f042a125c0d6859e8257001c09583ea85af13e422b8117006e007216ac51f0b890ade2558304854b0a9441e8342854b210c416407f80fe375a149c6d70dba01c2106d2ad1dd107be15b8cb68163001c6448007178a2f1c0f78167016e0a84106872f0d5e0a4c2dd812b014603bc058429387460f92106c0070a66059a0f7c00702ce06c619580b682cf359c6a782ab19190416022828081831cb400dc01b07c6001c1a280c1016e12541b882a50d560414284830b0d86059c5e385ea820b001c1a280b7054a0dc419980c1006e12f400d86ab0d4604140d8816787c6059a0d8c39f08b5059e0038bfb0dfa3592082c0b70d0212442468495041a001c183829306a60d541ab8377173e0e0c140863f02ce14ec79690848037001c1a280c1097a0dc405b820d00360c1c082401b868a0dc41f28007018212f405b8491092a11e4355872f0d461a040d88011002e006c36290a7063617bc36082d5173e07bc0d480a123ea091c14088b7008207da00dc34506e20304355872f0d4606c400380b706660a94106830b06ee0b5c00d80b685af02dc340849509220f94003848d05c22fec38d837305ae0a7437e8cb686e71bf46dc42e1835e001c25e815b1ae63cb47458005083616a4537845c836302dc34083e5000e12f401b820d03620c2c1848377003e108c11d863f0502153c03b830f008a40d40fb41b1816e001c36285e9214e2e7c75481290362073416040c1868a02dc1b8844b0666001c152821707de0b84060800685c30d141b88333000e02dc152844b042e0fbc1b9845b073e0dc41a28333000e02dc152844b042e0fbc1b9845b08860b84309447582fa257a170c3e5000e085c1f786af0e5e1aac05b80110016028c17081e9201e40d429f854d08aa02444aa80b085c311e402082e101e2050222dc31b002e17a2225c5bb10f50dce1b8830b05a90dc605b8345000e0a9429c8ee50a6a17041b882b98572001a152c50f0d7a0cd439193950b820a921a2c007068a077c02f8b3f22ce19a439180b70c3207444ec815b0b7617d21a2c345016e112c24a939b06e5112e00381df08960ea42c0444b868a077c334800722ce2cfc2fa44438b3a16442cb858b074e17aa21ec7f90ac22a9a205c6ef0d6510260178538834f150428481a683df3aa40f74403884206f2200d4b116c9080601e878104010ffe34680b683af25bc01f89be8297052c0eb43fd84c240021fac60b090619f4741800287cf0b3c67e43cf814e39b21e1c6dd0dae038403843c1956603344fb43bd8646371202ece3300b90e9601790fe8677090419d80c8867b038437543298e3e1c42180cb5d02c90b961bc86f085a70cf4064426b8e322aca113d1b121d50776153866f0cc6076a04ccd2d1a5e11f4640402b80ee007a002c005013212f4015409981320774002850520ea089c32c8280844f164c2c28449093902660ee80050a0a41d42c985850d2e15042a1838301321b7c6bb41dd8a0a001483a85410a6e09d41398d9e8057141401540c1860614ca04cc005097a0e0c3288d7680f307d48a381f8805741d42c985850d2d00165fc800504da09ac1298c1517c218cc6f48b88800b0b4c03c83010432001c00283390a0a0ca4213830105a6)) (q (ReplayFast.packedGroup 6 0x27241bd8b268377006c06a81090102099401380c104120ea41d380b103ee001c1bf82090afe167c2dd806d0cf202ca084c081000e030419a94990ada12f4084865900fe0a84059412b8e82050206ac01b0182082404083350666009c184800701aa005471494990ada12f401b81091e5a42ec0e482f3061a007463a40d58102009c18182d08037001c04080c104120ccc01383030616081c14f83f1097a00dc3119075081e2bc432c866f09820a040dd808d01aa0fa400d847481ab020419a82568037273c10b800707d205f400d813713a50206396808101aa085c00385c10dda222c1f782b907d50356003872d0192020410b85c10256001c05986e901a904ae29a853900161ba4003812b03e50206151872d058609ac04080c9056a0b6451c42b5800e1cb406491170d9e01fa135c2a301660b0c00384a1056a032403f832f04d60aac69042c38546001c059826f01920354190850f0e723482151c72d000e170401380b70a6a16ec293911704660dcc1d5429f800e085c73983ea84e30aac011426b853e01fa000c0010483119465a4027846609c40038027048209aa013c027016208cc1358205010235aa150c6fd04ef32dc1558dd084e3009c104426f995a0aac6e2426b804e02c411982050e5a13fc0588027046621c4102426987122c9c1a48cac84af001c497807e84a32cc41bd89d2848305dc35b4205800e02cc41482ab1961035603f83bd06460aac6564027800e035418e80c1040a0ffc2e08539004e1abc355802f074a0c7c5164205848200649e540d587fe02dc0038233018209ac34086af0d56009c19580d513360d74134871a81ab02dc00380d504e623bc4874027800e14cc35180b70d02187410380c10466009a06ac61d01aa194c25e83a5040a22bc18f891a804f001c38d8383173e009c128887102ee0d7494c82571fce0b02128cd6b004e0204128426b8182001c16980190675095e0bb8d0506c21bd40384251878a286a0ddc1bb25a108ce1f180b083471a3415181a28403178c2f7833c83b70d4c19d41a788461544029863e834710cc0ed410da472068a080c1a70b3d03ce397814e80d30404172826a80931ac4477403b8ae613f2015d2390055008e0248003016625340248003183100060598d671ba60004024800305ce2532000c0010076384c3538dd304da383a000c00303f600040248003004610c44a683ed019a242c034839b098615cc0469115121101a601d8e130d52382a011c00303f9000607980690092000c0fe81fb129a0334000826d1ba500060248003121605ec213847907da02346308c85000238143a283fb0ef225740118e251b161f7410c8e4d11fa1b4c85840f3807603cc7094069809200ec709800300d203cc3248d1280d3374c01d8e1300d203ce3538e0e80d30124001806919fa07ec4a681d307be37ea034c0c51342012401d8e130006344c0fe81fb129a0fb4066876912161aa4705842f098e0b1c63089091b4e19ac03b8ed104e638ec19d40498076384c3548dd31c1603f465c403b9ba60a840248c611ba600ec0798cfd1ace000c08682e8807702cc01d800300d202cc1008003129908066e9805f040209d415042019ba60f7c6fd8d670092000c14083e7021b29dc10440699232033447d40499ba601241618dba809301240348da68093017c0178dd30006306c60e82730092252492a8573059e33f400e816910fd01a66e982c505ba37ec4478cfc807700ec124806918c209bc6e9406980be000c124802f251e01140498573183630746e98209003a05a443f8da704ae0efc707403d8afe426201dccfd059e374a012c427072d008636685ab2441000e001803d0042043448882768007000c702802518c21ac470786a91ba6384c01d8cfd021e359a01ec0031c0a00946308021009e33f401e86b11c1e1aa41388dd2807b0094010804f022d000e0128021021a000c01e8e0f281a045a001c00309f201a201ec6410042043401e8cfd23be1aca01ecfb3004b00940888d66804b00940108049021a1402012c021009204348ff40219b4e008463083771ba5008601082551ba500860018021007a109c0128e0500d33a3402f402581d600942158e0f0d62382a010c021197100f601e810d01d601a43a5879d0466383c01282510c5208047028d8b0c0600dc70a8c1f279108ce1df8dd2821b017c1a78e0f021a318417b82091ba6000c3208281046633f408b84f91d1a0b5417842338a3e135c28a82330d663c0c2738e16821b0bdc1048dd304e609e46d382c719fa147c08686b285ef374c17b8c6104e6369c1bbc2c719fa042c6b342f78432032410e87691ba6092400180eb07820bdc3c4874706ee0df41c38000878308643b5434f869e374a1dfc6a70592384a1bec427085a103470242f19c0a09c601d8e128467043c3ba805e8007017c025807d04660bc46e9800304e108ce11984bd25550dde1a78e0e868f2bc432c92131d0a4bfc0a18ec2846708cc2798c1b183a08249558a7905aa440c01b86b315e2402c2dd8182846701f40258233010e09c2119c02f09e608ca178c07d040e13cc02585c30d12086453e82f1068e383c22785bb1eee09c437d8f87222e053491a81a2868f01f41788dd30412170c279804b0c821acc1a38cfd058e48046d34347808a028c0748271107226e2178cdd31972) (q (ReplayFast.packedGroup 6 0x3ddc39840158002012c37f80010096017c2e0819f0a8e0054247848b0b3e082400086c90e610056000805f0b82151c0cf8037040e009c0258a7d013601f400a820903f2105404380a3068e3a2c7bb85bb1f0e05342eb82b7222e48d4165409b8002012c04d81fb02cd026e0008a7d00be17042a3819f006e081c013804b03763e2c5d3809b05fa3ddc287833508de193c7458ff905f6007c97f807b0476027c1708362837700041aa4027897a009c248805e804f12f4013916700be2cfc7544027897a077c53e804b004e14ca0d8c1b90035067e28280051d1502ae00f81bd051202aa0c2c0010de62892044c08900d905f612c806282f70c7c0b6c45900d9050612183d8826f023403641318432018a037cee3026e3e64037412b81961d546cd410983560f447884105849a018a06ac00102b10306939805e8173086414140b78d5e0c7a04fc0010eb6027a059c2a1004502c691b8f430c66185c038409f8de20dec0eb409d9d1a0c7a036cc0100d9020600083d280db00045a74067800207f2031c00100c6033455b406380022fb44f840578b6a018c83140499b9e31442158dcc808310b465b4033805e017a013c0010e161cc200dc0010e610066000830109a22d4200ac05f002a0822001c2ab0d62374402f84f91d1a3734001801b019a0064513401b8002000c15586b11ba2017c27c8e8d1b9a2d1400cc42d18a204440b3400380be11e423f800322f200ea00ac11d07aa102a004c0cd1862001e066804b1465000611980330001000e24182ab1b99000605b80b1040a1cbc013800900320204001801b07563d9c396800700ce0004115865309b61834254928b04b200e491b4001800600043978027001202dc058820500ce0064040801b07563d9c3968015000e17942f386170cc223ac12c8227144215ac1434003816e000439780190102009c16d872d00da1cb40008015000e0b4433c800280671cb423c80410001006602f8007068a0cec00c8342801307a4000c00700020d1419d83430032017a000c72f004e001c000872d046600cc31091170456002c00481ab0ac5002600080070066188411580090e5e009c119872d222e3d9c329850f010202c425e81f706be347483b89d9086e091412c865b0d622f42019c72f0466009c019801b1ecd00ce3978001010208cc01380b1000e12f4019809d29323c9c1d5918303ee14fc39981e08067085c3978007000212f4019822b0c3a01241f580b10c2e062c000872d115e10da024c001000e00cc115861d0bce1794396801b0412089c47540338066006c19f400184661cbc000403b8482382a000c0810442009c000870d0b3a006c1d582db063a0e4c396803b0162092400380570a1e1b9428681f702f6027c35186af0e66012407881411bf9027e058800707ba081404f80c10172371c0598d22818332841c88c7c817309bc6518d2101670d2489f409f800e0f7405982ab04de0e446404057810208840138207000204cc327801b0b1e165401d80b1067e07dc02ac18d26d2061431e403b8162001c0f681e5004e006c8c183ab0e6602c40f6802700021c34380801b0756020416d821f044207948c18207000e37ac1e390350a7e00ec260823f05022dec05881ed004e006c7b3872d0102079400383570d460a641fd820507e2030404f803f091209a201dc0b103da009c81a854f0a9a02040f282070442000409982db00761aac357863f04e60152024c049036200ea024c03b004e006c1d58081000e1cb43578f67016e0dcc000867111d600442ce87330e1a0b6c0248e29044e0fec829805592aa105c14540498076009c00d83ab0102001c35780010b3a1ccc1f282db01e2050467b82cf105100ee0408221004e081c000813300360eac003859d0e6619c44758341010208840138207000204cc32786b3097e001c00d83ab0ce223ac3808f6705b600ec2a6854f0c7e09cc02486fb00a9012604083e5040a001c013801b075600042ce873305b604ac011874104de0d24145403b810208840138207000204cc32786b307ca006c1d580070b3a1ccc7bd8f67043e40d401d804904e60a9201dc02700360eac00380010b3a1ccc81a84bf0102088410381330e02163c2ca83e505b601540fb84fd00764bfc31e936880ab1cb4003801500da027c05c82d126ba19e42bc400181020f9400d80271ef63d9c1d582db043e08843968207000e45841d78eaf033e165c2c881af037a042428c81050bea184c2f685f300020a04027805300aa04c435986f90aa2012401d806d017232c456184ec807700ec0fb4049a206127c57881f70bae103a000c275000e0204013801b075e06bc1d586131ece165c2c885f50be6081c396822107ca4584757821f037a042428c81051ef60b6c06a86b10cb2000424e840d00920d7c14c918300ae01b406280b9196213b41dc8b5b0b8d0126013808105b6087c396801b02fa0d5c1c48049002a05046584109861e01dc0fb410581020f94003802700360ebc1d58f670b2e16442fa85f30bda087c10381bd1d5e45847bd82db0e5a1be406a809f002a01dc0b685d7121e03948758955031a1ac42a880550501035618d84210d624ffc0ea810480371cb400d40c187d200fc128401b8102009c060820907520e9c003837f0606006c13280d5021206ec2bf859f0b76027c01f80b30cf2) (ReplayFast.packedGroup 6 0x2d92029c001166d0086016800909c61acc34d8035040e026c10e821b004212dc20182908043000404e8035005a002427186b30d3a081c04d805b0a120874099821b04321a6c395804b0b92166c23984ad0042083c05886e915fe22841ec83af02fe0c4c36080530aa2176c1b680f701e5014e0238053050102c60008207184a2bdc0e88e6102823dea04ec001013600b4920808b24460acc0fa409b800200b400484e30d661a7434d8035040e012c04d84190ade419422a90750c463a84038862706160f647bd409b805a002427186b3006a024404d81f120c5026e00080630716026c34e869b040e138c2e480c1294e089497780710b260c2c7bd83d902320eec2ed8aba8137138c08b409180120214104406180c20e7201ac02d09c6002402585c90d661cac34d869d041211ec14b8ec10a4a14ec2a084210832002c05385df0b3e4a5c9658c25006a138c27281e701e602444aa403580963a340048209041e138c042811703e2025410c8098805b138c01a802d013603cc04e827912a9027630b865b12ae18c425d409b805a00d430b84e3086a196c13c8116805b1a9c00084e3005a026c051809d0bbe418c29d903911d64f5c04280df1e0605ba04ec09b005a00d427185c9010a037c0e680dd03a602742cc857f1d82088c757819a813b185c8e784b50cb615040c1821881370024104402d8012138c27280350b920824107802d0181026600080c909c6012c09c8155070e0262016c00101a6035c103802d0c2e026c7f0865b246e18348e793d7044616642cd801d0612030c8f0409b8d16087c1bf857f035a0c6a01ac61709c6081c004804b1822193414d8659083215bc91186a7096a12ec23982091d8200d408580d705ae13740068313082205c475040358d4e138c20c84b500123044103829b24460824760808501be0c2c0a3402d84ea02c2004c6ab0011008600083b307620c441ec40098096138c004924100da027407684730b32164c2c3804b09c6002492080350e5617240ef88eb1026117c01080df023a045c0f885db005a46248558e9502763dea016c04b184a4c2401640218012034407685870b92164c0ef85991026138c3518021083e12ec04d828317c9026e271841f097616642c98109060602147bd811d0bb6026a068cc3f04fe018a04dc001083e074c1ec86f70a5e0d6431f402181da161c2e4859303be166440984730096138c0049241006a23ac0da86a3069a0c2c7bd80210bbe04ec08b80d12612048c04d413b800204ea010c5db05060082091c0010b0e138c2e485df024604ee0e9813b0dea0f62091c00103be083c920806d09c6012c08b84bb01e6021421081e71efe2744091824707e6093c13f8aac827700042c984af02b2074c2a8806307b20d6413f40ed89c60024920806d0096027435184e30972473c004815901d9026e0ef820f248201b4271809b027505661248ea3187d04ee64b8c69185a31546338c450c9219140ff409b83be083c920806d09c6310404d813b0c9219142178ddd197e364407c90008277138c920806d03be083c620809b1b26377c13080ed8506018a04dc42b085a378c6618d9501f2183c1fe403580da19a404e81de805b1cac0648155038900860c080628013026c01682af005e1a8c22f802109c6012c004803521de02448278421097500d602585b50ad200d42fb877c806b00040da84e31cea07d4725802f05f615a42da8f8d0576140c10c8ece801300b401781b50d46026c13d84e30096002473a85b50312062c6858ecb039251ec88b859b08e603b2004c001005a00bc0da86a30136117c13d802101e6138c02590ef0276086406486e902b203340048dd9006a28da0acc4e3036a00bc09d8219018104ee04980450275030600085cf01b500b60da86a30136117c01080f309c6012c2e481df041e00b473a8c0721de01147338ce91e06037c060857102d6418c91c858507b60d2c041824b00c50306036864b13a232940a7402d83be06d4351809b08be11a401085db0bb203040168e890422037a0a7c00116b1048e000806d099e26ec1bd8b1a8183138c060804518fe27fc733801d0522166475780de8183138c7c684bb097210847608091284a021204dc4e301821a8c39585db0bb206d4091809b226d048e0da84e30096172430e802f0812048c23083830cce304481c8e9f097217dc21081cd055a0daa060c4e30d46301c060861d04690306271802101e61cac0258e75055a03dc2308669013f1bf40f740218002138c02584e50d461cac010861d013e118432981230cce30448e984b90bf6042c1568bfb02b21c5440e409f80421a8c00084e509c6027c1ca8ea702b21dac085821925ca12ec21094a6813f000401784e30b92173c03e8ea702b2042c2ed92e50976152c2a08ac10432036a03ec00109ca0e52010c001036a1cac35184e50cee138c02581df041e19a404d845f00fa042c73a81590f9643bc489876d00da155c010407d83be083c0da872b09ca016427180c1086a12e42ed81f10bb201c4760809f1d1201f204fc00109c612e42cc84bb0a9601642e78baf0626036c85f807c813719a447585d10016005c5d74099800202644dd407d800227441ca80011bb228944e0815d0f89009e000814e802b000400a868d06a9005600080150b3a012c53c805f09d617043118037081e)))) (q (q (ReplayFast.packedGroup 6 0x8244d0800500321cac0a480770dfa01fc38f850f01660f3c015852b1ff2075a01ac01500be188401d8015806a14cc00a80358e462fec024809e802b000c00a840902721874017822b04e61c2c02481b50032184c05380348093000c00c8048810b30d45e680fb1915005600c8084800b0054355800480930f54042403d80923162002c0050032021400a4005802a187401e81930e5600f40028015036a04c400c87210e461a3427c83a508b20b8408b853920ea04e40548b470ad6167c0528366815304e40e681090ae63c7c1b5403d802a1abc05480150e4600f437e8bfa81eb072c08f403d802a1c840da813100321cac01e86d881531cac00c8131002a06d439081ef007a1abc36c403d8c3a10240c78c0d0272042430981a9006b187433480a90d46040200ac05f0076188407a801509f200d41d28117011608aa00ac72b007603d402f80150b42170489d401580be0f5401d801901ea1c7c287801504120dfc09881390dc241d40898117007a11dc2cf81cd021215cc146411389f203d602f8015026201b4746817f022603d40b2403b80760822089c4290225005600a92aa8263059c3a88019026232245e2865e8327022c329418f810e194a098c1390812000a08fc1cd039e047a059c3350af500ee00c86c90e51006639385bd0b7e02cc83a803b026200640368165085205fe65982711b9905966e88271196d006601d80b30e4e04c400180190b0e059c08584bf0116194c2f185e520561e8a098c0b301eb0f5400140198e4e16f42df80b320ea00ec25f85b9004e04c403681490e4a15cc00c83d50c2e115c20c80f50cb20bfc1f54019804e04c403684bf20ea05242b9845908aa023420c806307160062098c4d3099e0592059c72700bd00ee393803b0e4e1c9403f86b10165044e01d8111000504162e7801a81af07c401340c18182035c6e8410382620322050c57300d9020e13e81048057020c01540499bce10b46f040418dee040a001c17f0142008c0db8113031e01b402492ab00061ac40208cb28093063c03681130142008c0db803b009210ac1558cb2831f028402f8113038a05ec30b817f0412045c01e8659023a08a411582090a2a38ac0f5852d00d100f628f803c822705fc08984f90226028402f84bd02fe045c32c80348227028402f80151d19028608981df0142074452281d100da044c0e081ef016e063c216819283a302840e2c4f902fd070635680a0832730ac14e8c4e831f0f8465940a18d5605fc08b811303be18741c18b9f036a05ec01b85c1038a3a3483a82e10ad63b1c78f81d101423aac0e08193014a063a050c11303be18740e2817b20ea3a342b58383173e05fc08b82e11e3e3bf408e846101423a7c2da801a814302840e680e883a3162433281b90d95071600a817a822707140bf86af022507160bf85d10d5a045a0bfc02703a208240e280270e8223bc26c821302fd07160e9805f0412008c01381c50e8223bc358817f04ee084c26f81d482ff05fc01181c511de1ac4079825d04ed075e091816683ab01b474680b7085a03e465941d3804e074635788ee838b23bc0db86af004506ee275806c816f314405b8dd0836f31441558c2a82ff312c6ce80f91935052603381668227045c2e8803481e70a0403140df823203bc01340dd82261eac01340d784a63692060c26d04b6367205bc42d1b9902666e78dd10852373204ac6ab016d024e6318e07085a3842048c4f900d902160ef9167167e197a03ec02f1bd221fc2f181390459018651a80cd01d900b6069837b01ed00861b4934b0292007a004c0210012017a010c0210bb206dc01085d900fa00b403684e30b0e473c00480f30412037c0b38219044a018c32d864900c101f6010858b0b0e0024271807d096e15342ec81d904120464042407d805e138c0108587239e16d42dc82070012011403e82790d6600d4104869b043a086405191ef00e2037c374817f09ca228404e407d805e00b404a80931d4e01f2016c04b004216d483a858709c610642b7947b0d4e1152010c02d0012138c35980c10042002404880dd0412012c0108bd50d3a1a6c06080990b9247bc0dd80de81830264010802d0012012c2e480d723861a6c34e8bd50412083c8f780c10377081c1128223037a0a520dbc4e5035f03540b84099804200b400484e3006b0d943594021813203cc010802d0012138c3598035040e1724104895506fe18042bf83a3005e1534210811f010902660db8021005a002427186b30d3600d4103804b0412045c08c820f11d615fc043808b0bb606bc1488e8d0532088404c41b7804200b400484e30d6606dc34d800909c6082408b81190c0223ac0f88419144106de010802d0012138c359869b01e608244aa860111d610641984021806a0084a128f7f0306008427280090432037c1044001800247ea0d6c001036d01a60008068831f00040c7419d800210020cdc00103ad01e60008078831700040ce4189800237620c1c0010fb1036e00080da82cb00040b2418180020aa20b8c001072905be0008ae882bb000453f4159800216c20aac00110e5051e0008830828300045ec413b800234fa09cc0010a8d048e00081fa821300040fc40f780022c82076c00116bd034e00089c081a3000451240c38002230a058c00107ad027600083d881370004580405b8002) (ReplayFast.packedGroup 6 0x42c9f4802f00e6037c11880190227050c0b48196822344ac5ed410f8216043c08986b10221044e441810a82232f4c072410f84922474085c10b1a9d043601083f4821709b46b2410981221a4c01d4101812205b207dc4cd1ac503be30f809a81d703ac6a340e381d6038a074c0eb0245019e0758066804f047401340e78232009a072c11b004d0246048802680f301e401340898112009a06dc4f3004d0366273802681ab043c01340d389f6009a067c111004d03360f58026818f036401340c383c6009a05ec10b004d01f6139807c816b080485540b38d760ca2055c28f055d02a60028304814f001438e40a5800a169204fc0050865026e213840e80db1174036408f89be01b2046c44900d9022e1fd806c810f10ec036407b8cb201b203cc08b00d901d6229806c80e711440364057888a01b2029c1b500e1014662d80d2807f317407b40399c7a014a01ad0d1080900b6002801a804300fc0b88051019a016c028801b000a169c02b802d034200fc01080cd0fea1f743ef8e4d0d0e00d401385f1027600e40628073013639dc0e18f8f00da404462684cd008604b43638219067e018c1818649035a47041584073806a009c3fa87dd1c9a3b8c06680c30b4e015c016803f00420c747ca8f8f0b7a15b403781ad0162014c791832d025a42541fb406f81c2001438588d102c608f403840398fea1f6c07380cd0072015a01ac7f50fb6039c02b80cd018e10e401a405780a203340b7802700ae0b7c0694057814a0146004802d805a018201fc02d00c20024039402d805a03340c2803f076e01ba01fc051004e032c01684a3004201d401f812319a6015c66882ed057e0b140318ccf199a08e4777403f80ea014401380cb005a008401f8f7f033a33da03ac02d019a0144251818501c901be0288027005a0334046815c80af032c66b8cd3059a3342028c05700a2041202bc02d0149014601680cd030a016c0b8855f019e05bc95f87db01ce00e686a8035904200d4029402d805a1cac0c484790b9e008406682d9019200e40368051004e02d403c8fc501a63e3c2b88fc1029a16d42fb870f0229014601c806d09f6014406280cf02e207ac08c4051805a1cac0c480cd0afa1ef43e08e4d0eee19ec7c794c31e9605c480f80d2807300b439581890b9e0b6406485c909460084066856f00ae030c03d817103423a9c06a80d30bb2129c3b880e700de3d7c7c78505007245c49e280530c4e01d40438051083603a40de80bc810f23641c7806280eb0c0c03a817902e60ed42cc80aa80eb189c18185051fd204cc007862d1e2a01d420e835b245d01ee066802128ee530c0298f8f1e9a531c0694057805a13d401380b5098a32d2016c0cd0096053a010c087009603340a78087009600b42b8808f03ce1cac0ac807b004205ac01380cd016a015c7c780a7013e1ef2053c4c50e56062406585c91b364bcc036841309ea2e8c2a886cd258a331a04fc4c5016a118c3da8e41090e0fc433b83f300da13d443440578b9e033402b80da811f05c4016807b0946021c01080e5013a009c02580cd011e0f2478d87730f7e053c06584c51b363404035c4f500d900862b885cf09f607c42ef85890b160b6406481af03e215c40b5806b027a3c24605810d0041021e04f8086814b033402d409f819a023c02d848100f5023e06680f6811b412402d407b80f601b4030802d019a03dc85d837900c5021e039817080f701ec004806080ff021c013407b80e6033402d80f702e215747a74079816a04aa016c0cd005901ce0668184809b13a40364035819a0edc00285cf006a0be41e480f6806b032401a836f01ed00d6064803501a22bec7c74035819203442af81bf030e04b40a3838500c500c600281b900e61ca200ace8d002a00c432c8a9c806300dc31191650062001414240319d1a005410387090e0e0a6a00ac20720ea3a342b58015006a1c8c0188ec705263acc1044031802a00d454e82810e3e1c8c83a86e1040e00dc746856b0062067c21d804d0d524a8411c8237052601e42a88fdf0b1a19d427c8213004e1e1c3d5407982e605dc03c801c809b0a0431d829305021c8c3958c1109f2019c06e8213041100d61038623006e459400a803500561ca40dc863b050205f201ad075006e188c8b28e8d0062067c00a800504f600d2024c9550077045c0134035941a081c394858f0372106c75e812108363af42b58ec7006a177406e804d003900d62b58ec709f21aa40d38067003900c600a8037033e41d4746862322ca00c401d8a0d0ad6081c0cc81c90a9205a400f803504110076104801d01b900ee3918a0c806341d473b80370c4645941fb8e8d0cb200c483a8e571cee00dc311916507ee00dc3119165033e081c002827b0e52163c02a81b8806341d473b80370c4645941fb8e8d0ad6058483a8207002a052c00280dd014609ec104401580620054019862320ea3a348b28e77011a0fda01ac71f079d00ce015805e802b00ac00a805e8057001413d4015800a09ec74680150116018c00cc38f0716034a00ace8d087e00c4311916523a241d40cf91b9002a2a7403d86e1004e082439580c900ce0e041c380ef033633a200ac56b040e00143948a0d0b1e06e400a8151024252cc31a86b2802b086404786f70305001600a805f000600d4019822f027208ac1ea816506fe)) (q (ReplayFast.packedGroup 6 0x86402f804b864e1abc01d402f8c920096080800f00cd006e01786a900750036025801b000a003404f802480330e4c00c40678726042201cc06f007101761c9929a80030e4c000405b87260772026c1a5007101261c9815e80630e4c0184045827e00e201ac39327ad00be1c991ee805b0e4c2994013872602c2006c4d900260034022802d23ee013423386a900be011c0428cd119ae018c1398d42802713640068045002a00b40dd84671c02017c1048085002600bca1d81d902ea03aa006c045002a119c8398e01005a012c07485cd00ce082402f8141001a16fc73b8049043242a41d6803500d1012600683390149011600180f9040e012402286af0411011601680f907aa012c074806702d6016c249808f0cd2187435283710089016e01680f90096019c26c801301d205ac0c8837f00fa1aa415240458afe173410a82e3206e06ac399804480931abc0b3402d81b6012c016804880af02646588df91bee013c6fa404988ce0096012849a808b17341d19034806f003c0ef4025801e017a00ac00f01f1004e051804501c5003e02480250092004c0248ea10c4600dc3f7807b20ea003c2da80491d42188c01b87ef026e00540c480c9014201ac831806d01ae41dc36780411cae3832007c04901920e040248015031203247508623006e1fbc09b80a1040e016c8a0836f007203dc9838e571142003c03d8280801f08dc11c81bd001e02b41a981b2802b003400a404984320172020c0090082001c26280608083053c26280ec8033020405881770b3a19c49eb801903b203c406640198ce24f5c024858f0b121654058817705c6006402e812f0082015a02ec063071603f200cc58f0b1216742ca83ad0ce24f5c058817703b2005c171820b0b323afc5b483a102b6020c112802b0732086435985ff00c6288c00c40418b1e16540da86a300be09cc95680410361015e359802b0035008e0118c7519f2015632e810c804300846e14029804200a2029c0212639013e0108604809b008423840318042055200fc021146d00760108a3a8027012c00d800d803a00343278012801b0034053809f0406037c00e8d390a2e101c237858d0b2606d410486b31c5a18d431b83cb0aa202d4121809d1ef5007600685bf013e06d400e80a926e23e2c0188709015e188c153401d801a027c0da801d014e080c236829301de00dc02f401d803a01ec009401d8b7e003404f86b3003a429434f401d801a16fc04f9157011640fa009c00d013e029c750805e801b0084252805d01b6013c009809f000a16fc00e849f08d6166c2c690a9043618840068025036a01dc00f9235028a34e437584410d721ee2012c0211ad9004e0dd80210316001400e8057013e16fc24f846d08d6166c2c690a90436004c0278621001a00943588085009a063491a82670909013601080e902d6062c0da804d00aa0a4c0298157017d0136010804c80af02cc012c5dd0109007601080050436004c02786210316003404f81b50916009400e809b0a2e012c0108057263a008400282730436004c03b8087041a1212043c5bf01d2173407a919480af0084059804da60e121200ec04d00ae022c043808d0166007407485cd02d602ec2a8401da12e06540b4801c804b013c01281ba814302842b6809a817f1ae42128550809f06ec02780630c92008406d86b11ba20bd4068404f8096013c0dd40b380ce0212027c0db0042062c7c5858f0b2a027c3d79371016600342df8005009e0c941d683510879013e04f80df036a02a42df8005017e08740528031013603cc00886b10d52038479585231b7a019c075804e81c300840c587f901c21212079c5bf013e02cc7c5858f0b2a1ebc9b883ac801b00340dd40b5836a049c1218316802716fc04f8593033e127a006c013001a04a473f83a70167027c1044013801a004c38587090165004e006804b013e02d4245802501e61b9c2038e6b0b9a036c074805f04123a8408593df1cfe051c00980fe821700842e6839f08e247dc0c08bb081e7003430f90f2816b03cc354800d013e02d4739805e816b1af42df809f000a06d436e8521079a3b34092833702a202d41e1800f252103fe075808481e7008400686bd01e61bac0c5856d263903ce006862100bb027c02f400d8b7e027c0da80a926e23e2c18c83150e12003402e80f3006214ec35886a920ae08b4153405d837616fc04f805d1e5606d4054937106320034079809b014903f601080d081e7005c0798623014903ce7c5870926e20a5c0d140b9826e02e203ac07f00e9037e2c39068811f18743294073810a01cc023806301b6024435786b100be059c675821d04361fba042c04700e6013c35880f2809f01cc35780dd009e011c03180df04ea30dc039820902ce028c10e821b01c6136404787ef010a33aa07cc6af00bd037e02f86af00e5021607c8c8c80e7358c042807301fe009a063c0c701c901d60318047821e011c08586a70579011e085804700ea1ac4042cc29186a009c07e8c3880eb011c085810f00ea350464380f90d62009a03ac255008e042c3588073810a009a023c047021e092a023c10f00e6011c5dd8253178101ce124810b27d200bc30b807517b617b435880df008a08c4051868f24720a5a023c10b005e4fa430b813900e6011c08982310d62037a023c10b04921a3c023811080e7) (q (ReplayFast.packedGroup 5 0xbbc395804103120184065800502e247dc3b385dd19dd00160068001001201840658041000e0bbc0028d9b0f821d647ce810700a201640f38072800b0034000804100d6358c0f38c5e80070034000838d07020e2c0648063001604ec02884d1276e1f743f387b51c9a3bec3d280050432000c021801f029a5284026400b8002002c9db87e70f4a0004804803e8017003409d4005800200142bb8188800701ec05c400180060074006800b018a03f400080d3001239d409d8061003e009c02c87ad0112317a005c0030002007406980e68007003409d80010016036400180e5008e358c03184cd00f1000e00580d90006168c07e8001018a17840b88d63099a004403280508007000400580d901f60094001400b80c203f462f8001001e0314005809100230224013400f800201d406e400b860e15f2001c00101b2031a000c0fd001a317c06180030abe000400581b500c204ec2d183750ba600fc3ee8e4d0716018c08280050072007c022876a801700340b881c70275000e01080fc80030004001805f005a077a001c0010006033c05e83d50016082435182c0801700b409a86b2800303f400083810716040a000c0010d56017a000c00d001e004c02f81df00ba002c22f80110bde00043f7807910ea018a000c013019e0044007800101050046007801300be077c02e8017006606d400d834d161e032452490ab0649000602f81df00ba00442f78509048e2e9403f8079000200c402b4001802e002c00c8ebf0002076c1e783430a36054a009c015001f008c007817b002600960448c5f01f9004e01280c9019e003c01880570026030c0294025840e006c10c85ef00c637a40604023801e033c04880d50d5e1aa40498023059e02da00ac025002a024404a805e804b05ec007802908d2009401a803a8053016c3594025806e05ea00dc01b041219dc01580fd03121c0c6aa8021803a035c62f401b8092006c33780710c72020c10c80c100c5006e006801b017a033c02486b300560174055800b012e009418e8029005e181c0108ca3059e31d2017cd7b001a0b3c16482cd19c6337c6378cdb1d7e013c19d83431cae3382014c049063a00a4017826d1afd00be1318607004232aa014c00d00c601e43f78d8d0c0e00a466084291989009618e802500f2018c01e802f1bce097c6cb403d99ca097c678402f859e3742012c00d0fde00946e882cf1c2100966728d0718f2183c010401b8036012c006802f004a012434886b30fde035402f821900c600343598055007a386470d8ccb05d6019a02ac0691bca32a402a8dde80d3003416782eb1a0e31e468680678906053a017c02f00c6) (ReplayFast.packedGroup 0 0xfd0006007400680090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32873 : (runProg 6 (evenMask 217) (s32873,get4 s32873 0) p32873).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h60 h63 h64 h70 h78 h87 h88 h94 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s32873 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3835,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5091 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1771,(R Z6482 u88 88),Z1771,Z1771⟩,⟨(R u49 Z2523 49),(R (R Z7776 u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z180,(R (R Z4310 u63 63) u127 127),Z180,Z180⟩,⟨(R (R Z1040 u88 88) u92 92),Z5278,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1961,(R (R (R Z6908 u30 30) u70 70) u94 94),Z1961,Z1961⟩,(R u120 Z2763 120)⟩,⟨⟨(R Z374 u16 16),(R Z4757 u78 78),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1278,(R (R Z5616 u63 63) u127 127),Z1278,Z1278⟩,⟨(R u45 (R u43 Z2113 43) 45),Z7146,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,Z3105⟩,⟨⟨(R u28 Z579 28),Z4922,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u60 (R u28 Z1426 28) 60),(R (R Z5862 u63 63) u127 127),(R u60 (R u28 Z1426 28) 60),(R u60 (R u28 Z1426 28) 60)⟩,⟨(R u45 Z2312 45),(R Z7432 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3984,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z924,(R Z5151 u78 78),Z924,Z924⟩,⟨(R u107 Z1828 107),(R (R Z6592 u30 30) u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2557 113)⟩,⟨⟨(R u65 Z231 65),Z4476,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1101,Z5361,Z1101,Z1101⟩,⟨(R Z1995 u70 70),(R (R Z6971 u70 70) u88 88),(R Z1995 u70 70),(R Z1995 u70 70)⟩,(R u120 Z2867 120)⟩,⟨⟨(R u65 Z434 65),(R (R Z4798 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 Z1310 28),(R (R Z5671 u63 63) u127 127),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨Z2203,(R (R (R Z7229 u30 30) u88 88) u94 94),Z2203,Z2203⟩,(R u128 Z3186 128)⟩,⟨⟨(R u45 Z622 45),Z4981,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1504,(R Z6072 u70 70),Z1504,Z1504⟩,⟨(R u45 Z2330 45),(R Z7508 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4091,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z984 u87 87),Z5197,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1870,(R Z6781 u88 88),Z1870,Z1870⟩,Z2628⟩,⟨⟨Z272,(R (R Z4585 u63 63) u127 127),Z272,Z272⟩,⟨(R u23 Z1151 23),(R (R Z5402 u63 63) u127 127),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2050,(R Z7019 u70 70),Z2050,Z2050⟩,(R u113 Z2934 113)⟩,⟨⟨Z483,Z4851,Z483,Z483⟩,⟨(R Z1357 u92 92),(R (R Z5746 u63 63) u127 127),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2232 107),(R (R Z7308 u16 16) u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3340⟩,⟨⟨(R Z746 u16 16),(R (R Z5020 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u23 Z1580 23),(R (R Z6246 u16 16) u88 88),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R Z2381 u78 78),Z7610,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3688⟩⟩,⟨⟨⟨Z160,(R (R (R Z4188 u63 63) u78 78) u127 127),Z160,Z160⟩,⟨Z1001,(R (R Z5246 u63 63) u127 127),Z1001,Z1001⟩,⟨Z1890,(R (R Z6852 u30 30) u94 94),Z1890,Z1890⟩,(R u49 Z2700 49)⟩,⟨⟨Z348,(R (R Z4689 u63 63) u127 127),Z348,Z348⟩,⟨(R u23 Z1172 23),(R (R Z5502 u63 63) u127 127),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2082,Z7075,Z2082,Z2082⟩,Z2991⟩,⟨⟨(R u43 Z525 43),(R (R Z4897 u63 63) u127 127),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1409 u92 92),Z5777,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2249 43),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3434⟩,⟨⟨Z776,(R Z5064 u78 78),Z776,Z776⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z6366 u30 30) u94 94),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2505 49),(R Z7670 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5126 u63 63) u78 78) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1778,(R (R Z6570 u30 30) u94 94),Z1778,Z1778⟩,⟨(R u49 Z2527 49),(R (R Z7782 u30 30) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z185,Z4348,Z185,Z185⟩,⟨Z1076,Z5301,Z1076,Z1076⟩,⟨Z1968,(R (R Z6919 u16 16) u70 70),Z1968,Z1968⟩,(R u120 Z2772 120)⟩,⟨⟨(R Z379 u16 16),(R Z4761 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1286,(R (R Z5631 u63 63) u127 127),Z1286,Z1286⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7160,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u109 Z3139 109)⟩,⟨⟨Z596,(R (R Z4936 u63 63) u127 127),Z596,Z596⟩,⟨(R u28 Z1430 28),(R (R Z5994 u30 30) u94 94),(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u109 Z2316 109),(R (R Z7456 u30 30) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4020,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z931,(R Z5159 u78 78),Z931,Z931⟩,⟨Z1849,(R (R Z6715 u16 16) u70 70),Z1849,Z1849⟩,(R u49 Z2579 49)⟩,⟨⟨(R u65 Z239 65),(R (R Z4511 u63 63) u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1108,(R (R Z5372 u63 63) u127 127),Z1108,Z1108⟩,⟨Z2020,(R (R Z6977 u70 70) u88 88),Z2020,Z2020⟩,(R u128 (R u120 Z2874 120) 128)⟩,⟨⟨(R u65 Z449 65),Z4808,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1317,Z5685,Z1317,Z1317⟩,⟨(R u43 Z2212 43),Z7242,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u109 Z659 109),Z4992,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1510,(R Z6124 u88 88),Z1510,Z1510⟩,⟨(R u45 Z2334 45),Z7552,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4117 u63 63) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z989,Z5203,Z989,Z989⟩,⟨Z1876,(R Z6794 u88 88),Z1876,Z1876⟩,(R u60 Z2648 60)⟩,⟨⟨Z309,Z4592,Z309,Z309⟩,⟨(R u23 Z1155 23),(R (R Z5417 u63 63) u127 127),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2056,(R Z7027 u70 70),Z2056,Z2056⟩,(R u60 Z2949 60)⟩,⟨⟨Z499,Z4861,Z499,Z499⟩,⟨(R u28 Z1361 28),Z5755,(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨(R u107 Z2237 107),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3357⟩,⟨⟨Z750,Z5031,Z750,Z750⟩,⟨(R u23 Z1589 23),(R Z6284 u16 16),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7641 u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3712⟩⟩,⟨⟨⟨Z164,Z4232,Z164,Z164⟩,⟨Z1005,Z5258,Z1005,Z1005⟩,⟨Z1913,Z6864,Z1913,Z1913⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z352 u87 87),Z4704,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1204 23),Z5593,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2086,Z7091,Z2086,Z2086⟩,(R Z2995 u124 124)⟩,⟨⟨(R u107 Z542 107),(R Z4906 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u28 Z1414 28),(R (R Z5795 u63 63) u127 127),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u107 Z2269 107),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3455⟩,⟨⟨Z811,(R Z5071 u78 78),Z811,Z811⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6384,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2509 113),(R Z7682 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z904,(R Z5133 u78 78),Z904,Z904⟩,⟨Z1782,(R (R Z6577 u30 30) u94 94),Z1782,Z1782⟩,⟨(R u113 Z2549 113),(R (R Z7788 u30 30) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z189,Z4422,Z189,Z189⟩,⟨(R Z1090 u87 87),(R (R Z5326 u63 63) u127 127),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1981,(R (R Z6928 u16 16) u70 70),Z1981,Z1981⟩,(R u120 Z2776 120)⟩,⟨⟨Z397,Z4768,Z397,Z397⟩,⟨Z1293,(R (R Z5646 u63 63) u127 127),Z1293,Z1293⟩,⟨Z2176,(R (R (R Z7179 u16 16) u30 30) u94 94),Z2176,Z2176⟩,(R Z3153 u127 127)⟩,⟨⟨Z609,Z4944,Z609,Z609⟩,⟨(R u28 Z1434 28),Z6018,(R u28 Z1434 28),(R u28 Z1434 28)⟩,⟨(R u109 Z2321 109),Z7468,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4046 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z936,(R Z5170 u78 78),Z936,Z936⟩,⟨Z1858,(R (R Z6739 u30 30) u94 94),Z1858,Z1858⟩,(R u113 Z2604 113)⟩,⟨⟨Z258,(R (R Z4552 u63 63) u127 127),Z258,Z258⟩,⟨(R (R (R Z1142 u70 70) u88 88) u94 94),Z5376,(R (R (R Z1142 u70 70) u88 88) u94 94),(R (R (R Z1142 u70 70) u88 88) u94 94)⟩,⟨Z2038,(R (R (R Z7001 u30 30) u70 70) u94 94),Z2038,Z2038⟩,(R u128 (R u120 Z2883 120) 128)⟩,⟨⟨Z466,Z4833,Z466,Z466⟩,⟨Z1327,Z5700,Z1327,Z1327⟩,⟨(R u43 Z2223 43),(R (R Z7261 u30 30) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨(R Z665 u78 78),Z5004,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1516 u94 94),Z6140,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2338 45),Z7586,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4124 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z993,Z5211,Z993,Z993⟩,⟨Z1882,(R (R (R Z6820 u30 30) u88 88) u94 94),Z1882,Z1882⟩,Z2664⟩,⟨⟨Z328,Z4644,Z328,Z328⟩,⟨(R u23 Z1159 23),(R (R Z5463 u63 63) u127 127),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2064,(R (R Z7056 u16 16) u88 88),Z2064,Z2064⟩,(R u60 Z2960 60)⟩,⟨⟨(R Z506 u78 78),(R (R Z4875 u63 63) u127 127),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1386,Z5761,Z1386,Z1386⟩,⟨(R u107 Z2241 107),(R (R Z7336 u16 16) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3378⟩,⟨⟨Z755,(R (R Z5046 u63 63) u127 127),Z755,Z755⟩,⟨Z1610,(R (R Z6316 u30 30) u94 94),Z1610,Z1610⟩,⟨(R Z2457 u16 16),(R (R (R Z7655 u30 30) u88 88) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3733⟩⟩,⟨⟨⟨Z172,(R (R Z4250 u63 63) u127 127),Z172,Z172⟩,⟨(R u28 Z1009 28),Z5266,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u109 Z1930 109),(R Z6887 u70 70),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2725 113)⟩,⟨⟨Z357,(R (R Z4732 u63 63) u127 127),Z357,Z357⟩,⟨Z1213,Z5602,Z1213,Z1213⟩,⟨Z2090,(R Z7113 u88 88),Z2090,Z2090⟩,Z2999⟩,⟨⟨(R u107 Z551 107),(R Z4912 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u28 Z1418 28),(R (R Z5827 u63 63) u127 127),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u107 Z2275 107),(R Z7386 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3462⟩,⟨⟨Z821,(R Z5078 u78 78),Z821,Z821⟩,⟨Z1731,(R (R Z6416 u30 30) u94 94),Z1731,Z1731⟩,⟨(R u113 Z2513 113),(R (R Z7701 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3879,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z920,(R Z5141 u78 78),Z920,Z920⟩,⟨(R u107 Z1815 107),(R (R Z6585 u30 30) u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2553 113),Z7824,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4466 u63 63) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1095,Z5350,Z1095,Z1095⟩,⟨(R Z1991 u70 70),(R Z6944 u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,Z2787⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4789,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1305,(R (R Z5662 u63 63) u127 127),Z1305,Z1305⟩,⟨Z2199,Z7216,Z2199,Z2199⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R Z615 u92 92),Z4953,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1489 u30 30),(R Z6046 u70 70),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2325 109),Z7484,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3595⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4070,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z971,(R Z5185 u78 78),Z971,Z971⟩,⟨Z1863,(R Z6773 u16 16),Z1863,Z1863⟩,(R u113 Z2614 113)⟩,⟨⟨Z267,Z4562,Z267,Z267⟩,⟨(R (R Z1146 u70 70) u94 94),Z5382,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2046,(R (R (R Z7005 u30 30) u70 70) u94 94),Z2046,Z2046⟩,(R u113 Z2921 113)⟩,⟨⟨Z475,Z4839,Z475,Z475⟩,⟨Z1353,(R (R Z5724 u63 63) u127 127),Z1353,Z1353⟩,⟨(R u107 Z2227 107),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3325⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5012,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u23 Z1574 23),(R Z6236 u16 16),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u109 Z2358 109),(R (R Z7600 u30 30) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3677⟩⟩,⟨⟨⟨Z141,(R Z4160 u78 78),Z141,Z141⟩,⟨(R u28 Z997 28),Z5237,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1886,(R Z6826 u88 88),Z1886,Z1886⟩,(R u120 Z2673 120)⟩,⟨⟨Z335,(R (R Z4648 u63 63) u127 127),Z335,Z335⟩,⟨(R u23 Z1164 23),(R (R Z5487 u63 63) u127 127),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u120 Z2078 120),(R Z7066 u16 16),(R u120 Z2078 120),(R u120 Z2078 120)⟩,Z2979⟩,⟨⟨(R Z511 u78 78),Z4887,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1403,(R (R Z5767 u63 63) u127 127),Z1403,Z1403⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z7340 u16 16) u88 88),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3399⟩,⟨⟨Z772,(R Z5057 u78 78),Z772,Z772⟩,⟨(R (R Z1623 u87 87) u127 127),Z6334,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u128 Z2477 128),(R Z7661 u88 88),(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3756⟩⟩,⟨⟨⟨Z176,Z4276,Z176,Z176⟩,⟨Z1031,Z5270,Z1031,Z1031⟩,⟨Z1943,(R Z6896 u70 70),Z1943,Z1943⟩,Z2754⟩,⟨⟨Z365,(R Z4751 u78 78),Z365,Z365⟩,⟨Z1254,Z5610,Z1254,Z1254⟩,⟨(R u120 Z2094 120),(R (R Z7138 u30 30) u94 94),(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u107 Z558 107),(R Z4916 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u60 (R u28 Z1422 28) 60),(R (R Z5842 u63 63) u127 127),(R u60 (R u28 Z1422 28) 60),(R u60 (R u28 Z1422 28) 60)⟩,⟨(R u45 Z2301 45),(R (R Z7414 u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3489⟩,⟨⟨(R Z826 u78 78),(R Z5086 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1756,(R (R (R Z6458 u30 30) u88 88) u94 94),Z1756,Z1756⟩,⟨(R u113 Z2518 113),(R (R Z7771 u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5101 u63 63) u78 78) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1772,(R Z6484 u88 88),Z1772,Z1772⟩,⟨(R u49 Z2524 49),(R (R Z7777 u30 30) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z181,(R (R Z4312 u63 63) u127 127),Z181,Z181⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5284 u63 63) u127 127),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1962,(R Z6915 u70 70),Z1962,Z1962⟩,(R u120 Z2764 120)⟩,⟨⟨(R Z375 u16 16),(R Z4758 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1281,Z5623,Z1281,Z1281⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7150,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z587 u16 16),Z4924,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u28 Z1427 28),(R (R Z5868 u63 63) u127 127),(R u28 Z1427 28),(R u28 Z1427 28)⟩,⟨(R u109 Z2313 109),(R (R Z7435 u30 30) u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4010,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,(R Z5155 u78 78),Z926,Z926⟩,⟨(R u107 Z1830 107),(R (R Z6594 u30 30) u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2558 113)⟩,⟨⟨(R u65 Z232 65),Z4508,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1102,(R (R Z5362 u63 63) u127 127),Z1102,Z1102⟩,⟨Z1996,(R (R (R (R Z6973 u30 30) u70 70) u88 88) u94 94),Z1996,Z1996⟩,(R u128 (R u120 Z2868 120) 128)⟩,⟨⟨(R u65 Z437 65),Z4801,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u28 Z1311 28),Z5678,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z2204,(R Z7234 u88 88),Z2204,Z2204⟩,(R u128 Z3195 128)⟩,⟨⟨(R u45 Z628 45),Z4985,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1506,(R Z6078 u70 70),Z1506,Z1506⟩,⟨(R u45 Z2331 45),(R (R Z7533 u30 30) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3618⟩⟩,⟨⟨⟨Z113,Z4092,Z113,Z113⟩,⟨(R Z985 u87 87),Z5200,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1873,(R (R Z6784 u30 30) u94 94),Z1873,Z1873⟩,(R u60 Z2636 60)⟩,⟨⟨Z273,(R (R Z4586 u63 63) u127 127),Z273,Z273⟩,⟨(R u23 Z1152 23),Z5403,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2051,(R Z7022 u70 70),Z2051,Z2051⟩,(R u113 Z2937 113)⟩,⟨⟨Z488,(R (R Z4858 u63 63) u127 127),Z488,Z488⟩,⟨(R Z1358 u94 94),(R (R Z5752 u63 63) u127 127),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2233 107),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3351⟩,⟨⟨(R Z747 u16 16),Z5022,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u23 Z1583 23),(R (R Z6248 u16 16) u88 88),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7630,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3707⟩⟩,⟨⟨⟨Z161,Z4216,Z161,Z161⟩,⟨Z1002,Z5253,Z1002,Z1002⟩,⟨(R u45 Z1892 45),(R (R Z6853 u30 30) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z349 u87 87),(R (R Z4690 u63 63) u127 127),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1173 23),(R (R Z5508 u63 63) u127 127),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u120 Z2083 120),Z7076,(R u120 Z2083 120),(R u120 Z2083 120)⟩,Z2992⟩,⟨⟨(R u43 Z530 43),(R (R Z4903 u63 63) u127 127),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1410 u92 92),(R (R Z5778 u63 63) u127 127),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R (R Z7364 u16 16) u30 30) u94 94),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3451⟩,⟨⟨Z808,(R Z5066 u78 78),Z808,Z808⟩,⟨(R u128 Z1661 128),(R (R Z6368 u30 30) u94 94),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u113 Z2506 113),(R Z7673 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5128 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1779,(R (R Z6572 u30 30) u94 94),Z1779,Z1779⟩,⟨(R u49 Z2528 49),(R (R Z7783 u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z186,Z4352,Z186,Z186⟩,⟨Z1077,(R (R Z5302 u63 63) u127 127),Z1077,Z1077⟩,⟨Z1970,(R (R (R Z6920 u16 16) u70 70) u88 88),Z1970,Z1970⟩,(R u120 Z2773 120)⟩,⟨⟨Z384,(R Z4763 u78 78),Z384,Z384⟩,⟨Z1287,Z5636,Z1287,Z1287⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7161,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u109 Z3141 109)⟩,⟨⟨Z602,Z4939,Z602,Z602⟩,⟨(R u60 (R u28 Z1431 28) 60),(R (R Z5996 u30 30) u94 94),(R u60 (R u28 Z1431 28) 60),(R u60 (R u28 Z1431 28) 60)⟩,⟨(R u109 Z2317 109),(R (R Z7457 u30 30) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4032,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z932,(R Z5163 u78 78),Z932,Z932⟩,⟨Z1850,(R (R (R Z6722 u30 30) u70 70) u94 94),Z1850,Z1850⟩,(R u49 Z2587 49)⟩,⟨⟨(R Z244 u70 70),(R (R Z4512 u63 63) u127 127),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1111,Z5373,Z1111,Z1111⟩,⟨Z2021,(R (R Z6979 u70 70) u88 88),Z2021,Z2021⟩,(R u128 (R u120 Z2877 120) 128)⟩,⟨⟨Z455,(R (R Z4812 u63 63) u127 127),Z455,Z455⟩,⟨(R u28 Z1321 28),(R (R Z5686 u63 63) u127 127),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u43 Z2214 43),(R (R Z7257 u30 30) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨(R u109 Z660 109),Z4997,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1513 u94 94),(R (R Z6134 u30 30) u94 94),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2335 45),Z7561,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4118 u63 63) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z990,(R (R Z5207 u63 63) u127 127),Z990,Z990⟩,⟨Z1877,(R (R Z6797 u30 30) u94 94),Z1877,Z1877⟩,(R Z2651 u56 56)⟩,⟨⟨(R u23 Z310 23),(R (R Z4620 u63 63) u127 127),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1156 23),(R (R Z5442 u63 63) u127 127),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2058,(R Z7028 u70 70),Z2058,Z2058⟩,(R u60 Z2957 60)⟩,⟨⟨Z500,Z4866,Z500,Z500⟩,⟨(R u28 Z1362 28),Z5756,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u107 Z2238 107),(R Z7328 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3359⟩,⟨⟨Z751,(R (R Z5035 u63 63) u127 127),Z751,Z751⟩,⟨Z1599,Z6296,Z1599,Z1599⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7652 u30 30) u88 88) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3713⟩⟩,⟨⟨⟨Z165,Z4236,Z165,Z165⟩,⟨(R u28 Z1006 28),Z5259,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R u109 Z1918 109),Z6869,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2718 113)⟩,⟨⟨Z353,(R (R Z4706 u63 63) u127 127),Z353,Z353⟩,⟨(R u23 Z1206 23),Z5596,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u120 Z2087 120),(R (R Z7098 u30 30) u94 94),(R u120 Z2087 120),(R u120 Z2087 120)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u107 Z545 107),(R Z4908 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u28 Z1415 28),(R (R Z5806 u63 63) u127 127),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u107 Z2270 107),(R Z7377 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3456⟩,⟨⟨Z812,(R (R (R Z5072 u63 63) u78 78) u127 127),Z812,Z812⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6401 u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2510 113),(R Z7685 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z905,(R Z5136 u78 78),Z905,Z905⟩,⟨Z1784,(R (R Z6578 u30 30) u94 94),Z1784,Z1784⟩,⟨(R u113 Z2550 113),(R (R Z7791 u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z190,Z4430,Z190,Z190⟩,⟨(R Z1091 u87 87),Z5340,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1983,(R (R Z6930 u16 16) u70 70),Z1983,Z1983⟩,Z2778⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4774,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1299,(R (R Z5652 u63 63) u127 127),Z1299,Z1299⟩,⟨Z2177,(R Z7186 u16 16),Z2177,Z2177⟩,Z3158⟩,⟨⟨(R Z612 u92 92),Z4947,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1466,(R Z6030 u70 70),Z1466,Z1466⟩,⟨(R u109 Z2322 109),Z7469,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4047 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z941 23),(R (R (R Z5171 u63 63) u78 78) u127 127),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1859,(R Z6764 u16 16),Z1859,Z1859⟩,(R u113 Z2605 113)⟩,⟨⟨Z261,Z4554,Z261,Z261⟩,⟨(R (R Z1143 u88 88) u94 94),Z5377,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2041,(R (R (R Z7002 u30 30) u70 70) u94 94),Z2041,Z2041⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨Z470,Z4836,Z470,Z470⟩,⟨Z1341,(R (R Z5701 u63 63) u127 127),Z1341,Z1341⟩,⟨(R u43 Z2224 43),(R (R Z7263 u30 30) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3317⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5006,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1517 u94 94),Z6160,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2339 45),(R (R Z7597 u30 30) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4132 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u28 Z994 28),(R (R Z5221 u63 63) u127 127),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1883,(R Z6821 u88 88),Z1883,Z1883⟩,(R u120 Z2666 120)⟩,⟨⟨Z330,(R (R Z4645 u63 63) u127 127),Z330,Z330⟩,⟨(R u23 Z1161 23),(R (R Z5472 u63 63) u127 127),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2067,(R Z7060 u16 16),Z2067,Z2067⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z507 u78 78),Z4878,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1397,Z5762,Z1397,Z1397⟩,⟨Z2242,(R (R Z7337 u16 16) u88 88),Z2242,Z2242⟩,Z3380⟩,⟨⟨Z758,Z5049,Z758,Z758⟩,⟨(R (R Z1620 u87 87) u127 127),Z6318,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7656 u30 30) u88 88) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3735⟩⟩,⟨⟨⟨Z173,(R (R Z4252 u63 63) u127 127),Z173,Z173⟩,⟨Z1018,(R (R Z5267 u63 63) u127 127),Z1018,Z1018⟩,⟨(R u109 Z1931 109),(R (R Z6889 u70 70) u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2726 113)⟩,⟨⟨Z359,Z4735,Z359,Z359⟩,⟨Z1215,Z5606,Z1215,Z1215⟩,⟨(R u120 Z2091 120),(R Z7114 u88 88),(R u120 Z2091 120),(R u120 Z2091 120)⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨(R u107 Z554 107),(R Z4913 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u28 Z1419 28),(R (R Z5831 u63 63) u127 127),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u107 Z2277 107),(R Z7399 u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3464⟩,⟨⟨Z823,(R Z5079 u78 78),Z823,Z823⟩,⟨Z1742,Z6420,Z1742,Z1742⟩,⟨(R u113 Z2515 113),(R (R Z7703 u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z921,(R (R (R Z5147 u63 63) u78 78) u127 127),Z921,Z921⟩,⟨(R u107 Z1818 107),(R (R Z6586 u30 30) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2554 113),Z7843,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4467 u63 63) u127 127),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1096,(R (R Z5351 u63 63) u127 127),Z1096,Z1096⟩,⟨(R Z1992 u70 70),(R (R (R Z6950 u30 30) u70 70) u94 94),(R Z1992 u70 70),(R Z1992 u70 70)⟩,(R u120 Z2816 120)⟩,⟨⟨(R Z404 u88 88),Z4790,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1306,Z5664,Z1306,Z1306⟩,⟨Z2200,(R (R Z7218 u30 30) u94 94),Z2200,Z2200⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R Z616 u92 92),Z4954,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1490 u30 30),(R (R Z6054 u70 70) u88 88),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2326 109),(R Z7489 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4077,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z972,(R (R (R Z5186 u63 63) u78 78) u127 127),Z972,Z972⟩,⟨Z1864,(R Z6774 u16 16),Z1864,Z1864⟩,(R u113 Z2616 113)⟩,⟨⟨Z268,Z4568,Z268,Z268⟩,⟨(R (R (R Z1147 u70 70) u88 88) u94 94),(R (R Z5389 u63 63) u127 127),(R (R (R Z1147 u70 70) u88 88) u94 94),(R (R (R Z1147 u70 70) u88 88) u94 94)⟩,⟨Z2047,(R (R (R Z7006 u30 30) u70 70) u94 94),Z2047,Z2047⟩,(R u113 Z2924 113)⟩,⟨⟨Z477,Z4844,Z477,Z477⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z5731 u63 63) u127 127),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u107 Z2228 107),(R Z7302 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3326⟩,⟨⟨(R Z696 u30 30),Z5013,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1575,(R Z6238 u16 16),Z1575,Z1575⟩,⟨(R u109 Z2360 109),(R (R Z7601 u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3680⟩⟩,⟨⟨⟨Z146,(R Z4168 u78 78),Z146,Z146⟩,⟨(R u28 Z998 28),Z5238,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1887,(R (R Z6849 u30 30) u94 94),Z1887,Z1887⟩,(R Z2678 u124 124)⟩,⟨⟨Z341,(R (R Z4672 u63 63) u127 127),Z341,Z341⟩,⟨(R u23 Z1166 23),Z5489,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2079,Z7068,Z2079,Z2079⟩,Z2982⟩,⟨⟨Z512,(R (R Z4888 u63 63) u127 127),Z512,Z512⟩,⟨Z1404,Z5768,Z1404,Z1404⟩,⟨(R u43 Z2246 43),(R (R Z7341 u16 16) u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3417⟩,⟨⟨Z773,(R Z5060 u78 78),Z773,Z773⟩,⟨(R (R Z1624 u87 87) u127 127),Z6338,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u128 Z2480 128),(R Z7665 u88 88),(R u128 Z2480 128),(R u128 Z2480 128)⟩,Z3758⟩⟩,⟨⟨⟨Z177,Z4284,Z177,Z177⟩,⟨(R (R Z1036 u88 88) u92 92),Z5271,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1955,(R Z6898 u70 70),Z1955,Z1955⟩,(R Z2756 u56 56)⟩,⟨⟨Z366,(R Z4752 u78 78),Z366,Z366⟩,⟨Z1255,Z5611,Z1255,Z1255⟩,⟨(R u120 Z2095 120),(R (R Z7139 u30 30) u94 94),(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R u60 (R u28 Z3056 28) 60)⟩,⟨⟨Z565,(R Z4919 u78 78),Z565,Z565⟩,⟨(R u60 (R u28 Z1423 28) 60),(R (R Z5846 u63 63) u127 127),(R u60 (R u28 Z1423 28) 60),(R u60 (R u28 Z1423 28) 60)⟩,⟨(R u45 Z2309 45),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3491⟩,⟨⟨(R Z827 u78 78),(R (R (R Z5087 u63 63) u78 78) u127 127),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1768,(R (R (R Z6460 u30 30) u88 88) u94 94),Z1768,Z1768⟩,⟨(R u113 Z2519 113),(R (R Z7772 u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3859,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5117 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1774,(R (R Z6498 u30 30) u94 94),Z1774,Z1774⟩,⟨(R u49 Z2525 49),(R (R Z7778 u30 30) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z182,Z4318,Z182,Z182⟩,⟨Z1042,(R (R Z5291 u63 63) u127 127),Z1042,Z1042⟩,⟨Z1965,(R (R Z6917 u16 16) u70 70),Z1965,Z1965⟩,Z2769⟩,⟨⟨(R Z377 u16 16),(R Z4759 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1283,(R (R Z5624 u63 63) u127 127),Z1283,Z1283⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7152,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u45 Z3124 45)⟩,⟨⟨Z592,Z4926,Z592,Z592⟩,⟨(R u60 (R u28 Z1428 28) 60),Z5972,(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,⟨(R u109 Z2314 109),Z7438,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4012,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z927,(R (R (R Z5156 u63 63) u78 78) u127 127),Z927,Z927⟩,⟨Z1833,Z6620,Z1833,Z1833⟩,(R u49 Z2576 49)⟩,⟨⟨(R u65 Z233 65),(R (R Z4509 u63 63) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1105,Z5363,Z1105,Z1105⟩,⟨Z2017,(R (R Z6974 u70 70) u88 88),Z2017,Z2017⟩,(R u120 Z2869 120)⟩,⟨⟨(R u65 Z440 65),Z4804,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1315,(R (R Z5679 u63 63) u127 127),Z1315,Z1315⟩,⟨Z2205,(R Z7236 u88 88),Z2205,Z2205⟩,(R u128 Z3196 128)⟩,⟨⟨(R u45 Z634 45),Z4989,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1507,(R Z6108 u16 16),Z1507,Z1507⟩,⟨(R u45 Z2332 45),(R (R Z7534 u30 30) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4100,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z986,Z5201,Z986,Z986⟩,⟨Z1874,Z6786,Z1874,Z1874⟩,(R u60 Z2642 60)⟩,⟨⟨Z300,(R (R Z4587 u63 63) u127 127),Z300,Z300⟩,⟨(R u23 Z1153 23),(R (R Z5407 u63 63) u127 127),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2053,(R Z7024 u70 70),Z2053,Z2053⟩,Z2942⟩,⟨⟨Z489,Z4859,Z489,Z489⟩,⟨(R (R Z1359 u92 92) u94 94),Z5753,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u107 Z2234 107),(R Z7317 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3352⟩,⟨⟨(R Z748 u16 16),Z5023,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1584,(R (R (R Z6258 u16 16) u30 30) u94 94),Z1584,Z1584⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7634 u30 30) u88 88) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3708⟩⟩,⟨⟨⟨Z162,Z4220,Z162,Z162⟩,⟨(R u28 Z1003 28),Z5256,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u45 Z1904 45),Z6861,(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u113 Z2712 113)⟩,⟨⟨(R Z350 u87 87),(R (R Z4691 u63 63) u127 127),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1174 23),Z5587,(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨Z2084,Z7077,Z2084,Z2084⟩,(R Z2993 u124 124)⟩,⟨⟨(R u43 Z531 43),(R Z4904 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1411 u92 92),(R (R Z5782 u63 63) u127 127),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2251 43),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3452⟩,⟨⟨Z809,(R Z5067 u78 78),Z809,Z809⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),Z6372,(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2507 113),(R Z7678 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5130 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1780,(R (R Z6573 u30 30) u94 94),Z1780,Z1780⟩,⟨(R u49 Z2529 49),(R (R Z7785 u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z187,(R (R Z4366 u63 63) u127 127),Z187,Z187⟩,⟨Z1088,(R (R Z5306 u63 63) u127 127),Z1088,Z1088⟩,⟨Z1975,(R (R (R (R Z6923 u16 16) u30 30) u70 70) u94 94),Z1975,Z1975⟩,(R u120 Z2774 120)⟩,⟨⟨Z386,(R Z4766 u78 78),Z386,Z386⟩,⟨Z1290,(R (R Z5637 u63 63) u127 127),Z1290,Z1290⟩,⟨Z2155,Z7163,Z2155,Z2155⟩,(R u109 Z3150 109)⟩,⟨⟨Z604,Z4940,Z604,Z604⟩,⟨(R u60 (R u28 Z1432 28) 60),Z5998,(R u60 (R u28 Z1432 28) 60),(R u60 (R u28 Z1432 28) 60)⟩,⟨(R u109 Z2319 109),(R (R Z7458 u30 30) u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4044,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z933,(R (R (R Z5164 u63 63) u78 78) u127 127),Z933,Z933⟩,⟨Z1853,(R Z6724 u70 70),Z1853,Z1853⟩,(R u113 Z2602 113)⟩,⟨⟨Z249,(R (R Z4549 u63 63) u127 127),Z249,Z249⟩,⟨Z1114,Z5374,Z1114,Z1114⟩,⟨Z2034,(R (R (R Z6983 u30 30) u70 70) u94 94),Z2034,Z2034⟩,(R u120 Z2878 120)⟩,⟨⟨Z459,Z4826,Z459,Z459⟩,⟨(R u28 Z1322 28),(R (R Z5692 u63 63) u127 127),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u43 Z2216 43),(R (R Z7258 u30 30) u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨(R u109 Z663 109),Z5000,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1514 u94 94),(R (R Z6136 u30 30) u94 94),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2336 45),(R (R (R Z7569 u30 30) u88 88) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4119 u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u28 Z991 28),Z5209,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1878,Z6801,Z1878,Z1878⟩,(R u120 Z2660 120)⟩,⟨⟨(R u23 Z314 23),Z4628,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u23 Z1157 23),Z5446,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2060,(R Z7054 u16 16),Z2060,Z2060⟩,(R u60 Z2958 60)⟩,⟨⟨Z501,(R (R Z4867 u63 63) u127 127),Z501,Z501⟩,⟨(R u28 Z1363 28),Z5759,(R u28 Z1363 28),(R u28 Z1363 28)⟩,⟨(R u107 Z2239 107),(R Z7329 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3373⟩,⟨⟨Z752,(R (R Z5041 u63 63) u127 127),Z752,Z752⟩,⟨Z1601,(R Z6304 u88 88),Z1601,Z1601⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7653 u30 30) u88 88) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3715⟩⟩,⟨⟨⟨Z166,Z4246,Z166,Z166⟩,⟨(R u28 Z1007 28),Z5260,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R u109 Z1924 109),(R (R Z6885 u16 16) u70 70),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2719 113)⟩,⟨⟨Z354,(R (R Z4708 u63 63) u127 127),Z354,Z354⟩,⟨(R u23 Z1207 23),(R (R Z5597 u63 63) u127 127),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2088,(R (R (R Z7109 u30 30) u88 88) u94 94),Z2088,Z2088⟩,Z2997⟩,⟨⟨(R u107 Z547 107),(R Z4909 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u28 Z1416 28),(R (R Z5810 u63 63) u127 127),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u107 Z2272 107),(R Z7381 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3458⟩,⟨⟨Z813,(R Z5076 u78 78),Z813,Z813⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6404 u88 88),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2511 113),(R (R Z7697 u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3876,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z906,(R (R (R Z5137 u63 63) u78 78) u127 127),Z906,Z906⟩,⟨(R u43 Z1789 43),(R (R Z6582 u30 30) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2551 113),(R (R Z7792 u30 30) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z191,Z4440,Z191,Z191⟩,⟨Z1093,Z5342,Z1093,Z1093⟩,⟨Z1986,(R (R (R Z6937 u30 30) u70 70) u94 94),Z1986,Z1986⟩,Z2780⟩,⟨⟨(R Z401 u70 70),Z4782,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1302,Z5654,Z1302,Z1302⟩,⟨Z2178,(R (R Z7193 u30 30) u94 94),Z2178,Z2178⟩,(R Z3179 u64 64)⟩,⟨⟨Z613,Z4950,Z613,Z613⟩,⟨(R Z1487 u30 30),(R (R Z6037 u16 16) u70 70),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 Z2323 109),Z7474,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4048 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z960,(R (R (R Z5177 u63 63) u78 78) u127 127),Z960,Z960⟩,⟨Z1861,(R (R Z6767 u16 16) u88 88),Z1861,Z1861⟩,(R u113 Z2612 113)⟩,⟨⟨Z262,Z4558,Z262,Z262⟩,⟨(R (R Z1144 u70 70) u88 88),Z5380,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2043,(R (R (R Z7003 u30 30) u70 70) u94 94),Z2043,Z2043⟩,(R u49 Z2902 49)⟩,⟨⟨Z471,(R (R Z4837 u63 63) u127 127),Z471,Z471⟩,⟨Z1342,(R (R Z5707 u63 63) u127 127),Z1342,Z1342⟩,⟨(R u43 Z2225 43),(R Z7294 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3321⟩,⟨⟨(R Z693 u16 16),Z5010,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1518,Z6174,Z1518,Z1518⟩,⟨(R u109 Z2356 109),(R (R Z7598 u30 30) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4152 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z995,Z5235,Z995,Z995⟩,⟨Z1884,(R Z6822 u88 88),Z1884,Z1884⟩,(R u120 Z2667 120)⟩,⟨⟨Z331,(R (R Z4646 u63 63) u127 127),Z331,Z331⟩,⟨(R u23 Z1162 23),Z5474,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2076,(R Z7062 u16 16),Z2076,Z2076⟩,Z2965⟩,⟨⟨(R Z508 u78 78),Z4881,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1398,Z5763,Z1398,Z1398⟩,⟨(R u43 Z2243 43),(R (R Z7338 u16 16) u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3392⟩,⟨⟨Z764,(R (R Z5050 u63 63) u127 127),Z764,Z764⟩,⟨(R Z1621 u127 127),Z6320,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7657 u30 30) u88 88) u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3739⟩⟩,⟨⟨⟨Z174,Z4262,Z174,Z174⟩,⟨Z1019,Z5268,Z1019,Z1019⟩,⟨(R u109 Z1936 109),(R (R (R Z6892 u30 30) u70 70) u94 94),(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2731⟩,⟨⟨Z360,Z4741,Z360,Z360⟩,⟨Z1218,(R (R Z5607 u63 63) u127 127),Z1218,Z1218⟩,⟨(R u120 Z2092 120),(R Z7116 u88 88),(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u107 Z556 107),(R Z4914 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u60 (R u28 Z1420 28) 60),(R (R Z5837 u63 63) u127 127),(R u60 (R u28 Z1420 28) 60),(R u60 (R u28 Z1420 28) 60)⟩,⟨(R u45 Z2299 45),Z7405,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3465⟩,⟨⟨(R Z824 u78 78),(R Z5082 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1749,Z6440,Z1749,Z1749⟩,⟨(R u113 Z2516 113),(R (R Z7769 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3976,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z922,(R Z5148 u78 78),Z922,Z922⟩,⟨(R u107 Z1819 107),(R (R Z6588 u30 30) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2555 113)⟩,⟨⟨(R u1 Z207 1),(R (R Z4468 u63 63) u127 127),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1098,Z5352,Z1098,Z1098⟩,⟨(R Z1993 u70 70),(R Z6956 u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,(R u120 Z2819 120)⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4792,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1307,Z5665,Z1307,Z1307⟩,⟨Z2201,Z7225,Z2201,Z2201⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R Z617 u92 92),(R (R Z4965 u63 63) u127 127),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R Z1491 u30 30),(R (R (R Z6066 u30 30) u70 70) u94 94),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2327 109),(R (R (R Z7503 u30 30) u88 88) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4079,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z982,(R (R (R Z5192 u63 63) u78 78) u127 127),Z982,Z982⟩,⟨Z1866,(R Z6777 u16 16),Z1866,Z1866⟩,(R u113 Z2617 113)⟩,⟨⟨Z270,Z4572,Z270,Z270⟩,⟨(R u23 Z1149 23),Z5391,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2048,(R (R (R Z7007 u30 30) u70 70) u94 94),Z2048,Z2048⟩,(R u113 Z2928 113)⟩,⟨⟨Z478,Z4847,Z478,Z478⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z5737 u63 63) u127 127),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u107 Z2229 107),(R Z7303 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3327⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z5015,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u23 Z1577 23),(R Z6240 u16 16),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2361 109),(R (R Z7602 u30 30) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3682⟩⟩,⟨⟨⟨Z158,(R Z4172 u78 78),Z158,Z158⟩,⟨Z999,Z5241,Z999,Z999⟩,⟨Z1888,(R (R Z6850 u30 30) u94 94),Z1888,Z1888⟩,(R u49 Z2682 49)⟩,⟨⟨Z344,Z4676,Z344,Z344⟩,⟨(R u23 Z1167 23),(R (R Z5493 u63 63) u127 127),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2080,Z7071,Z2080,Z2080⟩,Z2989⟩,⟨⟨(R u43 Z519 43),(R (R Z4893 u63 63) u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1407 u92 92),Z5769,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2247 43),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3418⟩,⟨⟨Z774,(R Z5062 u78 78),Z774,Z774⟩,⟨Z1625,Z6352,Z1625,Z1625⟩,⟨(R u128 Z2481 128),(R Z7667 u88 88),(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3759⟩⟩,⟨⟨⟨Z178,Z4293,Z178,Z178⟩,⟨(R (R Z1037 u88 88) u92 92),Z5275,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1956,(R (R Z6905 u70 70) u88 88),Z1956,Z1956⟩,(R Z2757 u56 56)⟩,⟨⟨Z369,(R Z4755 u78 78),Z369,Z369⟩,⟨Z1267,Z5612,Z1267,Z1267⟩,⟨Z2097,(R (R Z7141 u30 30) u94 94),Z2097,Z2097⟩,(R u60 (R u28 Z3067 28) 60)⟩,⟨⟨(R u28 Z568 28),(R (R (R Z4920 u63 63) u78 78) u127 127),(R u28 Z568 28),(R u28 Z568 28)⟩,⟨(R u28 Z1424 28),(R (R Z5852 u63 63) u127 127),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u45 Z2310 45),(R Z7429 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3495⟩,⟨⟨(R Z829 u78 78),(R Z5089 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1769,(R Z6464 u88 88),Z1769,Z1769⟩,⟨(R u113 Z2521 113),(R (R Z7773 u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5122 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1775,Z6522,Z1775,Z1775⟩,⟨(R u49 Z2526 49),(R (R Z7779 u30 30) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z184,Z4340,Z184,Z184⟩,⟨(R u23 Z1044 23),Z5296,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1967,(R (R Z6918 u16 16) u70 70),Z1967,Z1967⟩,(R u120 Z2771 120)⟩,⟨⟨(R Z378 u16 16),(R Z4760 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1284,Z5630,Z1284,Z1284⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7153,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u109 Z3137 109)⟩,⟨⟨Z593,Z4935,Z593,Z593⟩,⟨(R u60 (R u28 Z1429 28) 60),(R Z5984 u88 88),(R u60 (R u28 Z1429 28) 60),(R u60 (R u28 Z1429 28) 60)⟩,⟨(R u109 Z2315 109),(R (R Z7453 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4016,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z930,(R Z5157 u78 78),Z930,Z930⟩,⟨Z1837,Z6630,Z1837,Z1837⟩,(R u49 Z2578 49)⟩,⟨⟨(R u65 Z237 65),(R (R Z4510 u63 63) u127 127),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1107,Z5368,Z1107,Z1107⟩,⟨Z2018,(R (R Z6976 u70 70) u88 88),Z2018,Z2018⟩,(R u128 (R u120 Z2871 120) 128)⟩,⟨⟨(R u65 Z446 65),Z4806,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1316,Z5682,Z1316,Z1316⟩,⟨Z2206,(R (R Z7239 u30 30) u94 94),Z2206,Z2206⟩,(R u128 Z3198 128)⟩,⟨⟨(R u109 Z657 109),(R (R Z4990 u63 63) u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1509,Z6110,Z1509,Z1509⟩,⟨(R u45 Z2333 45),(R (R Z7535 u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4116,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z988 u87 87),Z5202,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1875,Z6788,Z1875,Z1875⟩,(R u60 Z2643 60)⟩,⟨⟨(R u23 Z308 23),(R (R Z4588 u63 63) u127 127),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1154 23),(R (R Z5411 u63 63) u127 127),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2054,(R Z7025 u70 70),Z2054,Z2054⟩,Z2946⟩,⟨⟨Z495,Z4860,Z495,Z495⟩,⟨Z1360,Z5754,Z1360,Z1360⟩,⟨(R u107 Z2236 107),(R (R Z7320 u16 16) u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3353⟩,⟨⟨(R Z749 u16 16),(R (R Z5028 u63 63) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u23 Z1586 23),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7639 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3710⟩⟩,⟨⟨⟨Z163,Z4224,Z163,Z163⟩,⟨(R u28 Z1004 28),(R (R Z5257 u63 63) u127 127),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u45 Z1905 45),Z6863,(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z351 u87 87),(R (R Z4692 u63 63) u127 127),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1203 23),Z5588,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u120 Z2085 120),Z7089,(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u43 Z532 43),(R Z4905 u78 78),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1412,(R (R Z5788 u63 63) u127 127),Z1412,Z1412⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3454⟩,⟨⟨Z810,(R Z5068 u78 78),Z810,Z810⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6382,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2508 113),(R Z7679 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z883,(R Z5132 u78 78),Z883,Z883⟩,⟨Z1781,(R (R Z6574 u30 30) u94 94),Z1781,Z1781⟩,⟨(R u49 Z2532 49),(R (R Z7787 u30 30) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z188,(R (R Z4368 u63 63) u127 127),Z188,Z188⟩,⟨(R Z1089 u87 87),(R (R Z5312 u63 63) u127 127),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1980,(R (R Z6926 u16 16) u70 70),Z1980,Z1980⟩,(R u120 Z2775 120)⟩,⟨⟨Z388,(R (R (R Z4767 u63 63) u78 78) u127 127),Z388,Z388⟩,⟨Z1292,(R (R Z5642 u63 63) u127 127),Z1292,Z1292⟩,⟨Z2175,Z7167,Z2175,Z2175⟩,(R u109 Z3151 109)⟩,⟨⟨Z606,Z4942,Z606,Z606⟩,⟨(R u60 (R u28 Z1433 28) 60),Z6012,(R u60 (R u28 Z1433 28) 60),(R u60 (R u28 Z1433 28) 60)⟩,⟨(R u109 Z2320 109),(R (R Z7459 u30 30) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4045 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z934,(R Z5167 u78 78),Z934,Z934⟩,⟨Z1856,(R Z6732 u16 16),Z1856,Z1856⟩,(R u113 Z2603 113)⟩,⟨⟨Z255,(R (R Z4550 u63 63) u127 127),Z255,Z255⟩,⟨Z1128,Z5375,Z1128,Z1128⟩,⟨Z2035,(R Z6990 u70 70),Z2035,Z2035⟩,(R u128 (R u120 Z2880 120) 128)⟩,⟨⟨Z460,Z4828,Z460,Z460⟩,⟨(R u28 Z1323 28),(R (R Z5697 u63 63) u127 127),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u43 Z2222 43),(R (R Z7259 u30 30) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨(R u109 Z664 109),(R (R Z5001 u63 63) u127 127),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1515 u94 94),Z6138,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2337 45),(R Z7576 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4120 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z992,Z5210,Z992,Z992⟩,⟨Z1879,(R (R Z6809 u30 30) u94 94),Z1879,Z1879⟩,(R u120 Z2661 120)⟩,⟨⟨(R u23 Z320 23),Z4632,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1158 23),(R (R Z5453 u63 63) u127 127),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2062,(R Z7055 u16 16),Z2062,Z2062⟩,(R u60 Z2959 60)⟩,⟨⟨Z505,Z4868,Z505,Z505⟩,⟨(R u28 Z1365 28),(R (R Z5760 u63 63) u127 127),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u107 Z2240 107),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3375⟩,⟨⟨Z753,Z5042,Z753,Z753⟩,⟨Z1604,(R (R Z6314 u30 30) u94 94),Z1604,Z1604⟩,⟨Z2435,(R (R (R Z7654 u30 30) u88 88) u94 94),Z2435,Z2435⟩,Z3716⟩⟩,⟨⟨⟨Z167,Z4248,Z167,Z167⟩,⟨Z1008,Z5262,Z1008,Z1008⟩,⟨(R u109 Z1925 109),(R Z6886 u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2720 113)⟩,⟨⟨Z356,(R (R Z4730 u63 63) u127 127),Z356,Z356⟩,⟨(R u23 Z1209 23),Z5600,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u120 Z2089 120),(R Z7112 u88 88),(R u120 Z2089 120),(R u120 Z2089 120)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u107 Z548 107),(R Z4911 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u60 (R u28 Z1417 28) 60),(R (R Z5816 u63 63) u127 127),(R u60 (R u28 Z1417 28) 60),(R u60 (R u28 Z1417 28) 60)⟩,⟨(R u107 Z2273 107),(R Z7384 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3460⟩,⟨⟨Z820,(R Z5077 u78 78),Z820,Z820⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6414 u30 30) u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2512 113),(R (R Z7699 u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3878,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z908,(R Z5140 u78 78),Z908,Z908⟩,⟨(R u43 Z1802 43),(R (R Z6584 u30 30) u94 94),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2552 113),Z7815,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z194,(R (R Z4465 u63 63) u127 127),Z194,Z194⟩,⟨(R Z1094 u87 87),Z5344,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1990,(R Z6939 u70 70),Z1990,Z1990⟩,Z2785⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z4783 u63 63) u127 127),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1304,Z5655,Z1304,Z1304⟩,⟨Z2195,Z7196,Z2195,Z2195⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R Z614 u92 92),(R (R Z4951 u63 63) u127 127),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1488 u30 30),(R (R Z6040 u16 16) u70 70),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 Z2324 109),Z7480,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4062,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z970,(R (R (R Z5182 u63 63) u78 78) u127 127),Z970,Z970⟩,⟨Z1862,(R (R (R Z6770 u16 16) u30 30) u94 94),Z1862,Z1862⟩,(R u113 Z2613 113)⟩,⟨⟨Z263,Z4560,Z263,Z263⟩,⟨(R (R (R Z1145 u70 70) u88 88) u94 94),(R (R Z5381 u63 63) u127 127),(R (R (R Z1145 u70 70) u88 88) u94 94),(R (R (R Z1145 u70 70) u88 88) u94 94)⟩,⟨Z2044,(R (R (R Z7004 u30 30) u70 70) u94 94),Z2044,Z2044⟩,Z2916⟩,⟨⟨Z472,Z4838,Z472,Z472⟩,⟨Z1343,(R (R Z5716 u63 63) u127 127),Z1343,Z1343⟩,⟨(R u107 Z2226 107),(R (R Z7295 u16 16) u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3323⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5011 u63 63) u127 127),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1572,(R (R Z6198 u30 30) u94 94),Z1572,Z1572⟩,⟨(R u109 Z2357 109),(R (R Z7599 u30 30) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3675⟩⟩,⟨⟨⟨Z139,(R Z4156 u78 78),Z139,Z139⟩,⟨Z996,Z5236,Z996,Z996⟩,⟨Z1885,(R Z6824 u88 88),Z1885,Z1885⟩,Z2670⟩,⟨⟨Z333,(R (R Z4647 u63 63) u127 127),Z333,Z333⟩,⟨(R u23 Z1163 23),Z5476,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2077,(R Z7065 u16 16),Z2077,Z2077⟩,Z2978⟩,⟨⟨(R Z510 u78 78),(R (R Z4882 u63 63) u127 127),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1399,Z5766,Z1399,Z1399⟩,⟨(R u43 Z2244 43),(R (R Z7339 u16 16) u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3393⟩,⟨⟨Z767,(R (R Z5056 u63 63) u127 127),Z767,Z767⟩,⟨(R (R Z1622 u87 87) u127 127),Z6332,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7658 u30 30) u88 88) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3741⟩⟩,⟨⟨⟨Z175,Z4274,Z175,Z175⟩,⟨Z1025,Z5269,Z1025,Z1025⟩,⟨Z1939,(R Z6895 u70 70),Z1939,Z1939⟩,Z2734⟩,⟨⟨Z363,(R (R Z4750 u63 63) u127 127),Z363,Z363⟩,⟨(R Z1227 u56 56),Z5609,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2093,(R (R Z7137 u30 30) u94 94),Z2093,Z2093⟩,(R u107 Z3045 107)⟩,⟨⟨(R u107 Z557 107),(R Z4915 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u28 Z1421 28),Z5838,(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u45 Z2300 45),Z7406,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3467⟩,⟨⟨(R Z825 u78 78),(R Z5083 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1754,(R (R (R Z6457 u30 30) u88 88) u94 94),Z1754,Z1754⟩,⟨(R u113 Z2517 113),(R (R Z7770 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z3980 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z923,(R Z5149 u78 78),Z923,Z923⟩,⟨(R u107 Z1827 107),(R (R Z6590 u30 30) u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2556 113)⟩,⟨⟨(R u1 Z213 1),Z4474,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1099,Z5353,Z1099,Z1099⟩,⟨(R Z1994 u70 70),(R (R (R Z6962 u30 30) u70 70) u94 94),(R Z1994 u70 70),(R Z1994 u70 70)⟩,(R (R Z2839 u87 87) u127 127)⟩,⟨⟨(R u1 Z414 1),Z4794,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u28 Z1309 28),Z5667,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2202,(R Z7227 u88 88),Z2202,Z2202⟩,(R u128 Z3185 128)⟩,⟨⟨Z618,Z4979,Z618,Z618⟩,⟨Z1503,(R (R (R Z6068 u30 30) u70 70) u94 94),Z1503,Z1503⟩,⟨(R u109 Z2328 109),(R Z7507 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4084,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z983 u87 87),Z5196,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1867,Z6779,Z1867,Z1867⟩,Z2626⟩,⟨⟨Z271,Z4584,Z271,Z271⟩,⟨(R u23 Z1150 23),(R (R Z5396 u63 63) u127 127),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2049,(R Z7016 u70 70),Z2049,Z2049⟩,(R u113 Z2930 113)⟩,⟨⟨Z480,(R (R Z4848 u63 63) u127 127),Z480,Z480⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z5742 u63 63) u127 127),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u107 Z2230 107),(R Z7307 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3328⟩,⟨⟨Z724,Z5016,Z724,Z724⟩,⟨Z1578,(R Z6244 u16 16),Z1578,Z1578⟩,⟨(R u109 Z2363 109),(R (R Z7603 u30 30) u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3684⟩⟩,⟨⟨⟨Z159,(R Z4184 u78 78),Z159,Z159⟩,⟨(R u28 Z1000 28),Z5245,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1889,(R (R Z6851 u30 30) u94 94),Z1889,Z1889⟩,(R u49 Z2688 49)⟩,⟨⟨(R Z347 u87 87),Z4688,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1168 23),(R (R Z5498 u63 63) u127 127),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u120 Z2081 120),Z7074,(R u120 Z2081 120),(R u120 Z2081 120)⟩,Z2990⟩,⟨⟨(R u43 Z521 43),Z4896,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1408 u92 92),(R (R Z5773 u63 63) u127 127),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3433⟩,⟨⟨Z775,(R Z5063 u78 78),Z775,Z775⟩,⟨(R u28 Z1630 28),(R Z6356 u88 88),(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨Z2483,(R Z7668 u88 88),Z2483,Z2483⟩,Z3760⟩⟩,⟨⟨⟨Z179,Z4295,Z179,Z179⟩,⟨(R Z1038 u88 88),(R (R Z5276 u63 63) u127 127),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1959,(R Z6906 u70 70),Z1959,Z1959⟩,(R u120 Z2762 120)⟩,⟨⟨Z372,(R Z4756 u78 78),Z372,Z372⟩,⟨Z1275,Z5615,Z1275,Z1275⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7142 u30 30) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u28 Z573 28),Z4921,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u28 Z1425 28),(R (R Z5856 u63 63) u127 127),(R u28 Z1425 28),(R u28 Z1425 28)⟩,⟨(R u45 Z2311 45),(R Z7431 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3496⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5090 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1770,(R Z6476 u88 88),Z1770,Z1770⟩,⟨Z2522,(R (R Z7774 u30 30) u94 94),Z2522,Z2522⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32873 ok32873)
