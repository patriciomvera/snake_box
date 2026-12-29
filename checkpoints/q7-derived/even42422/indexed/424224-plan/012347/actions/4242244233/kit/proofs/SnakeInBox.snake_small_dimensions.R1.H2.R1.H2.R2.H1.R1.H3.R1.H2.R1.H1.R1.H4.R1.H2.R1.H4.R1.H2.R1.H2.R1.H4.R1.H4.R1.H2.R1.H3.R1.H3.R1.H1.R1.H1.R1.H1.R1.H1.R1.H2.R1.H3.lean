import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s26817 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 215355) (lf 3589) (lf 3589)) (node (lf 48062119) (lf 34157427836) (lf 48062119) (lf 48062119)) (node (lf 31325523653) (lf 14312731074574) (lf 31325523653) (lf 31325523653)) (lf 65393353)) (node (node (lf 38081157) (lf 219513) (lf 38081157) (lf 38081157)) (node (lf 14910508559) (lf 15352397864974) (lf 14910508559) (lf 14910508559)) (node (lf 8389164252630158) (lf 12254093272100) (lf 8389164252630158) (lf 8389164252630158)) (lf 67493613)) (node (node (lf 7258857692533894) (lf 28491950096) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 16791892478100) (lf 32002333744) (lf 16791892478100) (lf 16791892478100)) (node (lf 114327) (lf 13081949796400) (lf 114327) (lf 114327)) (lf 66973427)) (node (node (lf 48050839) (lf 24204830766) (lf 48050839) (lf 48050839)) (node (lf 17062190623) (lf 11288260397064) (lf 17062190623) (lf 17062190623)) (node (lf 52837) (lf 17617736727612) (lf 52837) (lf 52837)) (lf 34560929519))) (node (node (node (lf 68101) (lf 216397) (lf 68101) (lf 68101)) (node (lf 60902536) (lf 14183080959048) (lf 60902536) (lf 60902536)) (node (lf 104011) (lf 17617456232462) (lf 104011) (lf 104011)) (lf 61707947)) (node (node (lf 40704651) (lf 37766672) (lf 40704651) (lf 40704651)) (node (lf 12869137) (lf 34415126548) (lf 12869137) (lf 12869137)) (node (lf 54894281) (lf 7331428127767588) (lf 54894281) (lf 54894281)) (lf 65923827)) (node (node (lf 4463113) (lf 24199063576) (lf 4463113) (lf 4463113)) (node (lf 16929599868054) (lf 32804497464) (lf 16929599868054) (lf 16929599868054)) (node (lf 65385173) (lf 16799258171440) (lf 65385173) (lf 65385173)) (lf 34559355625)) (node (node (lf 29031214228) (lf 47235124) (lf 29031214228) (lf 29031214228)) (node (lf 32305) (lf 6697968228399112) (lf 32305) (lf 32305)) (node (lf 117349) (lf 17623375990852) (lf 117349) (lf 117349)) (lf 201987))) (node (node (node (lf 51714693) (lf 218459) (lf 51714693) (lf 51714693)) (node (lf 23264578189) (lf 16247762769928) (lf 23264578189) (lf 23264578189)) (node (lf 28105348805) (lf 12251945788436) (lf 28105348805) (lf 28105348805)) (lf 62245549)) (node (node (lf 27560057483) (lf 99898) (lf 27560057483) (lf 27560057483)) (node (lf 8202250803) (lf 15347303863334) (lf 8202250803) (lf 8202250803)) (node (lf 6128138514200037396) (lf 7331290957248550) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 34022484723)) (node (node (lf 14313150027912) (lf 8738251655375896) (lf 14313150027912) (lf 14313150027912)) (node (lf 5660817894048293930) (lf 16247776925758) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 113355) (lf 17623371272242) (lf 113355) (lf 113355)) (lf 66451179)) (node (node (lf 15277104901262) (lf 55617594) (lf 15277104901262) (lf 15277104901262)) (node (lf 5840189336935760900) (lf 6626088192068620) (lf 5840189336935760900) (lf 5840189336935760900)) (lf 64342725) (lf 218399))) (node (node (node (lf 43855495) (lf 209257) (lf 43855495) (lf 43855495)) (node (lf 6589011471) (lf 15350786721804) (lf 6589011471) (lf 6589011471)) (node (lf 8318658068973708) (lf 17618531551252) (lf 8318658068973708) (lf 8318658068973708)) (lf 12886153764576302)) (node (node (lf 21378702987) (lf 14183106911304) (lf 21378702987) (lf 21378702987)) (node (lf 8201194005) (lf 15350794586154) (lf 8201194005) (lf 8201194005)) (node (lf 42567) (lf 7331291494119466) (lf 42567) (lf 42567)) (lf 8883537143515348)) (node (node (lf 24333593221) (lf 41467934) (lf 24333593221) (lf 24333593221)) (node (lf 16545311) (lf 5005819820644360) (lf 16545311) (lf 16545311)) (node (lf 24422989) (lf 16381571008568) (lf 24422989) (lf 24422989)) (lf 34560391869)) (node (node (lf 20073076245508) (lf 33876408396) (lf 20073076245508) (lf 20073076245508)) (node (lf 54366919) (lf 16236615331852) (lf 54366919) (lf 54366919)) (lf 64868007) (lf 208171)))) (node (node (node (node (lf 4650039322884967428) (lf 211265) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 60649127) (lf 8948808938970142) (lf 60649127) (lf 60649127)) (node (lf 31327621829) (lf 12938336301070) (lf 31327621829) (lf 31327621829)) (lf 120427)) (node (node (lf 40182409) (lf 212349) (lf 40182409) (lf 40182409)) (node (lf 32123999911) (lf 14521860114452) (lf 32123999911) (lf 32123999911)) (node (lf 13040393805) (lf 17616119817252) (lf 13040393805) (lf 13040393805)) (lf 67493585)) (node (node (lf 7259959083209862) (lf 34129116176) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 8470687271) (lf 14526162962482) (lf 8470687271) (lf 8470687271)) (node (lf 8670640303869078) (lf 16243057784880) (lf 8670640303869078) (lf 8670640303869078)) (lf 64868023)) (node (node (lf 48053911) (lf 27426068526) (lf 48053911) (lf 48053911)) (node (lf 34275679903) (lf 13487288901640) (lf 34275679903) (lf 34275679903)) (node (lf 6381115388755739682) (lf 17618542037052) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 34291441343))) (node (node (node (lf 5511685) (lf 216399) (lf 5511685) (lf 5511685)) (node (lf 10492234943714850) (lf 15343537888264) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 61709003) (lf 6625951826855956) (lf 61709003) (lf 61709003)) (lf 12815647313021004)) (node (node (lf 44899979) (lf 13423691717656) (lf 44899979) (lf 44899979)) (node (lf 7933290003) (lf 14523743364132) (lf 7933290003) (lf 7933290003)) (node (lf 28105347729) (lf 17620146364452) (lf 28105347729) (lf 28105347729)) (lf 65922739)) (node (node (lf 21242381) (lf 27420301336) (lf 21242381) (lf 21242381)) (node (lf 16255315509) (lf 15349993995324) (lf 16255315509) (lf 16255315509)) (node (lf 65385113) (lf 13080607617074) (lf 65385113) (lf 65385113)) (lf 17625670871256)) (node (node (lf 79387) (lf 47739958) (lf 79387) (lf 79387)) (node (lf 29233) (lf 17617454659592) (lf 29233) (lf 29233)) (lf 30726757) (lf 200969))) (node (node (node (lf 6907426824589445) (lf 215393) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 31855040141) (lf 14519710525452) (lf 31855040141) (lf 31855040141)) (node (lf 31864494789) (lf 8597238751192084) (lf 31864494789) (lf 31864494789)) (lf 34019330765)) (node (node (lf 27560057477) (lf 54041667) (lf 27560057477) (lf 27560057477)) (node (lf 8201201189) (lf 15349988228134) (lf 8201201189) (lf 8201201189)) (node (lf 32940337813) (lf 17618536269862) (lf 32940337813) (lf 32940337813)) (lf 34021435061)) (node (node (lf 39660179) (lf 14588955371544) (lf 39660179) (lf 39660179)) (node (lf 16021045) (lf 16247778498628) (lf 16021045) (lf 16021045)) (node (lf 128735) (lf 13494268229688) (lf 128735) (lf 128735)) (lf 129661)) (node (node (lf 7824008685366414) (lf 66649146) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 30791799493) (lf 12938067861516) (lf 30791799493) (lf 30791799493)) (lf 118375) (lf 204069))) (node (node (node (lf 9290325648739332) (lf 207213) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 14911036967) (lf 16795909023756) (lf 14911036967) (lf 14911036967)) (node (lf 6020685853485732934) (lf 17623900280852) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 62772911)) (node (node (lf 23526186631) (lf 20438855696) (lf 23526186631) (lf 23526186631)) (node (lf 5550549658663143444) (lf 16385210637354) (lf 5550549658663143444) (lf 5550549658663143444)) (node (lf 60951) (lf 23905461296) (lf 60951) (lf 60951)) (lf 8883330578753716)) (node (node (lf 12389946041476) (lf 45701166) (lf 12389946041476) (lf 12389946041476)) (node (lf 33324599) (lf 6694669693491208) (lf 33324599) (lf 33324599)) (node (lf 66435797) (lf 34414305336) (lf 66435797) (lf 66435797)) (lf 9024618900871356)) (node (node (lf 47536805) (lf 33340059726) (lf 47536805) (lf 47536805)) (node (lf 54365831) (lf 7331287467587596) (lf 54365831) (lf 54365831)) (lf 24755145329764) (lf 208177)))) (node (node (node (node (lf 99973) (lf 222127) (lf 99973) (lf 99973)) (node (lf 15829952974470) (lf 8739901728136222) (lf 15829952974470) (lf 15829952974470)) (node (lf 31325522569) (lf 16786641678350) (lf 31325522569) (lf 31325522569)) (lf 62773995)) (node (node (lf 7047339141565572) (lf 210303) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 25681546895) (lf 28358766612) (lf 25681546895) (lf 25681546895)) (node (lf 13040393745) (lf 16377276035108) (lf 13040393745) (lf 13040393745)) (lf 67490513)) (node (node (lf 6581132813) (lf 11976531532816) (lf 6581132813) (lf 6581132813)) (node (lf 5588619561984085014) (lf 16795918985266) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 23374361) (lf 14319978842160) (lf 23374361) (lf 23374361)) (lf 13237654830239832)) (node (node (lf 14955029) (lf 33868544046) (lf 14955029) (lf 14955029)) (node (lf 34141461662) (lf 34395414536) (lf 34141461662) (lf 34141461662)) (node (lf 117443) (lf 8389848737566780) (lf 117443) (lf 117443)) (lf 9024756338244798))) (node (node (node (lf 18098693) (lf 214357) (lf 18098693) (lf 18098693)) (node (lf 31587130027) (lf 15347295998984) (lf 31587130027) (lf 31587130027)) (node (lf 8247326714725514) (lf 17614236567572) (lf 8247326714725514) (lf 8247326714725514)) (lf 12815647313021004)) (node (node (lf 72205) (lf 14594741413912) (lf 72205) (lf 72205)) (node (lf 32662973107) (lf 14525085546532) (lf 32662973107) (lf 32662973107)) (node (lf 43603) (lf 11704603792422) (lf 43603) (lf 43603)) (lf 16807945781)) (node (node (lf 10884489737) (lf 33325903896) (lf 10884489737) (lf 10884489737)) (node (lf 14969369) (lf 15352409923644) (lf 14969369) (lf 14969369)) (node (lf 47643) (lf 16791473516594) (lf 47643) (lf 47643)) (lf 128635)) (node (node (lf 41760403) (lf 28501911606) (lf 41760403) (lf 41760403)) (node (lf 101059) (lf 6694807669316620) (lf 101059) (lf 101059)) (lf 26511909) (lf 199949))) (node (node (node (lf 10231303) (lf 221537) (lf 10231303) (lf 10231303)) (node (lf 12942525941900) (lf 15347297047564) (lf 12942525941900) (lf 12942525941900)) (node (lf 31867640517) (lf 14313536385044) (lf 31867640517) (lf 31867640517)) (lf 122479)) (node (node (lf 14041895736452) (lf 49219) (lf 14041895736452) (lf 14041895736452)) (node (lf 15717393957) (lf 16247770634278) (lf 15717393957) (lf 15717393957)) (node (lf 8600134121530564) (lf 12254898578474) (lf 8600134121530564) (lf 8600134121530564)) (lf 34022484661)) (node (node (lf 47003283) (lf 23395327006) (lf 47003283) (lf 47003283)) (node (lf 21732013667380) (lf 15972903735376) (lf 21732013667380) (lf 21732013667380)) (node (lf 128715) (lf 16380497262648) (lf 128715) (lf 128715)) (lf 6849877879488034876)) (node (node (lf 12817) (lf 52478024) (lf 12817) (lf 12817)) (node (lf 30789700229) (lf 16236615327756) (lf 30789700229) (lf 30789700229)) (lf 29150759) (lf 200999))) (node (node (node (lf 9293625259201028) (lf 205711) (lf 9293625259201028) (lf 9293625259201028)) (node (lf 8468059687) (lf 15346492262414) (lf 8468059687) (lf 8468059687)) (node (lf 6020685853350202382) (lf 8596691142857764) (lf 6020685853350202382) (lf 6020685853350202382)) (lf 66969295)) (node (node (lf 27829019279) (lf 45162512) (lf 27829019279) (lf 27829019279)) (node (lf 24340417173) (lf 25254721584) (lf 24340417173) (lf 24340417173)) (node (lf 111303) (lf 25248690224) (lf 111303) (lf 111303)) (lf 31780407)) (node (node (lf 14592727393412) (lf 52516936) (lf 14592727393412) (lf 14592727393412)) (node (lf 8471211567) (lf 5780013451320328) (lf 8471211567) (lf 8471211567)) (node (lf 49759) (lf 34421659704) (lf 49759) (lf 49759)) (lf 9024618093459644)) (node (node (lf 24338844293) (lf 33341632596) (lf 24338844293) (lf 24338844293)) (node (lf 14114132549) (lf 11289065703438) (lf 14114132549) (lf 14114132549)) (lf 119527) (lf 212277)))) (node (node (node (node (lf 75403) (lf 214345) (lf 75403) (lf 75403)) (node (lf 61164169) (lf 8739903875619886) (lf 61164169) (lf 61164169)) (node (lf 8177095005538440) (lf 7331287736023054) (lf 8177095005538440) (lf 8177095005538440)) (lf 65920747)) (node (node (lf 11279883) (lf 217471) (lf 11279883) (lf 11279883)) (node (lf 16380782793894) (lf 15972888006676) (lf 16380782793894) (lf 16380782793894)) (node (lf 13040390673) (lf 7331290688813092) (lf 13040390673) (lf 13040390673)) (lf 34422247632)) (node (node (lf 10876100105) (lf 8739899849088016) (lf 10876100105) (lf 10876100105)) (node (lf 33199842983) (lf 29979867192) (lf 33199842983) (lf 33199842983)) (node (lf 31765065) (lf 16245742149680) (lf 31765065) (lf 31765065)) (lf 13237654827085880)) (node (node (lf 20574972553) (lf 26890768436) (lf 20574972553) (lf 20574972553)) (node (lf 16546353) (lf 13074970472456) (lf 16546353) (lf 16546353)) (node (lf 124651) (lf 17618542561342) (lf 124651) (lf 124651)) (lf 67501821))) (node (node (node (lf 43324037) (lf 214359) (lf 43324037) (lf 43324037)) (node (lf 16103756617354) (lf 15349711927304) (lf 16103756617354) (lf 16103756617354)) (node (lf 14649952781) (lf 17615041877012) (lf 14649952781) (lf 14649952781)) (lf 34019333837)) (node (node (lf 18427023725572) (lf 100012) (lf 18427023725572) (lf 18427023725572)) (node (lf 16654588274322) (lf 16795915315236) (lf 16654588274322) (lf 16654588274322)) (node (lf 108179) (lf 12941557526566) (lf 108179) (lf 108179)) (lf 16271067733)) (node (node (lf 28089589385) (lf 6415945641256984) (lf 28089589385) (lf 28089589385)) (node (lf 8471737899) (lf 16795921606716) (lf 8471737899) (lf 8471737899)) (node (lf 63003) (lf 8597929972496434) (lf 63003) (lf 63003)) (lf 33355371)) (node (node (lf 16530959) (lf 34139077686) (lf 16530959) (lf 16530959)) (node (lf 11428729413) (lf 8595176093132812) (lf 11428729413) (lf 11428729413)) (lf 61196965) (lf 197903))) (node (node (node (lf 52236935) (lf 199017) (lf 52236935) (lf 52236935)) (node (lf 16243074877580) (lf 12938073896972) (lf 16243074877580) (lf 16243074877580)) (node (lf 7754883078391948) (lf 34398564372) (lf 7754883078391948) (lf 7754883078391948)) (lf 17074802223)) (node (node (lf 10611335695) (lf 66684542) (lf 10611335695) (lf 10611335695)) (node (lf 15719494197) (lf 28364533802) (lf 15719494197) (lf 15719494197)) (node (lf 8600133718083732) (lf 16240641863722) (lf 8600133718083732) (lf 8600133718083732)) (lf 34021427925)) (node (node (lf 9716666118187524) (lf 26885001246) (lf 9716666118187524) (lf 9716666118187524)) (node (lf 66157228) (lf 16798749354088) (lf 66157228) (lf 66157228)) (node (lf 113245) (lf 16380765699128) (lf 113245) (lf 113245)) (lf 34023008957)) (node (node (lf 20003) (lf 27702369356) (lf 20003) (lf 20003)) (node (lf 8036632260609156) (lf 8597237677450252) (lf 8036632260609156) (lf 8036632260609156)) (lf 61197991) (lf 197931))) (node (node (node (lf 40178311) (lf 211321) (lf 40178311) (lf 40178311)) (node (lf 14914706987) (lf 29967806478) (lf 14914706987) (lf 14914706987)) (node (lf 32132402831) (lf 12941289087012) (lf 32132402831) (lf 32132402831)) (lf 34288291503)) (node (node (lf 27824823943) (lf 37778448) (lf 27824823943) (lf 27824823943)) (node (lf 32932981397) (lf 29981968432) (lf 32932981397) (lf 32932981397)) (node (lf 126675) (lf 31165804592) (lf 126675) (lf 126675)) (lf 65400563)) (node (node (lf 14433815) (lf 88160) (lf 14433815) (lf 14433815)) (node (lf 17062196783) (lf 8594763239398408) (lf 17062196783) (lf 17062196783)) (node (lf 114383) (lf 7331431348993084) (lf 114383) (lf 114383)) (lf 13449173914926142)) (node (node (lf 10347922430116870) (lf 66123872) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 5912387943877872708) (lf 6626363338413070) (lf 5912387943877872708) (lf 5912387943877872708)) (lf 65393381) (lf 219447))))) (node (node (node (node (node (lf 5637) (lf 220475) (lf 5637) (lf 5637)) (node (lf 45960839) (lf 6415534129699870) (lf 45960839) (lf 45960839)) (node (lf 27030030985) (lf 16786641674254) (lf 27030030985) (lf 27030030985)) (lf 127721)) (node (node (lf 27015844485) (lf 199555) (lf 27015844485) (lf 27015844485)) (node (lf 14914706959) (lf 15972886433806) (lf 14914706959) (lf 14914706959)) (node (lf 8389164117101710) (lf 6626916047021092) (lf 8389164117101710) (lf 8389164117101710)) (lf 62773969)) (node (node (lf 7259957204161670) (lf 37797904) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 8597930391455892) (lf 28366630962) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 126663) (lf 13494268229680) (lf 126663) (lf 126663)) (lf 64874167)) (node (node (lf 41758355) (lf 24473267246) (lf 41758355) (lf 41758355)) (node (lf 25683648159) (lf 18268315656) (lf 25683648159) (lf 25683648159)) (node (lf 54885) (lf 7331843665856572) (lf 54885) (lf 54885)) (lf 34560929471))) (node (node (node (lf 3412485) (lf 210255) (lf 3412485) (lf 3412485)) (node (lf 60901512) (lf 14183617829964) (lf 60901512) (lf 60901512)) (node (lf 20748875) (lf 7331425174977550) (lf 20748875) (lf 20748875)) (lf 8812479994762410)) (node (node (lf 44898955) (lf 37783056) (lf 44898955) (lf 44898955)) (node (lf 40815057936) (lf 15346766466084) (lf 40815057936) (lf 40815057936)) (node (lf 28105872017) (lf 8598065532402724) (lf 28105872017) (lf 28105872017)) (lf 64349875)) (node (node (lf 6581131785) (lf 24467500056) (lf 6581131785) (lf 6581131785)) (node (lf 16930540702870) (lf 32807643192) (lf 16930540702870) (lf 16930540702870)) (node (lf 56994457) (lf 34421659696) (lf 56994457) (lf 56994457)) (lf 34559355609)) (node (node (lf 14863981684872) (lf 33333243956) (lf 14863981684872) (lf 14863981684872)) (node (lf 16020017) (lf 6909074462504968) (lf 16020017) (lf 16020017)) (node (lf 28627557) (lf 17623379136592) (lf 28627557) (lf 28627557)) (lf 203659))) (node (node (node (lf 43330181) (lf 207763) (lf 43330181) (lf 43330181)) (node (lf 31855040165) (lf 16385201724424) (lf 31855040165) (lf 31855040165)) (node (lf 28105348749) (lf 6626913899537428) (lf 28105348749) (lf 28105348749)) (lf 66443981)) (node (node (lf 23257750149) (lf 52528712) (lf 23257750149) (lf 23257750149)) (node (lf 7664330277) (lf 29974093862) (lf 7664330277) (lf 7664330277)) (node (lf 6128983214411523092) (lf 8175715893671974) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 33484564181)) (node (node (lf 27955371148) (lf 7191376222523416) (lf 27955371148) (lf 27955371148)) (node (lf 5660817894048293914) (lf 16385215880254) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 128733) (lf 8601228507404338) (lf 128733) (lf 128733)) (lf 66975475)) (node (node (lf 15281266963606) (lf 49210) (lf 15281266963606) (lf 15281266963606)) (node (lf 28642218693) (lf 17614502906892) (lf 28642218693) (lf 28642218693)) (lf 64342693) (lf 198949))) (node (node (node (lf 52252295) (lf 199021) (lf 52252295) (lf 52252295)) (node (lf 14911036971) (lf 15352397340684) (lf 14911036971) (lf 14911036971)) (node (lf 106063) (lf 8599300335509524) (lf 106063) (lf 106063)) (lf 12886153763527726)) (node (node (lf 23526186635) (lf 17344202864712) (lf 23526186635) (lf 23526186635)) (node (lf 15719492133) (lf 15352405205034) (lf 15719492133) (lf 15719492133)) (node (lf 61011) (lf 8175716430542890) (lf 61011) (lf 61011)) (lf 8883537143515316)) (node (node (lf 28628560517) (lf 33327476766) (lf 28628560517) (lf 28628560517)) (node (lf 33324603) (lf 9638992943112) (lf 33324603) (lf 33324603)) (node (lf 32815701) (lf 16793889441848) (lf 32815701) (lf 32815701)) (lf 34021431997)) (node (node (lf 20079522630178) (lf 34144844876) (lf 20079522630178) (lf 20079522630178)) (node (lf 60658375) (lf 16786373242892) (lf 60658375) (lf 60658375)) (lf 60657319) (lf 198961)))) (node (node (node (node (lf 69253) (lf 215361) (lf 69253) (lf 69253)) (node (lf 60640903) (lf 12528166399006) (lf 60640903) (lf 60640903)) (node (lf 28104297097) (lf 13075775778830) (lf 28104297097) (lf 28104297097)) (lf 29153899)) (node (node (lf 27017945737) (lf 213919) (lf 27017945737) (lf 27017945737)) (node (lf 25681548943) (lf 15347299144724) (lf 25681548943) (lf 25681548943)) (node (lf 10892384785) (lf 12941289091108) (lf 10892384785) (lf 10892384785)) (lf 67492585)) (node (node (lf 74257) (lf 10877029858320) (lf 74257) (lf 74257)) (node (lf 5586648824694721558) (lf 15350796683314) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 25473621) (lf 16380497262640) (lf 25473621) (lf 25473621)) (lf 8953906156129462)) (node (node (lf 48049799) (lf 27694505006) (lf 48049799) (lf 48049799)) (node (lf 25683385502) (lf 14311925768200) (lf 25683385502) (lf 25683385502)) (node (lf 118501) (lf 8177093236006972) (lf 118501) (lf 118501)) (lf 34290392767))) (node (node (node (lf 9705989) (lf 218447) (lf 9705989) (lf 9705989)) (node (lf 10492233332311050) (lf 15344343197704) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 53843595) (lf 6696320571557908) (lf 53843595) (lf 53843595)) (lf 25030561158244)) (node (node (lf 53288587) (lf 13424765463576) (lf 53288587) (lf 53288587)) (node (lf 5516420680164066322) (lf 15348377084964) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 54893201) (lf 17623367602212) (lf 54893201) (lf 54893201)) (lf 8813030826419378)) (node (node (lf 10884489741) (lf 27688737816) (lf 10884489741) (lf 10884489741)) (node (lf 14970393) (lf 14526165583932) (lf 14970393) (lf 14970393)) (node (lf 17071611154584) (lf 14317562916914) (lf 17071611154584) (lf 17071611154584)) (lf 17144231350488)) (node (node (lf 15482395) (lf 26891292726) (lf 15482395) (lf 15482395)) (node (lf 21998569812016) (lf 9776968768524) (lf 21998569812016) (lf 21998569812016)) (lf 28625477) (lf 201993))) (node (node (node (lf 69127) (lf 217441) (lf 69127) (lf 69127)) (node (lf 25412586125) (lf 15344344246284) (lf 25412586125) (lf 25412586125)) (node (lf 28105345677) (lf 17616115622932) (lf 28105345677) (lf 28105345677)) (lf 34019330733)) (node (node (lf 11839114384516) (lf 54101582) (lf 11839114384516) (lf 11839114384516)) (node (lf 8201201173) (lf 15350793537574) (lf 8201201173) (lf 8201201173)) (node (lf 32941386437) (lf 17620146888742) (lf 32941386437) (lf 32941386437)) (lf 32947153589)) (node (node (lf 40708755) (lf 8740313239693336) (lf 40708755) (lf 40708755)) (node (lf 32799291) (lf 16385217453124) (lf 32799291) (lf 32799291)) (node (lf 108235) (lf 14318905096248) (lf 108235) (lf 108235)) (lf 16807942717)) (node (node (lf 15897) (lf 27432884296) (lf 15897) (lf 15897)) (node (lf 28641168005) (lf 13075507339276) (lf 28641168005) (lf 28641168005)) (lf 29151847) (lf 207141))) (node (node (node (lf 9293624183622660) (lf 209261) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 8468585999) (lf 16797519636492) (lf 8468585999) (lf 8468585999)) (node (lf 6020121941324106766) (lf 17624974026772) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 66969319)) (node (node (lf 27821153927) (lf 5569595485728784) (lf 27821153927) (lf 27821153927)) (node (lf 5552520258781464596) (lf 16797527500842) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 6165082517612825622) (lf 12943168136240) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 8883537139837108)) (node (node (lf 14588969297028) (lf 47274036) (lf 14588969297028) (lf 14588969297028)) (node (lf 16539167) (lf 8172413332232200) (lf 16539167) (lf 16539167)) (node (lf 66435789) (lf 34420609080) (lf 66435789) (lf 66435789)) (lf 9024618900863164)) (node (node (lf 45435525) (lf 33876932686) (lf 45435525) (lf 45435525)) (node (lf 60657287) (lf 17617455708172) (lf 60657287) (lf 60657287)) (lf 24753131276360) (lf 202035)))) (node (node (node (node (lf 71303) (lf 202053) (lf 71303) (lf 71303)) (node (lf 43862665) (lf 12530313882670) (lf 43862665) (lf 43862665)) (node (lf 31327621769) (lf 34396991502) (lf 31327621769) (lf 31327621769)) (lf 65919723)) (node (node (lf 71179) (lf 211867) (lf 71179) (lf 71179)) (node (lf 32128196263) (lf 14525081352212) (lf 32128196263) (lf 32128196263)) (node (lf 13040392777) (lf 16789594468388) (lf 13040392777) (lf 13040392777)) (lf 34422249704)) (node (node (lf 10876100109) (lf 7259957187075088) (lf 10876100109) (lf 10876100109)) (node (lf 25683650215) (lf 16797529598002) (lf 25683650215) (lf 25683650215)) (node (lf 25473609) (lf 15969252575280) (lf 25473609) (lf 25473609)) (lf 13237654830239800)) (node (node (lf 7656974857) (lf 34136980526) (lf 7656974857) (lf 7656974857)) (node (lf 17480430476446) (lf 6626912288924680) (lf 17480430476446) (lf 17480430476446)) (node (lf 120551) (lf 17623373893692) (lf 120551) (lf 120551)) (lf 9024755801373886))) (node (node (node (lf 18106885) (lf 217429) (lf 18106885) (lf 18106885)) (node (lf 31586604683) (lf 29966229512) (lf 31586604683) (lf 31586604683)) (node (lf 105037) (lf 6274520420209684) (lf 105037) (lf 105037)) (lf 25030561155148)) (node (node (lf 18418970661892) (lf 17343520503832) (lf 18418970661892) (lf 18418970661892)) (node (lf 32662972051) (lf 15349719267364) (lf 32662972051) (lf 32662972051)) (node (lf 109267) (lf 6626366559638566) (lf 109267) (lf 109267)) (lf 16808995429)) (node (node (lf 21258769) (lf 33862776856) (lf 21258769) (lf 21258769)) (node (lf 31748661) (lf 15972898492476) (lf 31748661) (lf 31748661)) (node (lf 42523) (lf 34406428722) (lf 42523) (lf 42523)) (lf 33356411)) (node (node (lf 41760395) (lf 47759414) (lf 41760395) (lf 41760395)) (node (lf 102083) (lf 7328126371634188) (lf 102083) (lf 102083)) (lf 62247653) (lf 203021))) (node (node (node (lf 37556871) (lf 197987) (lf 37556871) (lf 37556871)) (node (lf 16243074880676) (lf 18812264460) (lf 16243074880676) (lf 16243074880676)) (node (lf 29715958413) (lf 16237689073684) (lf 29715958413) (lf 29715958413)) (lf 17074804303)) (node (node (lf 14041896524420) (lf 99936) (lf 14041896524420) (lf 14041896524420)) (node (lf 15717393941) (lf 16385209588774) (lf 15717393941) (lf 15717393941)) (node (lf 7755433910044820) (lf 8597241703982122) (lf 7755433910044820) (lf 7755433910044820)) (lf 33484557013)) (node (node (lf 7400970914441363) (lf 24200636446) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 34006723245) (lf 16385220598864) (lf 34006723245) (lf 34006723245)) (node (lf 104091) (lf 16792815695928) (lf 104091) (lf 104091)) (lf 13378666925963324)) (node (node (lf 49689) (lf 33338486856) (lf 49689) (lf 49689)) (node (lf 8036632798268098) (lf 16786373238796) (lf 8036632798268098) (lf 8036632798268098)) (lf 62771943) (lf 202023))) (node (node (node (lf 20573393543) (lf 209263) (lf 20573393543) (lf 20573393543)) (node (lf 6319525391) (lf 15346760698894) (lf 6319525391) (lf 6319525391)) (node (lf 28105873039) (lf 17615046071332) (lf 28105873039) (lf 28105873039)) (lf 66969263)) (node (node (lf 23529856651) (lf 23391656976) (lf 23529856651) (lf 23529856651)) (node (lf 32930883237) (lf 29979867184) (lf 32930883237) (lf 32930883237)) (node (lf 126681) (lf 25517649968) (lf 126681) (lf 126681)) (lf 33353331)) (node (node (lf 14592728181380) (lf 53565516) (lf 14592728181380) (lf 14592728181380)) (node (lf 8471211551) (lf 9776431897608) (lf 8471211551) (lf 8471211551)) (node (lf 48719) (lf 16799526607928) (lf 48719) (lf 48719)) (lf 130687)) (node (node (lf 30783396517) (lf 33878505556) (lf 30783396517) (lf 30783396517)) (node (lf 10890807817) (lf 6625951021549582) (lf 10890807817) (lf 10890807817)) (lf 33481412297) (lf 210231)))) (node (node (node (node (lf 99979) (lf 216393) (lf 99979) (lf 99979)) (node (lf 43600008) (lf 12531119189044) (lf 43600008) (lf 43600008)) (node (lf 8177644761352328) (lf 8175712672446478) (lf 8177644761352328) (lf 8177644761352328)) (lf 62772939)) (node (node (lf 11286027) (lf 219519) (lf 11286027) (lf 11286027)) (node (lf 16378768215182) (lf 16246155302932) (lf 16378768215182) (lf 16378768215182)) (node (lf 28105874121) (lf 8386821859342372) (lf 28105874121) (lf 28105874121)) (lf 34421723344)) (node (node (lf 12853775) (lf 21246262296) (lf 12853775) (lf 12853775)) (node (lf 13081309170838) (lf 29980392504) (lf 13081309170838) (lf 13081309170838)) (node (lf 23368217) (lf 16383181627440) (lf 23368217) (lf 23368217)) (lf 13237654558650424)) (node (node (lf 29165431433) (lf 27427641396) (lf 29165431433) (lf 29165431433)) (node (lf 32317) (lf 14311925772296) (lf 32317) (lf 32317)) (node (lf 120515) (lf 8599305972654142) (lf 120515) (lf 120515)) (lf 67501817))) (node (node (node (lf 51712645) (lf 218455) (lf 51712645) (lf 51712645)) (node (lf 31452124810) (lf 15349980363784) (lf 31452124810) (lf 31452124810)) (node (lf 5984586550283113540) (lf 12251944214548) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 34019333805)) (node (node (lf 18427024513540) (lf 51207214) (lf 18427024513540) (lf 18427024513540)) (node (lf 32527967890) (lf 16797525927972) (lf 32527967890) (lf 32527967890)) (node (lf 109141) (lf 16789862903846) (lf 109141) (lf 109141)) (lf 16271059509)) (node (node (lf 28089588361) (lf 8738114216421400) (lf 28089588361) (lf 28089588361)) (node (lf 8202774059) (lf 15350799829054) (lf 8202774059) (lf 8202774059)) (node (lf 6237280849675981850) (lf 17617465669682) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 33355323)) (node (node (lf 5155429569463331854) (lf 52465722) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 13578310213) (lf 6274107029604364) (lf 13578310213) (lf 13578310213)) (lf 64346853) (lf 206095))) (node (node (node (lf 39657095) (lf 201065) (lf 39657095) (lf 39657095)) (node (lf 89647) (lf 15349712975884) (lf 89647) (lf 89647)) (node (lf 8317833031813260) (lf 6697969839011860) (lf 8317833031813260) (lf 8317833031813260)) (lf 17074789935)) (node (node (lf 10615529999) (lf 17343528368182) (lf 10615529999) (lf 10615529999)) (node (lf 7664323093) (lf 29975146538) (lf 7664323093) (lf 7664323093)) (node (lf 45639) (lf 16790399774762) (lf 45639) (lf 45639)) (lf 34021427893)) (node (node (lf 24333593235) (lf 27421874206) (lf 24333593235) (lf 24333593235)) (node (lf 97855) (lf 16386969361516) (lf 97855) (lf 97855)) (node (lf 25475669) (lf 16793084132408) (lf 25475669) (lf 25475669)) (lf 34560404205)) (node (node (lf 22051) (lf 28507678796) (lf 22051) (lf 22051)) (node (lf 8036632797480068) (lf 12938067865612) (lf 8036632797480068) (lf 8036632797480068)) (lf 64872167) (lf 199979))) (node (node (node (lf 27017941639) (lf 213369) (lf 27017941639) (lf 27017941639)) (node (lf 14910510607) (lf 15349713500174) (lf 14910510607) (lf 14910510607)) (node (lf 8389164252632262) (lf 14315683864612) (lf 8389164252632262) (lf 8389164252632262)) (lf 34288279215)) (node (node (lf 27829018247) (lf 26881331216) (lf 27829018247) (lf 27829018247)) (node (lf 12943601780884) (lf 27939086384) (lf 12943601780884) (lf 12943601780884)) (node (lf 108183) (lf 31703724080) (lf 108183) (lf 108183)) (lf 66974455)) (node (node (lf 40185491) (lf 65099896) (lf 40185491) (lf 40185491)) (node (lf 17062196767) (lf 17611280620552) (lf 17062196767) (lf 17062196767)) (node (lf 130783) (lf 8175856285416508) (lf 130783) (lf 130783)) (lf 13449173378055230)) (node (node (lf 10351222040579618) (lf 66649184) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 5911824443228325896) (lf 19073622030) (lf 5911824443228325896) (lf 5911824443228325896)) (lf 119525) (lf 220471))))) (node (node (node (node (node (lf 9733) (lf 208189) (lf 9733) (lf 9733)) (node (lf 60645031) (lf 11978410581022) (lf 60645031) (lf 60645031)) (node (lf 28104298121) (lf 34396987406) (lf 28104298121) (lf 28104298121)) (lf 119497)) (node (node (lf 40178309) (lf 201607) (lf 40178309) (lf 40178309)) (node (lf 25681548967) (lf 16247764342798) (lf 25681548967) (lf 25681548967)) (node (lf 107089) (lf 6697284791723044) (lf 107089) (lf 107089)) (lf 67493609)) (node (node (lf 7259959083474570) (lf 33323806736) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 16792832788628) (lf 29977243698) (lf 16792832788628) (lf 16792832788628)) (node (lf 102039) (lf 14318905096240) (lf 102039) (lf 102039)) (lf 66973415)) (node (node (lf 48049811) (lf 45642798) (lf 48049811) (lf 48049811)) (node (lf 34275684015) (lf 12937530990600) (lf 34275684015) (lf 34275684015)) (node (lf 58981) (lf 8176268602279996) (lf 58981) (lf 58981)) (lf 34560925375))) (node (node (node (lf 9703941) (lf 213327) (lf 9703941) (lf 9703941)) (node (lf 87595) (lf 17070915895380) (lf 87595) (lf 87595)) (node (lf 20223499) (lf 6274108103346196) (lf 20223499) (lf 20223499)) (lf 121453)) (node (node (lf 53287563) (lf 51191824) (lf 53287563) (lf 53287563)) (node (lf 91699) (lf 15347303339044) (lf 91699) (lf 91699)) (node (lf 54894225) (lf 17618535745572) (lf 54894225) (lf 54894225)) (lf 65924851)) (node (node (lf 10876099081) (lf 39875608) (lf 10876099081) (lf 10876099081)) (node (lf 14970421) (lf 67216952) (lf 14970421) (lf 14970421)) (node (lf 65385161) (lf 34423760944) (lf 65385161) (lf 65385161)) (lf 9024343486091480)) (node (node (lf 29031214216) (lf 33870116916) (lf 29031214216) (lf 29031214216)) (node (lf 31289) (lf 7331286930716680) (lf 31289) (lf 31289)) (lf 27576901) (lf 209815))) (node (node (node (lf 51718789) (lf 211297) (lf 51718789) (lf 51718789)) (node (lf 25412589197) (lf 16797518587912) (lf 25412589197) (lf 25412589197)) (node (lf 31863445189) (lf 6697282644239380) (lf 31863445189) (lf 31863445189)) (lf 66443949)) (node (node (lf 27552717445) (lf 53577292) (lf 27552717445) (lf 27552717445)) (node (lf 7664330261) (lf 29974097958) (lf 7664330261) (lf 7664330261)) (node (lf 32940337861) (lf 8386822127777830) (lf 32940337861) (lf 32940337861)) (lf 33484564149)) (node (node (lf 27955371144) (lf 7261744967225368) (lf 27955371144) (lf 27955371144)) (node (lf 5660817894048289818) (lf 15352412020804) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 113307) (lf 17624981891122) (lf 113307) (lf 113307)) (lf 66975467)) (node (node (lf 15281266963598) (lf 65073210) (lf 15281266963598) (lf 15281266963598)) (node (lf 30789702341) (lf 17615039779852) (lf 30789702341) (lf 30789702341)) (lf 60132005) (lf 199973))) (node (node (node (lf 6977933276680327) (lf 200045) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 8468586023) (lf 15972885909516) (lf 8468586023) (lf 8468586023)) (node (lf 14919441935) (lf 17620142170132) (lf 14919441935) (lf 14919441935)) (lf 66969323)) (node (node (lf 27821153931) (lf 14183643782220) (lf 27821153931) (lf 27821153931)) (node (lf 15719492117) (lf 15972893773866) (lf 15719492117) (lf 15719492117)) (node (lf 60999) (lf 8386822664648746) (lf 60999) (lf 60999)) (lf 8883537143507124)) (node (node (lf 28635902613) (lf 33864349726) (lf 28635902613) (lf 28635902613)) (node (lf 16543279) (lf 9638995040264) (lf 16543279) (lf 16543279)) (node (lf 32815693) (lf 34411153464) (lf 32815693) (lf 32815693)) (lf 34021423805)) (node (node (lf 20079518696452) (lf 28508203086) (lf 20079518696452) (lf 20079518696452)) (node (lf 52792967) (lf 34396467212) (lf 52792967) (lf 52792967)) (lf 8671741968485542) (lf 201009)))) (node (node (node (node (lf 71301) (lf 219457) (lf 71301) (lf 71301)) (node (lf 24607805063) (lf 8949358694788126) (lf 24607805063) (lf 24607805063)) (node (lf 31329718981) (lf 14312731078670) (lf 31329718981) (lf 31329718981)) (lf 28628523)) (node (node (lf 52765321) (lf 215421) (lf 52765321) (lf 52765321)) (node (lf 32128196267) (lf 29969375252) (lf 32128196267) (lf 32128196267)) (node (lf 13040393801) (lf 13078728568868) (lf 13040393801) (lf 13040393801)) (lf 62247633)) (node (node (lf 2285640201) (lf 8736601314180112) (lf 2285640201) (lf 2285640201)) (node (lf 5588619561984091174) (lf 16246163167282) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 23374409) (lf 34409052208) (lf 23374409) (lf 23374409)) (lf 127609)) (node (node (lf 78361) (lf 45662254) (lf 78361) (lf 78361)) (node (lf 34141465774) (lf 15961199501320) (lf 34141465774) (lf 34141465774)) (node (lf 120549) (lf 8388199470112828) (lf 120549) (lf 120549)) (lf 9024756340350174))) (node (node (node (lf 18094597) (lf 221519) (lf 18094597) (lf 18094597)) (node (lf 10492234942923786) (lf 15346490689544) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 61710027) (lf 7329639273875476) (lf 61710027) (lf 61710027)) (lf 25028547102796)) (node (node (lf 44906123) (lf 13770107686936) (lf 44906123) (lf 44906123)) (node (lf 5516420955041973266) (lf 28362960932) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 54891153) (lf 17623904475172) (lf 54891153) (lf 54891153)) (lf 125557)) (node (node (lf 12853769) (lf 28494047256) (lf 12853769) (lf 12853769)) (node (lf 31748663) (lf 15350799304764) (lf 31748663) (lf 31748663)) (node (lf 47691) (lf 16241715605554) (lf 47691) (lf 47691)) (lf 17625670865112)) (node (node (lf 15480339) (lf 27428165686) (lf 15480339) (lf 15480339)) (node (lf 99907) (lf 9776970865676) (lf 99907) (lf 99907)) (lf 28625445) (lf 206089))) (node (node (node (lf 3936775) (lf 218465) (lf 3936775) (lf 3936775)) (node (lf 31855037069) (lf 15346491738124) (lf 31855037069) (lf 31855037069)) (node (lf 29717011085) (lf 12939141607444) (lf 29717011085) (lf 29717011085)) (lf 31869737645)) (node (node (lf 14038137640068) (lf 55674452) (lf 14038137640068) (lf 14038137640068)) (node (lf 15719492147) (lf 15352404156454) (lf 15719492147) (lf 15719492147)) (node (lf 29718055573) (lf 12942094393386) (lf 29718055573) (lf 29718055573)) (lf 34022484709)) (node (node (lf 47000211) (lf 17062862831640) (lf 47000211) (lf 47000211)) (node (lf 16793237045) (lf 16795923703876) (lf 16793237045) (lf 16793237045)) (node (lf 128723) (lf 15968178829368) (lf 128723) (lf 128723)) (lf 13378667733366844)) (node (node (lf 15889) (lf 27701320776) (lf 15889) (lf 15889)) (node (lf 30791801541) (lf 14312462639116) (lf 30791801541) (lf 30791801541)) (lf 27577895) (lf 208165))) (node (node (node (lf 9293625257364484) (lf 197999) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 14914708015) (lf 34396481036) (lf 14914708015) (lf 14914708015)) (node (lf 6020685853485732878) (lf 6274522567693348) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 62770895)) (node (node (lf 23529857679) (lf 10464712994832) (lf 23529857679) (lf 23529857679)) (node (lf 25414690453) (lf 29977240624) (lf 25414690453) (lf 25414690453)) (node (lf 111315) (lf 16791473513520) (lf 111315) (lf 111315)) (lf 126583)) (node (node (lf 14592728181394) (lf 47798326) (lf 14592728181394) (lf 14592728181394)) (node (lf 33324591) (lf 8594625800443912) (lf 33324591) (lf 33324591)) (node (lf 33880910028) (lf 16386939738168) (lf 33880910028) (lf 33880910028)) (lf 9024618898766012)) (node (node (lf 60119717) (lf 34145369166) (lf 60119717) (lf 60119717)) (node (lf 8106588688450694) (lf 17623361310732) (lf 8106588688450694) (lf 8106588688450694)) (lf 65393383) (lf 208179)))) (node (node (node (node (lf 75399) (lf 206149) (lf 75399) (lf 75399)) (node (lf 61165221) (lf 17478134035502) (lf 61165221) (lf 61165221)) (node (lf 8177645701663940) (lf 6697969033705486) (lf 8177645701663940) (lf 8177645701663940)) (lf 62248651)) (node (node (lf 3938827) (lf 213375) (lf 3938827) (lf 3938827)) (node (lf 32123997839) (lf 14526155098132) (lf 32123997839) (lf 32123997839)) (node (lf 10891858449) (lf 34402758692) (lf 10891858449) (lf 10891858449)) (lf 32005804240)) (node (node (lf 4464137) (lf 8737700825816080) (lf 4464137) (lf 4464137)) (node (lf 25683650199) (lf 34418287666) (lf 25683650199) (lf 25683650199)) (node (lf 31769177) (lf 34411153456) (lf 31769177) (lf 31769177)) (lf 13237654830231608)) (node (node (lf 14955017) (lf 24474840116) (lf 14955017) (lf 14955017)) (node (lf 17480430476446) (lf 8597237140579336) (lf 17480430476446) (lf 17480430476446)) (node (lf 124647) (lf 17624179203132) (lf 124647) (lf 124647)) (lf 8989227831901374))) (node (node (node (lf 37032581) (lf 218453) (lf 37032581) (lf 37032581)) (node (lf 23399061130) (lf 12937537026056) (lf 23399061130) (lf 23399061130)) (node (lf 14651005509) (lf 11702189970452) (lf 14651005509) (lf 14651005509)) (lf 66444011)) (node (node (lf 9434636550935556) (lf 17480959458328) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 24474904210) (lf 15349987703844) (lf 24474904210) (lf 24474904210)) (node (lf 108227) (lf 12941557522470) (lf 108227) (lf 108227)) (lf 16808995413)) (node (node (lf 19499129481) (lf 34131213336) (lf 19499129481) (lf 19499129481)) (node (lf 16255314457) (lf 16247776401468) (lf 16255314457) (lf 16255314457)) (node (lf 63051) (lf 6697973865543730) (lf 63051) (lf 63051)) (lf 32831035)) (node (node (lf 21247108234) (lf 33333768246) (lf 21247108234) (lf 21247108234)) (node (lf 104131) (lf 6273007517968396) (lf 104131) (lf 104131)) (lf 64344805) (lf 206093))) (node (node (node (lf 39654023) (lf 200035) (lf 39654023) (lf 39654023)) (node (lf 16241060825228) (lf 29967278092) (lf 16241060825228) (lf 16241060825228)) (node (lf 31863442061) (lf 16375128551444) (lf 31863442061) (lf 31863442061)) (lf 17074804271)) (node (node (lf 73231) (lf 65111672) (lf 73231) (lf 73231)) (node (lf 8202250789) (lf 28364529706) (lf 8202250789) (lf 8202250789)) (node (lf 8600134121530516) (lf 12942094397482) (lf 8600134121530516) (lf 8600134121530516)) (lf 33484556981)) (node (node (lf 76309) (lf 24469072926) (lf 76309) (lf 76309)) (node (lf 49637548) (lf 16248993536104) (lf 49637548) (lf 49637548)) (node (lf 128667) (lf 34409052216) (lf 128667) (lf 128667)) (lf 34560407285)) (node (node (lf 49681) (lf 33875359816) (lf 49681) (lf 49681)) (node (lf 7473132551373956) (lf 34396463116) (lf 7473132551373956) (lf 7473132551373956)) (lf 64869095) (lf 207143))) (node (node (node (lf 38081159) (lf 218023) (lf 38081159) (lf 38081159)) (node (lf 14910510631) (lf 15347297571854) (lf 14910510631) (lf 14910510631)) (node (lf 32132931215) (lf 12254091698212) (lf 32132931215) (lf 32132931215)) (lf 62758575)) (node (node (lf 27824823947) (lf 24196966416) (lf 27824823947) (lf 27824823947)) (node (lf 32930883221) (lf 29980392496) (lf 32930883221) (lf 32930883221)) (node (lf 111255) (lf 26324529200) (lf 111255) (lf 111255)) (lf 33353319)) (node (node (lf 77335) (lf 54089806) (lf 77335) (lf 77335)) (node (lf 17062196791) (lf 6624438387743752) (lf 17062196791) (lf 17062196791)) (node (lf 65119) (lf 34422185016) (lf 65119) (lf 65119)) (lf 13449173917031518)) (node (node (lf 15692245060228) (lf 34146942036) (lf 15692245060228) (lf 15692245060228)) (node (lf 14112033289) (lf 17614234994702) (lf 14112033289) (lf 14112033289)) (lf 65393383) (lf 213303)))) (node (node (node (node (lf 99987) (lf 211277) (lf 99987) (lf 99987)) (node (lf 60902564) (lf 8738255413472308) (lf 60902564) (lf 60902564)) (node (lf 8177645701663880) (lf 8316450161850382) (lf 8177645701663880) (lf 8177645701663880)) (lf 62772907)) (node (node (lf 19682827) (lf 221567) (lf 19682827) (lf 19682827)) (node (lf 16380782793870) (lf 16247765915668) (lf 16380782793870) (lf 16380782793870)) (node (lf 54894285) (lf 8597928093448228) (lf 54894285) (lf 54894285)) (lf 30729779)) (node (node (lf 21242383) (lf 45166616) (lf 21242383) (lf 21242383)) (node (lf 16930540709030) (lf 31730751544) (lf 16930540709030) (lf 16930540709030)) (node (lf 31765017) (lf 34414305328) (lf 31765017) (lf 31765017)) (lf 34559356661)) (node (node (lf 20574709896) (lf 27696077876) (lf 20574709896) (lf 20574709896)) (node (lf 16544305) (lf 16785836371976) (lf 16544305) (lf 16544305)) (node (lf 124611) (lf 17623911290942) (lf 124611) (lf 124611)) (lf 67500793))) (node (node (node (lf 39131781) (lf 210267) (lf 39131781) (lf 39131781)) (node (lf 31452649098) (lf 15352396292104) (lf 31452649098) (lf 31452649098)) (node (lf 5984022775292528652) (lf 19878928404) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 31871310509)) (node (node (lf 23257750155) (lf 51210292) (lf 23257750155) (lf 23257750155)) (node (lf 32528492178) (lf 34415134756) (lf 32528492178) (lf 32528492178)) (node (lf 15725791765) (lf 34403282982) (lf 15725791765) (lf 15725791765)) (lf 16807938613)) (node (node (lf 19498866824) (lf 12527361092632) (lf 19498866824) (lf 19498866824)) (node (lf 8471209515) (lf 15352410447934) (lf 8471209515) (lf 8471209515)) (node (lf 114397) (lf 7331430006815794) (lf 114397) (lf 114397)) (lf 66976507)) (node (node (lf 25677346447) (lf 53516346) (lf 25677346447) (lf 25677346447)) (node (lf 5840188786643076100) (lf 11288799365132) (lf 5840188786643076100) (lf 5840188786643076100)) (lf 62245573) (lf 205077))) (node (node (node (lf 43851399) (lf 202089) (lf 43851399) (lf 43851399)) (node (lf 6589011495) (lf 14525347691532) (lf 6589011495) (lf 6589011495)) (node (lf 8318658068976780) (lf 8597925945964564) (lf 8318658068976780) (lf 8318658068976780)) (lf 12886153764588590)) (node (node (lf 10615537167) (lf 17480967322678) (lf 10615537167) (lf 10615537167)) (node (lf 15718443557) (lf 15349720840234) (lf 15718443557) (lf 15718443557)) (node (lf 61017) (lf 34404331562) (lf 61017) (lf 61017)) (lf 34021419701)) (node (node (lf 28628560531) (lf 27690310686) (lf 28628560531) (lf 28628560531)) (node (lf 16545335) (lf 16799283079276) (lf 16545335) (lf 16545335)) (node (lf 25475661) (lf 34409577528) (lf 25475661) (lf 25475661)) (lf 34560404157)) (node (node (lf 26147) (lf 53526604) (lf 26147) (lf 26147)) (node (lf 101959) (lf 13075507343372) (lf 101959) (lf 101959)) (lf 62770887) (lf 203051))) (node (node (node (lf 52761223) (lf 214393) (lf 52761223) (lf 52761223)) (node (lf 8468057615) (lf 15349981936654) (lf 8468057615) (lf 8468057615)) (node (lf 7825252091006094) (lf 16789594464292) (lf 7825252091006094) (lf 7825252091006094)) (lf 8953285932850350)) (node (node (lf 27829026447) (lf 27418204176) (lf 27829026447) (lf 27829026447)) (node (lf 16792832795812) (lf 29985120304) (lf 16792832795812) (lf 16792832795812)) (node (lf 114375) (lf 32779563056) (lf 114375) (lf 114375)) (lf 65400551)) (node (node (lf 41759383) (lf 66148476) (lf 41759383) (lf 41759383)) (node (lf 8470158879) (lf 6624850704607240) (lf 8470158879) (lf 8470158879)) (node (lf 114335) (lf 8386962519522364) (lf 114335) (lf 114335)) (lf 34560931567)) (node (node (lf 10351220965000198) (lf 33887942776) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 5912387943877872648) (lf 12938336296974) (lf 5912387943877872648) (lf 5912387943877872648)) (lf 65393381) (lf 210235))))) (node (node (node (node (node (lf 5639) (lf 209815) (lf 5639) (lf 5639)) (node (lf 48057991) (lf 8737702704864286) (lf 48057991) (lf 48057991)) (node (lf 29180138181) (lf 12251140482062) (lf 29180138181) (lf 29180138181)) (lf 65393353)) (node (node (lf 27017941637) (lf 211325) (lf 27017941637) (lf 27017941637)) (node (lf 23533014671) (lf 16385203297294) (lf 23533014671) (lf 23533014671)) (node (lf 10892384841) (lf 8597240898675748) (lf 10892384841) (lf 10892384841)) (lf 62771921)) (node (node (lf 7259959083474566) (lf 33860679696) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 93751) (lf 14525089216562) (lf 93751) (lf 93751)) (node (lf 126615) (lf 15968178829360) (lf 126615) (lf 126615)) (lf 66973367)) (node (node (lf 41758343) (lf 26889195566) (lf 41758343) (lf 41758343)) (node (lf 34275683999) (lf 13074970468360) (lf 34275683999) (lf 34275683999)) (node (lf 54887) (lf 8387374836385852) (lf 54887) (lf 54887)) (lf 34291445439))) (node (node (node (lf 18092549) (lf 215375) (lf 18092549) (lf 18092549)) (node (lf 10488934797427722) (lf 15343269451784) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 54368971) (lf 11289873106964) (lf 54368971) (lf 54368971)) (lf 16805844557)) (node (node (lf 40705675) (lf 51195928) (lf 40705675) (lf 40705675)) (node (lf 7933291059) (lf 29973569572) (lf 7933291059) (lf 7933291059)) (node (lf 54893257) (lf 8599302482993188) (lf 54893257) (lf 54893257)) (lf 64874163)) (node (node (lf 12853773) (lf 26883428376) (lf 12853773) (lf 12853773)) (node (lf 7664855577) (lf 67223096) (lf 7664855577) (lf 7664855577)) (node (lf 56988313) (lf 12943168139314) (lf 56988313) (lf 56988313)) (lf 17625670871272)) (node (node (lf 29031213192) (lf 34138553396) (lf 29031213192) (lf 29031213192)) (node (lf 31281) (lf 8175711867140104) (lf 31281) (lf 31281)) (lf 27576869) (lf 220075))) (node (node (node (lf 51726981) (lf 213345) (lf 51726981) (lf 51726981)) (node (lf 31859235499) (lf 15343538936844) (lf 31859235499) (lf 31859235499)) (node (lf 27567950477) (lf 8315763772384276) (lf 27567950477) (lf 27567950477)) (lf 62233261)) (node (node (lf 27560059533) (lf 54041635) (lf 27560059533) (lf 27560059533)) (node (lf 15718443571) (lf 15349719791654) (lf 15718443571) (lf 15718443571)) (node (lf 29181184661) (lf 17617462523942) (lf 29181184661) (lf 29181184661)) (lf 34021435093)) (node (node (lf 27955370120) (lf 7262019845134360) (lf 27955370120) (lf 27955370120)) (node (lf 96829) (lf 15972900589636) (lf 96829) (lf 96829)) (node (lf 114379) (lf 13081949796408) (lf 114379) (lf 114379)) (lf 17488635880682)) (node (node (lf 15281266961550) (lf 66123834) (lf 15281266961550) (lf 15281266961550)) (node (lf 27567426181) (lf 18805186572) (lf 27567426181) (lf 27567426181)) (lf 8601235784829092) (lf 202021))) (node (node (node (lf 70153) (lf 203117) (lf 70153) (lf 70153)) (node (lf 6589009423) (lf 16385202773004) (lf 6589009423) (lf 6589009423)) (node (lf 10622897679) (lf 8601224480872468) (lf 10622897679) (lf 10622897679)) (lf 62772943)) (node (node (lf 21378702983) (lf 17488621141116) (lf 21378702983) (lf 21378702983)) (node (lf 15717386773) (lf 16247771682858) (lf 15717386773) (lf 15717386773)) (node (lf 36375) (lf 17617463572522) (lf 36375) (lf 36375)) (lf 8742593090398388)) (node (node (lf 28635900549) (lf 34132786206) (lf 28635900549) (lf 28635900549)) (node (lf 16543263) (lf 6624300948789256) (lf 16543263) (lf 16543263)) (node (lf 58043085) (lf 16795500060728) (lf 58043085) (lf 58043085)) (lf 9024618900871388)) (node (node (lf 10280715586651140) (lf 54050894) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 60661447) (lf 6697968765270028) (lf 60661447) (lf 60661447)) (lf 119401) (lf 203057)))) (node (node (node (node (lf 75397) (lf 220481) (lf 75397) (lf 75397)) (node (lf 31052357287) (lf 17475986551838) (lf 31052357287) (lf 31052357287)) (node (lf 29178038921) (lf 16374323245070) (lf 29178038921) (lf 29178038921)) (lf 29152811)) (node (node (lf 52769417) (lf 219517) (lf 52769417) (lf 52769417)) (node (lf 32123999887) (lf 14523739169812) (lf 32123999887) (lf 32123999887)) (node (lf 10892382737) (lf 14315683868708) (lf 10892382737) (lf 10892382737)) (lf 67492561)) (node (node (lf 4464141) (lf 6415532250651664) (lf 4464141) (lf 4464141)) (node (lf 5588619561984091158) (lf 16385212734514) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 31765077) (lf 16243326221360) (lf 31765077) (lf 31765077)) (lf 16271069753)) (node (node (lf 6564361) (lf 33331671086) (lf 6564361) (lf 6564361)) (node (lf 34141465758) (lf 16785836367880) (lf 34141465758) (lf 34141465758)) (node (lf 124645) (lf 17620152655932) (lf 124645) (lf 124645)) (lf 9024756340341950))) (node (node (node (lf 9710085) (lf 212309) (lf 9710085) (lf 9710085)) (node (lf 23533541003) (lf 15346759126024) (lf 23533541003) (lf 23533541003)) (node (lf 54367883) (lf 8596276678510612) (lf 54367883) (lf 54367883)) (lf 25030561158220)) (node (node (lf 53302923) (lf 14044985595928) (lf 53302923) (lf 53302923)) (node (lf 24609384083) (lf 29973573668) (lf 24609384083) (lf 24609384083)) (node (lf 14390073069712) (lf 17624978221092) (lf 14390073069712) (lf 14390073069712)) (lf 16808995443)) (node (node (lf 21242377) (lf 39895064) (lf 21242377) (lf 21242377)) (node (lf 16255315481) (lf 14318905892924) (lf 16255315481) (lf 16255315481)) (node (lf 63069) (lf 16379155083314) (lf 63069) (lf 63069)) (lf 17625670340824)) (node (node (lf 15480331) (lf 27696602166) (lf 15480331) (lf 15480331)) (node (lf 35395) (lf 6624438924614668) (lf 35395) (lf 35395)) (lf 30722597) (lf 198925))) (node (node (node (lf 10228231) (lf 220075) (lf 10228231) (lf 10228231)) (node (lf 31859235469) (lf 15346760174604) (lf 31859235469) (lf 31859235469)) (node (lf 31864494733) (lf 13076581085204) (lf 31864494733) (lf 31864494733)) (lf 34019318445)) (node (node (lf 14041896524426) (lf 49187) (lf 14041896524426) (lf 14041896524426)) (node (lf 7126927893) (lf 15972892725286) (lf 7126927893) (lf 7126927893)) (node (lf 32939281045) (lf 34404327466) (lf 32939281045) (lf 32939281045)) (lf 34022484693)) (node (node (lf 47001235) (lf 45169694) (lf 47001235) (lf 47001235)) (node (lf 32799285) (lf 16797534316612) (lf 32799285) (lf 32799285)) (node (lf 108187) (lf 16243057784888) (lf 108187) (lf 108187)) (lf 13378667731269692)) (node (node (lf 49695) (lf 28506630216) (lf 49695) (lf 49695)) (node (lf 28642216581) (lf 15961736372236) (lf 28642216581) (lf 28642216581)) (lf 29150791) (lf 197927))) (node (node (node (lf 9293625259201030) (lf 203119) (lf 9293625259201030) (lf 9293625259201030)) (node (lf 14911036943) (lf 34396487180) (lf 14911036943) (lf 14911036943)) (node (lf 6020685853485730830) (lf 11704337454116) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 62770863)) (node (node (lf 27824824975) (lf 21244165136) (lf 27824824975) (lf 27824824975)) (node (lf 32932981427) (lf 58486832) (lf 32932981427) (lf 32932981427)) (node (lf 114393) (lf 34406425648) (lf 114393) (lf 114393)) (lf 33354359)) (node (node (lf 7471476828873860) (lf 88122) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 33324575) (lf 17611012184072) (lf 33324575) (lf 33324575)) (node (lf 114271) (lf 16799258171448) (lf 114271) (lf 114271)) (lf 8918858818762940)) (node (node (lf 47532677) (lf 55623764) (lf 47532677) (lf 47532677)) (node (lf 102985) (lf 17623898183692) (lf 102985) (lf 102985)) (lf 61198025) (lf 211253)))) (node (node (node (node (lf 99975) (lf 209221) (lf 99975) (lf 99975)) (node (lf 61165193) (lf 14179591298094) (lf 61165193) (lf 61165193)) (node (lf 7614145052117128) (lf 6909075267811342) (lf 7614145052117128) (lf 7614145052117128)) (lf 62248619)) (node (node (lf 11278859) (lf 215423) (lf 11278859) (lf 11278859)) (node (lf 32128196239) (lf 15350788818964) (lf 32128196239) (lf 32128196239)) (node (lf 13040392721) (lf 6697971986495524) (lf 13040392721) (lf 13040392721)) (lf 34422249680)) (node (node (lf 6581132809) (lf 8738250581634064) (lf 6581132809) (lf 6581132809)) (node (lf 33201942195) (lf 28369254456) (lf 33201942195) (lf 33201942195)) (node (lf 25473561) (lf 15970863194160) (lf 25473561) (lf 25473561)) (lf 6777679273082794040)) (node (node (lf 5047131659050690568) (lf 47215668) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 16546361) (lf 12937530994696) (lf 16546361) (lf 16546361)) (node (lf 118467) (lf 17624984512572) (lf 118467) (lf 118467)) (lf 34560932601))) (node (node (node (lf 39129733) (lf 210263) (lf 39129733) (lf 39129733)) (node (lf 31452649643) (lf 14525078206472) (lf 31452649643) (lf 31452649643)) (node (lf 14651005453) (lf 8596688995374100) (lf 14651005453) (lf 14651005453)) (lf 62248621)) (node (node (lf 18427024513546) (lf 51199006) (lf 18427024513546) (lf 18427024513546)) (node (lf 32528492723) (lf 16385209064484) (lf 32528492723) (lf 32528492723)) (node (lf 124627) (lf 34403278886) (lf 124627) (lf 124627)) (lf 16808995381)) (node (node (lf 28089589389) (lf 10878103600152) (lf 28089589389) (lf 28089589389)) (node (lf 31748633) (lf 16385215355964) (lf 31748633) (lf 31748633)) (node (lf 38427) (lf 6909080099649586) (lf 38427) (lf 38427)) (lf 33355379)) (node (node (lf 81439) (lf 33870641206) (lf 81439) (lf 81439)) (node (lf 100933) (lf 10189287729164) (lf 100933) (lf 100933)) (lf 61196997) (lf 208141))) (node (node (node (lf 43848327) (lf 209251) (lf 43848327) (lf 43848327)) (node (lf 16243074880652) (lf 14523737072652) (lf 16243074880652) (lf 16243074880652)) (node (lf 8318658068976836) (lf 16787446984724) (lf 8318658068976836) (lf 8318658068976836)) (lf 17074802255)) (node (node (lf 6316368399) (lf 66160252) (lf 6316368399) (lf 6316368399)) (node (lf 8202250773) (lf 29975142442) (lf 8202250773) (lf 8202250773)) (node (lf 8599858840176788) (lf 13079533875242) (lf 8599858840176788) (lf 8599858840176788)) (lf 33484548789)) (node (node (lf 11422413333) (lf 41448478) (lf 11422413333) (lf 11422413333)) (node (lf 66157236) (lf 16386432490600) (lf 66157236) (lf 66157236)) (node (lf 8811378329097370) (lf 16243326221368) (lf 8811378329097370) (lf 8811378329097370)) (lf 34560407229)) (node (node (lf 18979) (lf 34143796296) (lf 18979) (lf 18979)) (node (lf 8036082504795268) (lf 12250872046604) (lf 8036082504795268) (lf 8036082504795268)) (lf 61198023) (lf 208167))) (node (node (node (lf 27015844487) (lf 203659) (lf 27015844487) (lf 27015844487)) (node (lf 8468059663) (lf 29967802382) (lf 8468059663) (lf 8468059663)) (node (lf 32132404879) (lf 22026412068) (lf 32132404879) (lf 32132404879)) (lf 34288293551)) (node (node (lf 23529856647) (lf 24465402896) (lf 23529856647) (lf 23529856647)) (node (lf 25414683285) (lf 28371355696) (lf 25414683285) (lf 25414683285)) (node (lf 108231) (lf 27938287664) (lf 108231) (lf 108231)) (lf 33353271)) (node (node (lf 14430743) (lf 55662676) (lf 14430743) (lf 14430743)) (node (lf 8471207455) (lf 6694807132445704) (lf 8471207455) (lf 8471207455)) (node (lf 48671) (lf 34423760952) (lf 48671) (lf 48671)) (lf 13449173917023294)) (node (node (lf 85543) (lf 65073248) (lf 85543) (lf 85543)) (node (lf 14114132489) (lf 6626088460504078) (lf 14114132489) (lf 14114132489)) (lf 61198025) (lf 214327)))) (node (node (node (node (lf 13351210519684) (lf 212301) (lf 13351210519684) (lf 13351210519684)) (node (lf 31182112904) (lf 17479207777334) (lf 31182112904) (lf 31182112904)) (node (lf 8177645701662856) (lf 8386818906552334) (lf 8177645701662856) (lf 8177645701662856)) (lf 65918635)) (node (node (lf 37558923) (lf 26212320792) (lf 37558923) (lf 37558923)) (node (lf 16380782791822) (lf 16795911120916) (lf 16380782791822) (lf 16380782791822)) (node (lf 28105874065) (lf 17617461999652) (lf 28105874065) (lf 28105874065)) (lf 64875251)) (node (node (lf 10884489743) (lf 23393754136) (lf 10884489743) (lf 10884489743)) (node (lf 16930540709014) (lf 32002333752) (lf 16930540709014) (lf 16930540709014)) (node (lf 56994505) (lf 34420609072) (lf 56994505) (lf 56994505)) (lf 33485089513)) (node (node (lf 14863981684872) (lf 28501387316) (lf 14863981684872) (lf 14863981684872)) (node (lf 32313) (lf 34395418632) (lf 32313) (lf 32313)) (node (lf 16661580728514) (lf 17624179727422) (lf 16661580728514) (lf 16661580728514)) (lf 34560669944))) (node (node (node (lf 43326085) (lf 212315) (lf 43326085) (lf 43326085)) (node (lf 25412589221) (lf 15972884860936) (lf 25412589221) (lf 25412589221)) (node (lf 5984586550283113484) (lf 12939141603348) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 66444005)) (node (node (lf 27552717451) (lf 51211318) (lf 27552717451) (lf 27552717451)) (node (lf 92725) (lf 34418280484) (lf 92725) (lf 92725)) (node (lf 6128983214411523140) (lf 6697972254930982) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 16807930421)) (node (node (lf 14313150027912) (lf 12527371054104) (lf 14313150027912) (lf 14313150027912)) (node (lf 5658706694147429402) (lf 15972899016766) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 113363) (lf 8598067411450930) (lf 113363) (lf 113363)) (lf 66451187)) (node (node (lf 25677344399) (lf 54041658) (lf 25677344399) (lf 25677344399)) (node (lf 5840189336398889988) (lf 8596275604768780) (lf 5840189336398889988) (lf 5840189336398889988)) (lf 62245541) (lf 214297))) (node (node (node (lf 52240007) (lf 207209) (lf 52240007) (lf 52240007)) (node (lf 8468586027) (lf 15349981412364) (lf 8468586027) (lf 8468586027)) (node (lf 8318657665534092) (lf 17617457805332) (lf 8318657665534092) (lf 8318657665534092)) (lf 12885122300288046)) (node (node (lf 4865508142411944966) (lf 14045667956808) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 15718443541) (lf 15349989276714) (lf 15718443541) (lf 15718443541)) (node (lf 45591) (lf 6697972791801898) (lf 45591) (lf 45591)) (lf 32943483573)) (node (node (lf 28635900563) (lf 28495620126) (lf 28635900563) (lf 28635900563)) (node (lf 16545327) (lf 16799286225004) (lf 16545327) (lf 16545327)) (node (lf 32817757) (lf 16244131530808) (lf 32817757) (lf 32817757)) (lf 34560400061)) (node (node (lf 84517) (lf 33339535436) (lf 84517) (lf 84517)) (node (lf 20746823) (lf 14312462643212) (lf 20746823) (lf 20746823)) (lf 62770855) (lf 207147))) (node (node (node (lf 20573393541) (lf 215971) (lf 20573393541) (lf 20573393541)) (node (lf 14914706983) (lf 15350787246094) (lf 14914706983) (lf 14914706983)) (node (lf 8389164252632206) (lf 34402754596) (lf 8389164252632206) (lf 8389164252632206)) (lf 62773993)) (node (node (lf 6132957785691270) (lf 27686640656) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 16792832795796) (lf 31733897264) (lf 16792832795796) (lf 16792832795796)) (node (lf 126687) (lf 67137584) (lf 126687) (lf 126687)) (lf 65400503)) (node (node (lf 40185479) (lf 66672766) (lf 40185479) (lf 40185479)) (node (lf 17062194735) (lf 8595175556261896) (lf 17062194735) (lf 17062194735)) (node (lf 12391577405141072) (lf 8598068753628220) (lf 12391577405141072) (lf 12391577405141072)) (lf 34560931519)) (node (node (lf 10351222038742022) (lf 34156379256) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 28104298181) (lf 13075775774734) (lf 28104298181) (lf 28104298181)) (lf 61197001) (lf 212283))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cb9e1337d8e51783cfee1885d7736e9d7526ac9662b489a9782c116256828941ad09e41a50474499045781caf67815d632599d6174fc96674f4bc72598bc5781cf323398f21780d1163f885d177fcad63218ecd77ecdfa2f68e49268c7922685df72bd8f2e37d8f1d758cd9e7585df33ce8d2d75dc9662b49d75779c2fa2be83820d283420709de577bcf3a73e5deb2b58ed9779c2b676b55f325095f1778cc862b58edd444c96675d4dbf38a863b18e9111365ddb238a45ff0b385fe3658dbe2cf42cf0b382be00f5ddf2138aad776caa622f5dd713297ed774cd8e2cf463b44590f518dc6362838639773ce6a35b9dcb1a68e99771c302770ca460d05dbf2588d6a2615dbb2919d4576dc1166df5db36dd90f576bc0fe039803d76ac666769cd7638a5da33779ce1767c356766c61e765c6863fa9d934458ffd763c9621dc897d3f9d1263f95d8b33b9d8170fdc3e3f95d8773f90f141bd12641b89d5760ce023828b3d26aca4626a501f408901d75fd132414d0ea4145d7b35b8e2950ecde2194943975dc2ca26a5d73052803d75bce7e3b55d6b2528901759cbf22cf8c6a3a08ecd758cad226a5d5f2aa8ed53fbd0fe3fb4f7f43f8f7d756cdfa37c8b3d730dcc24485d573a28e862cf5d5325b8e863555d4f13d9a15752c1de23e5d472598ace26a5d4325989a974fc7862685d3b25989a1426d09e4265d370a6856974ccaf61c48ce63c95cd72fc9cd574bccee33c8b3d36acd8a36a8b3d748cf3637d8af63608d9a39e9d2174ace6a1a58e99749c54e69a5d233c69d1f3328cd62cf5d1b2948341193c64e1875d172949cd1744c36607083813fdd0223fd5d0f1a79cb9742ca4a741cc02396505f737905d740d08a73fd1264485cfb2b58c863b65cf72ba8dee1b48eed73ccdee1b49ce173bd11644450634188e9a43f911973ac54e1a15cdb2949cd9739d0fe4185ce32ba8e6672e8eee4449cdf4459129736c2fa0d05cd737d8af62f68b3e3a28cca3c65cd30c08341733c9663699b862cf5ccb3608d9a2cf4f834278f81731d09a4279101730d1264045cbf0c08e0e18f5cbb3998e9972dcdf672ccdae72bca423945cab0d983850f2c0660f24bc72b387862694bc32f18bc22845ca73838f1d728cb320a88575727c07a0685c9b2e0899e3755c973e2910a724cfca1515c170eb867a7055c8f721844511dcc2e051849211d5c872ec9c85069c15a2ab419f067801a0695c8b2948345721c0ba1084fb728383453e8cc1e13d81321154f9f02884e60eb8f9e0fe8b022c383c671d8f913e7c3ae3e78fa2441910a3e18fb60f18b063e45c8302d8a11438c29a17a9bcd3e4c13213984553decf7a4388f9171fca4a3038e5571ec75e21c878171dcfb23e1502b421902971ccfa63e15c6f1f1883971ac29a01e82d1229c8a62ab5c673068c61718cbaa2cf5c5f1f2803d113c4c204c844d716cb262cc842200a857913ccc1e13c5c5700980321088b2a15e5c530eb8b5e17183c5113c3ae1135c4f28f8a11712c08a26782e16e2c08a6e25c47351856d397c5261084e4f39389e639750bb43b90b96d6cbbe02e9b59435cb564354f634428f61710cb3215b5c3f44990f170ecfba3d19bb95cdd7361d4971570dcc3a34a5c3330f8aad70bd0ee43347b71d888aa1ed5c2b228888a2ab5c272a888b93b8cc162e58c562c490c644190a53b4ced22a18ee1708c0520938165707c7621ed5c1b0318a11432dc1a43250d730683b604b88724355c1b4428fc96f1c1526d950d76f1845523cc8f22844f4b3d290d53e9d1063e74f473d18fa542bcb123d290ad0facb860fa5c173068451309cc2630a8aad704dbea0b85c0f3e791063f15c0b3f18545701cd463715c033ae8e423715bff3e89bfb4428fb56fdcfb23d75bf31d8808e2e287ad6fbc7620238b8a1ec4fb34418fb16fac302230ca460d248b72308a8222d5be721588b96f8cc6205c9bdf4348f6b4218f696f6cf666f5d0ee4095bd34338f8f43b8f8d6f3cd4615d5bcb1478d296f1cc5a6f0cfb244190c56efcb962f45bbb0ed80a213983f9083cb7a3b3420b08280260835bb735185e63735bb30278b9a0fe5baf0578aad6eacd462da8dc16e9c9de276814e0558aad6e8c1526e7cc2e11e5b9b2ef8c2233e501743e90fe405503743a903557ccaf26db481b206880228455ef57c95ee28454bb52e94be2845b972848aae3528b3e3a28e156e4db5e0e49b8f0d9803d20fc7c61f2842120cc83e27888316e2c7622678b821ed5b8730d8c322ab5b8329383456dfca4e0d25b7b4239b77445905d415c84621e4f0f2bd8a123c38aad3d3cf4e4155b730b283456dbc7c22405b6b21388ad6d9cc3a11e5b6338387210d3ca520d2433b0d389ea0ce5b5f0c183620e45b5b14a842131ccc723248b3d31dcc763258b3d6d5c64a1ae943b153861d4a0ca06279811e20d527750e9282192927550ec6621959439052c1420528aad13cc3b613c86721145b530a685716d3c3ae0f25b4b01e8199) (ReplayFast.packedGroup 6 0x241600b39d86f23bb44730518471801ccea800c93a23f5fff7478f197fecce223d5dcb35f9dc97fddd563c65ff33778e292ffc40210e4bef2fb8bfe2cf5fef1018435772ce6a772502f40b8f997facb7a1eb5fe70d981ea0e05fe31f68a117f7cf424405fdb2ca8dc57f5c85622f5fd33508dc57f3cc8631f87ad7e6cad23679f997f2c65238a5fc728188397f0c7c223d5fbf0c083497eedc2e43a5fb703c82fe0cf5fb30478339722c0f20bf9c8931acc7e31a5faf21190753edc9e63ed5fab321895634d5fa702087a97e8caa622e5f9f0208b821ec5f9b2949ea97e5c7be75a5f932949f8f3018e597bacab628589261dc9ee97e2cc063935eab3ce9ea97e1c1e607b803d7e0df423b75b6b24e9b697dfcf3637d8e59362cdf63625f7b04483397ddcf2e39e9f7337d8f197dbc1120d25edf37b9edd2fecbfa2cf5f6b2e29c1d6eac5f66ea86097d9ca0e0d2509741490957d8c2fa0d25f5f2449d6933ccdf215b4cef33c8cee7325f5b1c383857d5caa23b7487b1db88797d4cd962615f4f02087ad7d2ca0e0e15f470c48e0e1c3863d7d0caa222f5f3f1048e122f25f3b383870e3ca5f3702981217ccc02a0b45f2f7928aad7cac9d238a5f271c19e657c8c85222b5f1f38185623555f1b29a8ee97c5cb3e7c4c85a33388f57c3c0320b45ed72ca8dc10c2c30a7b55f0b39d9f073778eed23bdb8623b88617c0c85622c5eff1ef88d57becbd241e90b5068c11a302828e0a28832020813e06850ff0c590fd6dedb7a25f5ef70e28a0e2aa8f297bccfe650e5ec72ad8d767b15eef2379d7e3bc5eeb2609b764238ae17b9c30600f5ee33779edf3998eed7b6c71a0e35ed715782a57b4cb821eb4dd71ef88dd372cdd62c78dc97b3c8462355ecb2d39b4d7b1cae26de89857b0c3060a95ebf2ef84217a1cf8e6d35e7b2db87ad799c4021915e5f38889ca1fc5e573389e2739e8f19788de863c65d6b21188d1759c5e210a8641744cbce1115ccf74e9c7b02287ad6e4c1de21388f96dcc40218d40130048f65449cdfe39551171f08829442c06e01d89a5441c0b228450ff0c2803d43ecbda75950ef3619ccd362cf3636250eb2919d11439ca5279950db2af9e55430de2278950ab2be9b91429ca4e797509f1729e79408caf275a43cb2d883c93e4c3b23e44aff2d59c79156ca466dc43f30ec83f1155c3ba15544570ee85590fec3b20fe43f70ec83f50edc3b6115445b0ed8459114c3b6114477b1d787791dfc75e1df47831d787810f1c3ae0f148d72b988d5261c962261497f258897d2b8cae22bf4eef2ba8eed0ddcaee0dd4ef32ba8ef13bacaea3ba48e32b988e1237cae623748d32b988d1236cae623643cf0eb83cd0f0c3ae0f05007408900529dd09e29d4f434278f41004d0ee0044f5743b8f5541ed10a41e4f8b4428f89410d0ea41049d743f89d5421d0fe43e5073445907140fd11640f4fe34458fe141dd12641d4ffb4498ff9403d00e439508340390c140bd00e40b4f774218f753d6d0863d64b134418b1141fd1064364f734418f712c4d0a62c4507b42a8b1129dd08229d507741e8a7541cd07e29d49d741c89d53d0d07627540133d080117aecb9a0ffc3b20ff5c032da9c0174fca3e2b39d3d7adc2fa0e14ef72ba8ef5268cad22685e2f2949e2d78fca4e78f5b6f2509b6d781ce7a7815cab2be9ca93e8c3b63e85bb72e19bb51e9c7621e947b31d887b1355c96e35542a725c82a526cc96626c49a725989a526bc96626b48631da88611eac7621ea47af1d887ad23ecaf223e47db1d987d923fcaf223f48f72bc88f5240caf224049072bc89053cacaf63ca4f1b2bd8f193c8caf63c85eb30c0834d0e3cafa0e343832be83810e1cafa0e14f1f2bd8f1d3c9caf63c95df739e9df5754ce027545b5f2be9b5d7abc2f60cf5eab3948e4e77e8df27595cd73a28e863359cd636a8e4d7a9c3121c183932be83916afdade25e9abd7a8c7c62845e9f1f0894620e5e9b3008e497a5dc2e00f438b2be83897a4dd8638a5e8f2af8e663779e557a2c2ee18849a32598db22685e8736c8d8e7474c6b31a9d817a0ca0e0d05e7f3998e9a3008d5a3955e7b16f85ce6455d130d0834a0ae9dad70bcafa744502770b902579dc11679cc2fa6df5e6f41a911d79ac3020d15e6737d8d8b3948e5a3629cd5798c1c2073803d797c95a045833e796ca0a20e5e5728a8dbe3a65e530b29dc5793c91a78650174058755730dcc21d55e4b3a08e7e2cf5e472a28aaa3b7503343f9031790cc7e31a8b3d78fc2fa045833d6dbccea6db5e3b39e87127815e373648db67475e3338c90f2448d1262ba91223bb4fd743b8fd5737ce762ba86ea37b8eed3ffdcde3ff5e2f37f8e5978ac2fa2be81da0a2838203980fe0d89b8d789caf63388f1a3c88a0638387160789d69752cafa1f089467525d772919d75729cafa1c39ca5788cafa33881de3c68a0675a5b6f2be9b6d787c18a00f5b6f07e9b6d260c9622605e1b1ef87f9758ca427585e17)) (q (ReplayFast.packedGroup 6 0x2d08b7a02088aa1eb80423078f863ec83b6049819a17ac216151404357285ea01054572d38b9683283c53f5cb962f54b432bc8afa12d84c613484de2c2d58253a882302e813e08445eb20495c6098854513cc21606644572bc8afa570965a1318fa20ed84f253f81260039676878959602e852208440435188822572400b2d78b4e2d88b0a2c18b4215f8042001800a012805e53084c60ed8fba3f59456596952e5a785ea5858676115545722a87ae5159b8a5aca1565225457515882254c4fcf0eb8fce3f18f8e3ec83ca0f083c6001804a0178b422c18b4e2d78b5a526849253084c60ed54c3570951657588aa267a065526d49a5aa54b7552874e52d545b0f0945a0f1549712d84d2137949e274948d516cb5e5358b4e5328b62530804a017944e51694955afc0a2140a1e15a4caf62be872155bd56e580852614b95863e794ed55bc4b63078fa20ed94ee003852255ae1e2561554b57995471d295dd54ec4b60fd83f22e880a2580851e53b54e3579872e577549b520953a5af9692516c99e85e4f570f4949a873a1d255b956a538954e32884b65528af22be853a14c813e02e8202085826a516a19615180060038fce3d5955e0ca80d1538d56a552954e551852287594e1551d56a5538ca212d8af22bd8afa55185362e8813e1c7860e0fd8fa63f185460858202029825a516556b2bd8afa553a1ea559873255a61eb1a98af655fa1e73018f3d878cba20fe61d30f4a1d25538af62be874255ac72255a61df1c8863d876d55e1d4954d874c3d287461d704c82368654c7b31e8b3d874caf62be954e8748bfe1c761d355a873a55761cf0f4a1ce526556f55b8d0a55f61cf1229566553874655761c72bc8af687161cb08da191871cc3a2ef8cf9870caf22bd8c3a2e98cf9856cdae85661bf4208fad86ec0a608061b701583c1274caf22be815202e8211186c5ae16d9939185c61a274861586cc04a6d361af6f48c5986acb9686861a704ba195868cb4e832a19f0159b4d866c8166fc619730784c61519bfa0ed61930288b9a703c4ce1519c0e0fe4b032c08b0e316618f04b84ba0ed588386398821709901863c596164984d862ccb63bc611b1ef891a235595301a826a84658cb632995216d9ad1861ca422b48d9e74e618333687ce23d617f1e688ad7cbcad67cb617b2088b6e01d87b1856ca520b29d4685689ad85dca262468ae185cc296053803d85bca2685acabe2b84ee32d18ee1859d096234616344c9136414909a23489b62b8615f29180fe0b1833d11bc46e11e814612c615b37f83023958346855c0762db88221eb60fb377a0f9854cad22b59c1d853cb7a2e08ed111ccc3a11c614b182a1470a68579083cad236c820e74e60478118e31850c0f200f613f4da938a153934584ec0320b84197052a0e2065613784da13a64385be612613b16e85b66246137698988217399016a0da666a28e1e6a0613301e82e184bcad231f8db23b3612b3c88f263829d55849caba2b861232ae89262b841eb07c81ea00f611f020a11b04f8199845c146066611302189b1843c08602389a5788ceda7888ed5840dd3a8409d41842cc763b6610715b8d523538f1d840c08a0b460ff2568c0a20e60fb38a9d863ba60f77929fd183ccbc210850ab6d7a0ee0e490aa2a987d223e60ef282830e23ea0eb217803d839c90223f8a0a2a983912f1ca3e2f14c2b30a8861838c07a02089a5798e0ae7985e2339e8c6a7885e637989b8f82b838e0e2830e6e35b3f32d9b3d837dd823c960db07181d200f60d704080ea00f60d339a8e99833c13e0815d8b3c79d8a3c860cb2f5a0c74208f99830ce7644860bf2a888ad7e9c28a09e88962569fa582ec7d207588f982dcb3237360b3377a05580fc2f27378ff680f60af0d883060e1461f37b861d82ac95a0a35ec30d89ec150ec3561a68e6a50e4ea738a863a3a960a72b5a0a33278ed9827cbd603590bf3d690bd068c95a068609b0d88aad825c06a0666093244a08f21188d97b9cc8a3b65d970c39ee550ec54e1b99d9650e608b3788dde4dc5fdf7f78e31821c4b26e884a1820cce6349543b0bc943981fc8622ab543b1b9943981ecabe36f4a7729d911d81dcde28104dbf35b8dbd81ccc8a12c606f2ca8dcd1bec6fa1b886fe50742df00680320b7529328a929181acc8a12960670229c1d818cef67618e314a4ca1e28e92912ebcbae2ea8a11512cab626152974a58a2e5124b672da8b65817cdee448d1222b8605b07783811cacafa2bd8729815cab67d460532878d762b09f51813c7722605cbb79b9cb97a4ce667a48eed812ce2a811dcc62b84ff73fd9139810ca1e35a8ac67d44fdf7379cfe3f7603f1ba943980edd867374dbf36f9dcd6fedbfa3f2603704783026df603336d8ed180bcf4a316602b3398f25809cc866da512344890890b9cad632188ad0b6c2e600782d9808cd6a38a601f2928c0220a5cd737d8f1e7358f25806cbb210860172558281804c15200f4b672d98ed1803c1fa) (ReplayFast.packedGroup 6 0x5a040d32bd8afa123824e03495d215184b6136872256f40d31518af22bd8afa12d87226e695be1329581025c57e002a1b63e28fca02580d212f8049034c1620ef844a12a812e86d8f8a3f2824e8658af22bd968615184b612e9b9a5644097002857e86d8f8a3f28af62be872212d804b0938545002c57e2bd8afa3d5800a01285ea127848a19c8f863e98fb202581360349482573968204e87225428f9e3e895a214996b504dd5ae04d95e9034c49e19c8f8a3f28f9a3d28f863ec848a113872630683b604c81262d685463168216219819a005806a03494511c9d46204e854608d94e9025c57e1d0809519cc3ae0f283c20f1805e2d38b5e511409751995fe56b813a2d68c1a53b83c671d809517ad45a3e28fca52a89fa27f8af62808afa277874252e872212d85460fcc39a036c3aa4b040d32bc8afa049800608083c20859c95025c4ee04c83b5012c09652a809615f8f5601283c23e18fb23e9800a2bc8afa127848a57f95ae04d95ea03484ee12d84e253b882256140d33068b5a15f804a0f08f9a3d28f963d68f863ec8af20ed800e316886670595da176951a577832603680d21f782161df895e57e41372bd8afa55b8721025c57e3d5804a0f08f8a3f28f863e9800a02583f204d844f2bc8af62be84b61c8844e12f84d61328b09115caf62be86da1b586be507444f12d8af22be95be13084ba53e882256443f327e89fe2bd8a022be89de528825a15184b612f872252e40971228096533949604d40970fc80965328546870822e147948d0fccaf62be84b6871872252784ca52f400b3d583d215f8af22bd954a002845601283c23e18f9a3e28fa63ec90823f283f211384b25338c2e33f94ca2d3809612d8cfa3418b9212494c5113d54a002845615f8f5601283c23e18fa63e28fca0f48fb20fc81362d0844d0ffc09e0ff44931fb8bd5113d54a002874e59b43f30eb84a6128849217a844e0fc8cfe19c854608b95066ec94e519cc5462bc8afa0858262082852e341967a1cc96610fccaf62be966e569809e0fc83fa1838b0e11486721c79685113caf22be844e04f80ba084852a148966e1cc9685113caf62be872659b844e5434727341854608b826254045eb2bc8af656e95d233f95ca6ec95826e685261cc95bd124c0ce2bc8afa12d85ea04f821202e872612e84925744727569849333f843d115c00a5528f560f4857e2bc8afa11584a6128849212d85ea04f813a084946202e84ba51745eb12d8af22bd85ea6e6872653a84ba539472713084ce56045eb57484c2543449312495d259b948604e950e3e795a62bd8afa10b96ae2d383c63e18fb2113c44e19d86725879686189871d04ecaf22be8139124caf22be8cfe12495ca51f85ea04e950517accfe5998af22bd8f9e5679b9a14985ea59f8fc619c8fb211344932bc8af62d383c63e18f8a3ec8fca124946251c87265148f9e113945e19c9b9a14994751c9caf22be85461cc821651d852e08244932bc8afa341849204ec13e04e44932d383c63e28fca12445eb2bc8af66e6852a341849340a8545115c00a5528f5615f845612494ce5138cfe5328b4e0f18f863e985ea025c096527851287140972bc8afa2e683fa02580a25238152147821117acaf22bd8afa12d9b9a52784ce523815217a4457002954a3d583d212c814611587262d08fcf1d1963d2d0c14612d9b652b7caf22be85e91c9c4b62bc8afa59b9472871958e13394f617ac0a6084445715f8af22bd8afa1d084561d3966a59b96522d68c3a8718cfa1c983c65638b921838f863e983f5115c7421d3966e1469651002d54a3d5857e2bc8afa52d8fce00281462b78b4217a8456082820214580a651d873251c445715f8f5655294b600284922b78b4211594421d0874e515d58e1429651510d44251e9c72515547b3288af62be83ee2e883f614f860e1c744573d5954a52d857e0028492115874e51054570eb83ca0f083c6714805e2d394472d69499510d66a53d8b5a5af9c720f1502b1d394f608f9661115cf5655294b615f8fce0028b42151954a00282361154b9f1cc873a58c4adf2b78b4312d84d2137845711589d21d3958d2b7c57e3f381370968545010caf217a895d002c57e3d5954a52d8fce0f484a60028f863e58fa63ec907e40a804204d8ade2d08af22be8b9e151821608b8262540813e080809602ea1e2566503b30783b52e7c5ea40e4adf03389fa277882e3468835115c74e53d413711580662d88c4a3f381362e7877a2e78b422bc8546085903a2b7891e24c8c8e511503b2bc889e2574adf2bc8afa2b74b9f2d08af22be88661518216257877e2b7d5c651e8c1e3e883b6540812686e477f2bc892e245892a510413b09aa1b904dc4561f7877e1de89622b08b425158c1e3e884520ed813a04d8ade27e89de2e7890a30288292e7c87e40e904641d8e763308cba2e788d5515d5ba1d195b5115c45630795c1010c00a15f808222a8b7a1eb87de5158041002c57e0f0800a0f14043))) (q (q (ReplayFast.packedGroup 6 0x24389264f341370498135546daca6b888725f2551727689f60cf550f0bd82a5542c9e67a055070bf80c9510c302510834953fd4fe1d2875268654ff67f874e6aa54fb53e874a1cf875268054fb53e99e61d39a8d53ec7421cd99e1506c6c250654f72db9c1d53cce7a3398f323c654ef2879da553ad48239d869215394e744a9d921a150732588ac241c517f466803d38dd17e00f40e30b29f79037c0de00080e1389ce2626e8e35538cdde2b28d6e1a79ce1535d0f2533dcfe52054cb3bd9d7e82354c70c09f6d530c70a383830279954bf18285f63518579365ca322b0877235d8d9552ece7a1c48f1d083ce7a3c79d8a279820d52dcaca1dc947152ac6c61ae9371528c3121c1838d527caa60e0549b2b0a04d506c6ba1b1941949bc3a2476c3a648151d7475839a0e791d9475d26e0ea91d5525ca2a82c548f28a9ec5439cf36439465f28e865d522c3060e0461b16f86194a5d2924a554572bd945529ccab629c46832e08681521ce6673d43cb0c49f590ebc3ae0f24aff0168afd268ca3e268548339d86c67c1547f24088fe1f4a0e951ece0a3809d567478f2151dc966713547335a8d97365897d519c91a1ef88d123bcaae05588ed518c0b220187d9197cde21978e2d517c2fa0d29c2e76b545b211a119515c96a1d98a5237d8a11514daf21ce9a95513da9e5ed88726a454473688ed1510c9e6190506335f9061472ca162b18d6a418d06226151c30cc8a1146fce662af8a2a3779121445cdde830502b84d98ae161985d3f3caaa3b64fa32568f713e7c46e1294b5f3838b5d0b9c93a0b94f972428bfa0b98f9624489264704f97472891a46f42e71d8876a0b94f731d887660458a4e20b4f5b252876a1d99ff93d5cc8a1a98ed12fec7621d9a01d2e7ca422694b93294896a1d98dfe2d7c3022844b430c486452c2c3d21114adf072885e23e4a7b3cd9f7129cca162b849d32509115209cbce349468326787b119fc68229c867d208cbea2fe47b72e98c322cf477f2b89d023bc47470208b7a1ed47333378cd22cf47271c8840219046fb100871d19cc0a270346130ec9bb1180c14611a400b0028afa4a785eb0e792f113fc3964a744db0a28199132ca02277834112fc3964b0449f127874e551449f579875258c448f3228edd115c62618043ff30683b5025c2b60c2404b3058c59010ca9229e9ee5002c042115848e0f48042002816215f84a2025850a146851601284be0ff874655994f612794550ffd54e0ff9c7286d44bf55794f2562849f86d9c725af448f010969202584572e794e10dcc402101a1462ce803d04ec1262be81374b083aa47741270e6839e48140d31b786d21b19415025c04257a96521d19635015caf62be871d012d66e3f39601010c3d2876804215f800a86d8f8a3f283be05884aa0128096034404b15fa1b63e58f6a3e18fb23e9805656b8136123812e0594043010857e002a1b63e18f723e983be012812604e96020ff95ea11395860dc94ee14389d10dcc12a026821a0dc81bd113c09e87843ff2bd8afa1c8871e142860e54e958504ecaf62be813a57a851a1c8413b04980ce04e851e14494ee561812a026821a06f86ce54e413b870a1c610f41272bc8af62be84b61c895ea1be81265808c3a33ea1c62e483fe561412712d850613f94ee2749585012c04215f800a86d8af62be824672584b61c884b6115804a5a19b66870a1c6054967e564a19253e404b12d84de13494fa2749591010c57e002a1b63e28fca0ef816204e8c4a11384aa1278042049812a0128af62be84b61c88ade6d994fa136950d127cf8a3f2849e09384be725947612d84da6d9948512fcaf62be872212d8545127caf62be81521179452093872212f9475010c00a05883be04e8c4a015857e86d8f963da84aa1138f8a3f28af62be849e117872205c886621b887209384ca12f967a59d881601044bf1358545010cafa2bd845e1c88042135967685584bd132c15254094fe855881612f449f15fa1b63e58f6a015817215fa1b63e28fca29e89de219886e21c849e5a2876285580765a884ca1f787aa1eb8b1a2e0847a75084b60b38546029822254044cb86aa1a25a98b9a6d98512566449f21c886612787de20988165a3a1aa86896962e69b661449595127caf22bd8afa010895e12d82721c89b6611594fa1379685113c00a015857e86d8f963da813a1138f863e98af227e89fe28089de51995ae1278172219886e21c95fa57b8816257821605944bf1a98af227f8af6277801a119845e1eb8b162e08cfa3498e563cf449f049800e04a94ee2b784b6147850e55a9601113cc4a0ef816211284a904ec00a04e844e04b844a15fa1b63e58f6a3e18fb23e9805604d8166123c12e3ec8fa62bc8afa085821e53b820a12d83b62c38c1e580852a56195de18483f5113d5fe12395ad04ec57e002a1b63e28fca0ef816202580d212a824e3e28fca04e96b61518af62be84b61c8a1c65a084ca568413b2bd8afa15184b61368722) (ReplayFast.packedGroup 6 0x39d8f816e9ce7a3cc9cf95a2ce7a3cc9dfe78d8f1953cc162885547b39e9fd9509c11a88349b375089b228f9bf149fd47a3c750732de9c1d1beca467ed89a61e7803d0f1cb5a0f146cf196866e49f46830228681176c65a19b92450ddc6ce509421374a836e084865a199a1460449f7a0e793424d985da0449f7a0c094c6279968a1be837653e45db39e8f3253f85ee17c85da55193661119d523838bf67ff46fb53189e60c09f7a1769f5a87b43771be8721084c39e851837628c836e08494f21c790724e193424d9a03e4fd50730e781127de94fa41c85ee74454f3084a1460449d2a0db94f2430c9e67d942130e7a1460449d2a0dd8a325319f7a2798a4672482124e193424f79d864fd421374a837628ca1460449f7a53189e67248a460c0839e0db8e7a3cc94c253f90c24d093de4c68d768719aee6098eca4389ba6190840e0845c930c0839e0db9c9241c8bce110844610085e28775c933cc8aee53f568b1109d6610d500f4038fad53ac3021c7507b41e9c9141cd3f65a293853e0cdde78c4aef1a992f1233c65a1999329024ca4e0b180910dde14674a8aee8848116293839e4e183561b0a0664fd8dde39d948244a912e44d90863e0a1fa4d982f219694ea0dd934275d93de2588a1e2758e321ee8bce7a7883a4f3895223390724ee6067851a21287e9d2a0dba065885c27a0a381aa24288d5761cdde5209d8653b606781994f1506c6de50662130e793a1883c9528325dff3cc8e7a77f620b0788cea40862070aa9f79880cc8e12c61ff1ef890e1fd61fb0c09db587dcf1e3c68ce61c5487b2118879720c1120a3561f7b8905e58740bf02f9c81808c0a600f5d2b50ea04d739ca1e80854b728c94b550ee146739839e4d9943a4f78a1e2b18d6a71d90f673b9d2987cc6964e1543b0db81360389439874c9560a35ce750ea146794839e7399f7a0495ce787493de7398ac635a911a74add2a4e161ef7de811217b843587ac03e54e81c609e601b044834a11184360bfa019878c10a0b08339876c0e6875d53a0a161d30aa961e4f761cf35a9d291c9c72618f61c706a81ba0a2894a4f354271b59425870c9560a161b7282834986ac3d248e61a30528861442c11a0a3479702e81fd024c796442a0e284380917e5c90e7e561671008e0e1c28645587cac6587614b3729aed851c3960e7925d83acac674a60cb063828d82dc13e0a34b773728aa22a19fd21e68b7622b60b31ef891a85960ab2afa04b28aa049799cce6799602b35d8e2550ee0aa049839e0e5a02a4e193f2497943a29194c64d960ab0e79341823c95a34d60672839db57abc9be7ab604f0e793f180ae0668138e1a37286ae4cf866635ba029819d3e6813c39e4d08e1a372839e4fc8d6a1ab866680ac69e6a95273196866619b92717b3c9127b3601f1dca01d7a0c8467a0601f2878ac225f542f3388ce650b5ea33849ea140dca3240d5fef33f8ecd7f6cf3243054f339e8f3253c87163c74ea73788ea57f2ddae0ce5f6f0c09f6b0479b817d6c63e10087217d4caca74a5f2b36d8d922cf5ee71dc9ac9410d04221d5e5f33a88fd3d8dbf23d887ad40dc97e4199b7640d90f67975ec731088617abd0867ca5e8324588d579ec9ca75a5c5f1d99c5d3d8cb7a1294c777928c753d4cf623d45e67383870a3ca5dbf383870a80a5da7100843573dccea34a5c973838f19723cc0a34a5c77378865a38a5c730f49661714c84641c5c4f35a8e99705c40610f4c6b39e8f3231a94f141dcce63ca4c9736c8c963b74ed739e8f327b94c773b68ed63638c75270c84641190762709d69703cb1a320847a12a56bf04096bd6ecc40211e5b9b2c59fd96dedaa61709925620d8826459a4e16798995afc4aa347828d5adcbbe11056b372384355abca1e7d456ab2418d1223e56a704f96a302981fd5a7c11682a56970239f691e9c7aa1e99bf201d8b6e111568f85387a55a2cdde39d86f678c56871459ba15a0c3d2182567f85285f959ec13e07f566f0a6857559ac15e11e566703a9fed598c0ea103843558fce7658f565b6788596674565327989ea190563f7619f0558cc81279e561f2879dbd585c9e627a863d570c9ea27995c219056032c68b3237155ff2c68b32370462f0209c1d18ac62e18a8a1157ece0e3c955ef2778aad57acd4656655e762c831e5cf55df211891232da1623bd55db244a125575c1d60a255d33478285573c94a23f55cb1298e8211b55c733a81e223f54772bc87c251d55c3103803d56fca2a2ae8d7656755bb1bc912156dc3e212c55af31b8b3d31acc6a3b655a73999121568cde27f2559f24987726de8ae1566cb8637155972c6a0b5564cd76261558f442833d50fc63a389541b1b386c250f40d3034941a507558b1a78d6e3a6558728e866e38c55832f88bf675546776a799b219d9a5955bc3d210d556b1d9896a284556754b89124e6554f45283aa469554b2bd89662b48e7a052554745b839e469553b05e818600f553329182ba7ab552f)) (q (ReplayFast.packedGroup 6 0x7d25d271ae9d25767c54e7675e232b48e7a78863733098ecd3eac1be3dd8fa98dbe27a082636b22596318d9cb6e7d35bbb2e68bd686f9bb98d8ca4674e50274098c517fac0767fa4dd32cc8dd18d7d1ea35b920d8d6c7de0486357044834d8d4e1e200f5d072928dfe741502f40b83ad844c08e844634f0f28aaa7ce634b07694a18d1dd9628454f31ef884653c9055237c7be24788dd7bbccb67bb634339d8ef1846ca2a246a3428469046414908a44c8ae22979f058d0ca2a3778a6a29691217a4cd6a3779e917c7ce7e7c75f1b85d8cb6422904673f9f1a519633f75f9d698cecdae885633700981998c6cc0e8c663332b48aad8cbca52779434704283458b2c2fa70ba2ca76b632b1db8d5a7164cef33b9f758c9c6da57750632b18a1a418632330d88618bacaba244a2e98c7c2f67465f832b58c9e7e0631b2928839847c89684745e31789d353e4cfa63ec9bba2c38f918c5c3fa86f8bd18c4cdde3bd60631b68cb6377a0618c3cace1e188ad8c2db2a67384ea66349071c481fa3ca8aa22aa890628283915abc6663778d765ab5da32b18d6a76863073018e5550ece9250e5b538879b523548aad7bcc11e6df5eaf0bd82b67465d9b7e1851682b54172b096ad400c2fa0e04dbf39a8d6e1a786661538de24008a625628dbe44389be7bc500337886867669eae400522f199864a48b54075e982425c743770dda30650586be50163071ae86ca502630308a821e5b1579f5e782425c64b5f2bd8b5d1b0c2fe44143771b08375868e1a22ab480b20280b21f662ff5b982425d5623f0c082fa1c55d2b0bd9d2953bcdde53b5e730479e716dec3660e0509f88f909e6de5903171990180cc59a8a15917645858e16e9905645d9161689a4d31fcc7e80c5fc33339fc18beca527414cbf1348cbd8bdd04673f9d6a2728ee96eac10a0b083de6ea62f37459eb201b82e18bbcdd239562a38a8838d539ce761ba854e5399cdd8b7d12a44b913a7648fee407867e8b786158baccb6211a162862626b3228f3a89a62e7729a2e32aa83c98b7c4ba1d562ab8aaa2458b6cde250662670bf80f66df5c93060819200f5c3b0c4838569cc6f2724593b244a1268999089643dc3a3e44f2737d8f2518bcb6e18b445b04b8c1a11658c332388b50f3dbd20f3522708f88ca489589364398c269c85c61649891643e2da643993a1699905643c596172990d8b6d84a614859a6175a73630988616898b9630c5ce170859e69c4faf019805e630455734e8555003cfae3f083fa00383b58b5c312895a2d32aa83918b3ca4e717803e03d882d8a4c1de252a291833c0a683362cb09ca2c70d883817c0c2fe0738381024c1162938ace1e18bc6254809220b82ba717817e7c0589762585b61679a65625d8b21619895371cb6a38f8dc58b0c85a24162bf00a803208162bb15a9d360a7833d8adc2960da62b32ad8aba4ed60471298ede3a08479575ca2a811494725195d58abc15211e505b35ba0a9401d00641640af111843a02b84218aae1720e162a7447909a29c62a3294a1730d28342029806e85c629f05484698a6c97225982e1563ca460b1958d8a5c18a0a362930be9c2e0e0828a0d89dad84bce7a3cc9ca5774cad284b9dd23b3628f026804608680d5124cb462e684918a2c01a081511329191118a1e2866439a7216a9a618a1e28664e85866a9628716085926495d0374094818a0ca3a19b8e29883cdfa37c8b3e732a20d89fcce27dd5e7b73f904632d9e7a3ba627b23d88fe1f481fd394ca52394627702884ce0fe584f61385a664952772f09fe149cd27249d627337b862189bc732349626b1a99445899cae62ae9fad898cad239e8ecd635d8d66bb85b6657625f0a582d1896c96625b8dd1895ce0e3ca6253383847a30f8f19893ca0a0e0624b3bd9d7e23862470be838d890c56a15b802a2ca842188fd89a62b85c66135de77798362517607b37d8f367e45fdb2b18d7e41889ba738541b28aa079034d41a034544b2859449716ca167f6549b2869499522c362522566b3109669715c6261429c567168479065c96606550fb3ce90f90dcc29a0dc60ef0c1a0ed815ca1e8155cd73cd9cd588ec85231162371798d46374543306c81ae50c623385e80761ec8b82395622f3488d1622d622b323894e22e62271f18829888cabe28590613a7ce663a757675d98246600621f25c896e15c621b3998ef179fca4a79f62172909d45883cbf2393559328a959179ec91279e5bab6ea8445882cabe77361fb32388ba214966a12b61ef2af8e9d7a7cce27a761df0c08725871cb222ce8dcd819c0f279a603f321894e22b600725b8dcd800c84e23f5fff3278edd568cd7656855932ad95917d5c8b622e899e7d5527b19b92797f6cab625f5f67101950575ec66675e5f5b213893a22e5e9f213a001777caf27775e371e789a578cc84e8015d87102843924dc84e24d9fc175cc7ce4085d671f0a20974ac9f60bf9d71744c7ce284549735d9495577caba5775c93) (ReplayFast.packedGroup 6 0x13792255a2c2e65a254732b194715dbce8a8df576b03c9f655cac6528b6494703b8945329cb5a7194b632ae8ca51e0cb621e056ff09ba11d5a9c26a5a955bb2169fc1371cd3e37155a33cc9e55057c15e7b14f5b3d680210b9c2e600846fb2b386f9567d4c6806556b2b49f55270cae627054732879471516c18e880545728795a1473cad680f48df046a0fd17bc5ee02182d11e0c0661e0472b75f88dd030c72a10880c270651c70bea15e79851bb2d69b4d46dc4c204c83fd46ac5de466c2a26f351972b39e35374cb1a374403700680360549b8d462d73a5bf858a5ca51875db9772163976945fcb5a86c517b1479bc545dc59e17385b66749c4667e516f1f787d933de14648d83a64b0490733d890545ace7a3cc8f21459ca527d851630b8803e0bf90e91d8c7623568d6e35a917a6499199084c21204d515f457873e1d49a1d457d9f61d09aad41bcde20bb906d3bdccb61b68ef5456c6da76847772b1869e1dd49bb2448aba26e89ca2b8909675a51570338bce7864eeb2ae8846858a2f63ba908a26e8ae1454cb4a7be402300891812e7cace2e74e373778a2a39d95b92cbce3687340232cb80213e8c9126264b2f2cb8fa25534e3718e9ce52cbd1a60e9914d235c312859475b1b19da100bc1da400402346191a645491961d691aa5518a26576908a73f948246c90467e58ca251681aa42490864239cee0088b3600e80362cb802e3e58e3671d915646b9e3a11e88d645d51573568762008803a00d802e8828d6a0e9917a45f992645351535538762462917240ac95606398c12d7c96a1d98a462d748d7108890e21187be7e5902a235513f2538c8e8c3502b14084de13d99613e5c70e8b54f731c39ca60c4a2d1329ca165674c5340aa13616385a26134bfb091a1a52c4e2862c499026454b138a185b264549bf2aa8ecd1ddcd7e73c475b469875a0e7916d1d6e3ba3e5a3ba465875a4538e6a2be8a520be956a1dd908a73f91ba73791b11ddcabe85d877629c890a4618f7255347772afa1762be8b922af86961d8802200e803600b91b24668e364619cf2356992674f917a26f91891d6cafa8ee875a47391662e491b673791364268bfa29ca3c51d6e3ba46587621d6a186471913e45a916239d86c62858ab62fe8a728179122422915637a8de673f9e4e3bca18a2928ca6454915a3ce87066cc87721dd915e2c48c864318c526ce51c74658afa2e4802200e803600b8e361d8a186008803a00d802e45f86ba2858ab655391b239da05e242891a3dc91853e5d14e0be94552fed196246890a3e58bfa47151bb3768dfe46e86c63bb63c71d8802200e803600b917e86191ad8f0cdf63cd9d318efc54e1ae9a518eec3a646963b736b99258e5ca462695927291a39540ae13640a858a1679925793cdfe2be831255a5bd32a68a922844fcf2899e4d041c1060a34cc73058b5a3159bd286c4cc32a28fcd2c3ccc22c38cc58eccad274e55af32095ad8a9c25e1fb80dd796db7e2939e5988dcb8688d618f306a18d772cabe8a99dc98ebc2ca2f1628b5c2a24308d96e97fbc2e2005a289770c2ca7705f1f3018d25626cd5a81256fb0ec8ba242b432b2429c810c8cc8e34b431f0c7989a0ca96f90c7c3220c7972d7c6c2fa8d55e7b2b59ddd43ed97a8909a65068c1a24be92f243ea3756e4d2ea24692e143ed0fa70b91726e490ea4bb5b936e492d679792f64bf8d763778a2a1998e2a43c9cfe52092dd6e4d2fe79792f637790fa25591720e9923a75d9e2a4bb92d22ad91727799db627892e27c69b924ba5e5f2558c863ce8e4d43ec2fa8dd4ff71ba8ff5393cc0634d41a34be81a24bc91724bd92fe4b98f3a8eb92d68cb8da248e8a2e79e92ea077894a39390fa27a8a0a283902223e8e4a2a08aa27fb50fb0e0838e2a99e5e1c64e4f3688f3a0c49f1e0e08e4e2a290f98ebc3a648e8a528eb94c64b663af4bf83a648e91724b789be8a492e93fdcdee3fd9cdd79ed5da4229cfe8eb92da8d292d24b78e7679e63af73792dd577c6fe57749bf7379136426912e3fb8dee57689be6d541a306892f24b692fe4b98a2a8d283123778aba4b492de39d86f28ba91224ba892607792e2752c3822a99d49068d2f24bf92de4b98aba28a8de239d86ea448892606892e18eac2ea18863a744c90527e563a31efa2498e7c2da62c5e3307e9e317c7cd927c75f8f37f9f8d8e6caa622b4ff73fd864f0bb854e19363970b289ad815cd76378865281563931c481da891633b0b2a339004c012059638f0be83860e081da1c64ea72878d6a3a9638b37b8ef553cc90e87f80ce53c5f270c48dfe7c963731c395f90fae10e0fa527770692757aae1861d89ea9826c97282660272b5a0256e0c2fe0d24bdb37e8bda396528328392820479b8a6e05caf2b489668618d9e7588e4e72b87622db808a27f8dfa37ca25e2cf9e4a8dc5eab2b48a423679ea98e1dbd20eb6383380856d8dfccca31144e765a97fa13999998decaaa0e163770e992397d2caaa)))) (q (q (q (ReplayFast.packedGroup 6 0x5a2d66e190446b6e986a677f8d9236d8e7a2bd82e63218ad65a2927e74789f276084ea214a23a2ab836611a63338cc84a929ec3ca29e63e32559e298f7cbf65609d1e89563530be9caa8d462972559e6203fa2958f6c3de8c655b706495b58c6c10a10d60cb253811e8c65c8f2539c8d787c952045a0c905fc17e78763d728389ea8c163d322584b185fcf36735a17d8f3cce61c48f218f2c90a575502f0449f611e0d02e1e05d733369d71718c69e7185bff6ff93498f1dcca3b4549f0779c52252949e0a2806a0a163bf714a0d60a263bb627991a1679a518dfcce2893c1de25288fe4088aa6893549f077803e83b949e82e5c9f37895d56a2cd3e38559130519c9d485d216699991216e9a896bbdd366355217485992a1689aed827c09e2e6a09d672d9ca13797f1714c76a714620f1d9876a23d8021871c54e699509f2b0909d70fc7326d9464f70f864d2e9cd2e2e98d35714c76688380211ccccea008873161fcae671458772e1842a87195966ed90fe6138641596d65a61d9879596d65a61dd87616b858a675587761f858261d63330a0917a34b63172a8a18279262f713399658b8c9668cc620f25288f9394ca522f69cca8838e51470c3368a691c18b6c02a00582e18b5df866e362d301e807e31455cf07795cd8a7c46a8a7a2a3056838161bc26a0e0586b213a181619d86661a99b616999a1619d86661b858a669586716f858e6194d837e28ec63605d270a88369625d89674998611c0c7024c2613b006a1398a1c58e554627701b82d1869d91686958d7635a20388085ba16f9861880d8b21739929622dab662785ce6464d833608d9a301a26d615c6f21bd92a13bed8563be9889615c586162985586cda5a1689add869d1aa2ab6187098822e5d95ed72c59ed581fdcbe897a07d828caaa2a2a0a17ffcad67ff58b76a3992e86185ba16d9afe43898b5861da8e64b858669a617f37d83ca3c75fef0bea2a27ad589b323902a063895651684ae6fb966a626427f8af9fed062caa62a2818a24f81de22c807609f61670778285858cd6a2d85d237489e9984dcf323d5605f1b4a05d49dd27619050272d5902684d59db4d186924e2595f192a3bd485c586163995d475d1d60e8921563ec3aa4784c9332488bd63ae16263a99da16198f963ac5ba16398e9858d9fa63b85a26745e9b2928df63cd9e99485d1d60e9839648548eb14780a623a827284761372d5805a1de611f0548205840d3ba0e9925183fcd8235560df2b588b96feca421ec529b2b39ddd4a5ca42284529308b84c246d9bfa1514a234a592922858a224a6604f143827980fe1020b65f672a88a8685f5d2f3a18e8a74ba0dd7ccc61a59b8b117c3ce863a29d1e8375e970059f3178dcc8e06388b9749d92a1629911191c4121915cbf0069f0d6d8c2fa7c09e9562bd36215393813c4c66a0ab8d7662b4efb16d99090f2ce7a6d8934a6d883ca4c08efa7498aaa1c49eb53bedb6276393410f2ce7a1ab9b626ff83ca3c48efa12d9d263a28aaa4d09d8e0be9cbe3bf9b2a0e0a2ae67384c66865d8f0e792a5749db624909b6250dc3a64d04f131af86ca50d43cb2aa83ca3c49b624d1943a4a94f133c48aaa0f29f6633d4f132aa8efe0f28f1233d5bc70288b9a133a3156d8de366d8869e39e86ae6f1866680f9a8d6f1ce7a1ab9b627499d8e3a18aaa0f2856e4e29bc64da603f3bf9aa9763dd266d8869e39e86ae7638efe80c839e4b186666aa5d8f7499e366d88e7a1ab9d8e80cd3ee7f0d43a4b05d8f1a7839e4b186666a35d276d8869e39e86ae3a19fc28088cf67638f1215b9d264d9839e4aa5d8f5518cf66d8869e39e86ae3a18efe763856e80c839e69d854e4aa60331a793661539a75808d2ae807c39e4e15fc37f093860e983aa806d24a7c691f17f0ce862aa83ca15b9b621a78e7a1ab9fc20e983aa8069d267ad9245806caaa0f28efe69d854e4919f1a47b5fc33a18aaa0f2856e6d88e7a1ab9bc64d95f672bd8b927635f5776b833d7b1c2ae4975e574b786be4b45e371ad9cbf39e86ae53e5b5b6d6998d3c4ce86294830272f966e0d04efb3c48efa6c05b6339e9c621ab8e864e39e3615b936e1929b61793cffa4045e378b88e7a81392c9763ce863a2882278b5d7f0ea920d718c6924e35bff1a5932d6f1c64a1a59b631539a4d0f3cb5a0f38c596d3df7a33d596313499616cec4de1515b332ada0496abc0266d95a1f088a191397cbbe397576b5da803d658cba20fd503b1319039645c96e25c8575640c9f62768349630cb9a89d55b301d9071113c4d211355ab56c875256a40d7026822e03558bb2c08bd151bc07a8a6496b01a896a25c813e8084327549832651b55ef27695ed626cace22e509f2869d8d3c5ca063c588f5307c7167258721186d09e307861a61485ba62e4b132c499168a1585f0c086412c4e0322c44c1f427861a16a85b261744eb6d887150edcc1e13a844e6ff83b5613ce06718526f49b925e0ea91d15dccd6a8075227) (ReplayFast.packedGroup 6 0x49964672e68bd1918c2325fe63870e993a1595e386595645f09b8d358d1cafa8d14473120847190cdd960e462f78bd97f212e97ed8bdc4c28bd638709882465f45bc36f0974a08f96e98a3c43a2ef80ad890cc3a2efa43159ccd4290b50ff43f86411b9d2a206b91e5067cba2067417701f808e22f416f05b800605d42f30bc86e557ec70a57e47970548795595d6ce095973525ed672595897a54961bf096a241672d9ca13184c260f404b8e18049661c2361514b972e58ba2661517f2d6a1ae45f404b2d6804980bc7de1eb404f1fa804d1e5c50e1e55bc3098822e60c41ff08581fd05cc12e05c50cb6f08049403cb861cc4fd730684ba80b800d2c0c23e133867215190ca2c04f53011812a8a3816b3d48169184c61286f849132fd2e624492e9035cfb240e404f0138b4a03590be3f54bd712e8b9a2f59082003444f113900e32f5b3b08b9b396fddbf605964539149b25562c63a562645b1f7895d915dda24806453630998d913cc4a3a75aaf6ab8e5d4c1d4aa4e486d24d446cb1b2930a1ae9305912e44a1af86da4e4644b4c286c64c946cb1af86ca4d446ef30fa2ad06cc6ee4c941af06b81b24c564471dc93756d6c4ba13084c66d641a730b966a0698479910dca22ab643f08492c150fcd6a50f643b2b28e9d70cd66a70c642f30f8e8d7b7c6fe7b7641b0a6a1318fec1568b844e31389999870c18e87042130db82118fad75209197d58f7c06e09e63b71bca4157c5c9427c59475532ccb624581b6532464738486458e9c40e10f63730f4843d8dac3da8dc5b5b6ca9b5a610633b378865a38c633303c83397e7c3ca7995e0f0fb9e0d24dcad6321a02624d9f5a7e78edd8c3c0220779c515dac2b61579ec10fec02e0d881da0be9c2e40ba1e22789769067c3fa4038cb9065c19e2b381958b7cd223438f198b3cd22111627f90690f1883c9563218d29401d0061a261d3063a1d1853c31270ba14d49ec65a49e61db8768289873cc8e8fa818e8cc5017196901671d4a7739a8a767734eeb2448ee92cbcac62cb4cbf2e88cbd51fe20e51f5e2b2c89e29718dc626ff4c932b58c9183fcac68735e932879e912c8c7662c85913122991157acdf283f45e717995e987dcb4e8674c7b2918c79843c0828da55bb25095b97ebccd63328ce20088b3d767df763328cd689f802273246e71b99d9d1b8c6e28b7517715f91753a9cac63a95d2b2809d2941bca3a41b4dbf1ae8dbd717dc5e20e5f172818e067c554330be9dc1270ce0287d44f74048ffa41189c21a284f6465542312c84a231b8479503d43250381b65084ef732da3a63bd49c72719fad838c3021c1a3f9803cc862539f568c35d132bc8e127445fbb838a10e12a5f572158bc61e1894e0aea2cd465c8464654b3b0be9c2e7d54b232c88b3a8035e231c3a3dd762cf327885d2f0be9fb9083c7120835d1f74b9d893bbe42a52849c72718eed29ecf3637d8bf236b8d867478a790c5c31610386417ffdab664685a2694550b1a99e4a7ff4da72948dae0b2a33a8ed833a542a42d2fcca423698bf23925ccf311a23a2a09cce7505e372559e35465c90e7bf4c7b0b191950facace88e8c7a0fa643736a9f8990cc51233e5e834119e8190be156395642b0ae82c67e1630737f8a428c14adf2b7949d905ccb68e9a1898c9ccb626ea325904cb9243a63d70ae950d8cac8fa00862f32908d9e78560db008a0d97ebcae67eb62c78b1949d8a5dffe8caa025123ca8a2aa848d832cca2893605b044a3d60d34b0b0448b0956bcdfa37c95ad4a0ca06301a0ca4a0600f1cc876a80380211b0c2fa2be9fe690486c200f52770be8afa294945e49d836281646c390586c1800db7a00f5c3b07ea00149dc2fa2948dfe8a59d168bc9e7625c829a49d4f771c19c3906fcf7606f642772e8985908c41210e641b3f98ffa906641f302a08d570c3021c3838e077802257055f333895f1326c6a68294c7b3268c798dccb162fd80ad0d1c2c20d1614f18fa14e1114b43383870e2d062a31c48f2282b80228b54f231c4890607e8a0e0e34e8b3c88e8a8ab5d4f5fe9d4e666489b6d9917a8a84887221889a2ab5fe300a82f67f8617f3cd870e8dca17e3388021906c61612e867d905ca9e0e05e4f1929e4d87ac2fe87a64137f981f200f60e725281de839640f3238d29570d4c62789f7a044830270ba1e20ad9e62570803e18981ce032640b0448441901c85a3116403381863d8cdcc060f480ad845e11612960b782d8289571c94a57163170f4959d875c0168cd55df37b95dd853c55e83549470778946522a1d57c3c93a809a14e8c5472b32d81b61ca527f7c3927d793c6ba1a4854e79387558ffd39e84693c9793de4e1a162972be8b928cb4f5b3d6a2958fee0ae7e1838d8fdc1920f8a0718fbcc8e0be895640a818e76da3f68fb5c8f3238956063989a12b8112723917a0a05fab3ce9fa98fdc28e0a1a17a45e8d298fcc362062803d8fbdbee12a63eb2558c8e40aa17a34d63e784c828d)) (q (ReplayFast.packedGroup 6 0x3a78c4a25f924e2568c0234a8ca20419e621c68a66759a1c24958eea8404107061810525fcabe2b9a16d0acc6b239a8abe0178dfe8d282b291283a648f925a285897e4938b0a4229cfe3bca18a328a24e4954b0b2b98a7125fc68e3008a4a79f9c7e443911e3569cfe41a897e862876e27492552b9c3a685d89264958ae684042b330182b12b9c1de8704ac77379f0a4da4a6714b8d29041c95a04149d72428bce73ba44e34d490f77093dd237ca8a776476347981fa47f46230e9924512fc3aa48442bf0e992690a9c39e4b3405f18893f21889386017862246990e649784be188805e1ac8e6a8f087620af93de2b18f3637d868e0a9a3363019d0a3568cd64e88d263128c8e3a89d7a4ee439b0f48a520e68125017c62201793ed1d8df4617782a5188c62281e926e1888df63cd83a67e29cb27428d5a496924e0f08b6284046cf0e99249188c05e188863b0ea9209188c05e4fe92f6188a4262af9e7650c93a64f88a2618e908a4239092411903e40ca3ee8df93be4f4877253c463b2898ae2249a3ee4ef462301784f70e992610e6c1127aba1e28d5a1ea56742bf3cd9cb50accdae29091250a9cf367e2405f0ac82a60af805e46984f6481839a2d092c113dd5c290f405f4bc93f24d993861b28de21968b2e4f782ca017a23e77042bf0a992f20af8e0e0a982b20f4931a469925e4e1866e1af83964b0870e7d18562788a14e679854248142bf0a992f20a986ce0ac93f249786ca49b931a4d993860e88de22cb93de0e592c20f4868e8df82be4f393a213d86224ee44f71ef8ae639a8de20bb8a3a2b284f62999fde41b89d63d090124138ff246587568649e6d13dc90e18e84f61d5463b18e9e6e13384ba401919518ecfea3fc9d923d3868a1319f95188c9560638c8e2b384aa59a88b90afca3e0af43c3255a1cd0afc11a2378c0a20fa3710a9c2b20a992fa0e783a60ea92ca499920e57094324db93e6378865a2ad83d204484465ac8bce8f282890a9c68e0a9813633d82124ab8e6a0af92aa7948f7a4af42bf4ab868e18e42a70e983aa5308e6a1ac82a60af83c247b914a2d043c31a395c250c8f7a4d842bf0be8de21968b2e0af9dc248042bf1a39432378865a2cb8e6a43687622afa3ee8a493b64f289125758bce2c242a70ac83a60ea94c21ac926e48f914e0a983c249142a71af83a6453926e39a8abe28a868e378865a4368b2e356925a8df92562f190a2407875686a82a60af86212f1d5da85d925274f924d188c65a378908a4248fe6421a33a2f3844610ea0d60fba3aa70b42a71968de21af83a6453926e28aa37e4958bc642290923f99046421a33a2f382a627a82ea751862284084ce134a0910a9cffa1a39c2e5af83ee12e868a19f835215282a68dc4bc7576a1764948bc649356bf3f99046185862215289ce7b0a0d6874a1027d784de7b354c349291f250c95c24e09352378865a881a0412d0c70e2d0976a103a3513dee20647243c31c383128d3a2e6798889a06183e25af42b341d94c208492c9017c31a15f83d2646989e01782b23de83c141dc71282b8f2241d802207b81da8d4926d41dc7120e2838e2aa8a0e41d54c37f08cf61a392ae04d94c24aa863b1968de218e80e24af5fc30e79fc10c8c9560c8646f0e792c9918d3ee909c39e4b1606f2c5a06d8ede3b6490864a4915cbb2b29cb98edc65619893298cace6639d938d72ec7722868d7e72e897d8c0dd928bf585f37f985d873c6b240a9bee873463b35a8ac6739863a83462ff39d86890a9c2a6835543f50f9c4d8b5ce768ed56c35b0a3028bf56c3096823609396c17c5df16093825a5b45f175e582425c356cb7c5824e09696c95ced73a09699f97c5d706090978d7a0c9ca7a05e8b82ba2d579bcde27a247931e49f1575ede6e427558b3998dde5629d791d6d25a1d692498bdca1e35aa28b2b1a4255d5c23e09596c1092c24a5d55c4f2b19c4d86fd15a4c357d34c793fe32d93d1456d3ae4e993aa456939d5d1d7465f460cf0e381352c3cfc641f8b0d6c2c9ea6c25ff709aa0cd6c1c29e15a57d36c5974a1fa9b05595d7d25959ff5392ca423618e491d9c7661daa3295f4d7d25d74f2791b85163c95ff75fe822668257d35e4823e5f45657095822260c4f17595970a5e4824a68247cf23d8f161f39ff5753cc0610e522315392216f0cb268ab5aaf1429aad566cd3e56646031208601672d9ca7534c676f0a1be5c24c5f8b69c8923acd3623a8d252c1cc5e2c18c65140c502305819d829e0a68a2409f027819d86fe46268260a786f822a5fe510739ea0a502ac0aa44144e78bd84e58e6ca8a8e6619f867975e08a96cd3b6df423b65fa32908a4a6fb5c272a19c257d0ca867d05b0b0e08cf5641c33a33d562f2a29fa1229c88e22943270c9962d5d3c0ba84751d72be91d55d1d74e6c287ee5d1574f1f887e65d3585362199061629851621c58616d9885867c21e09096e9831cb9a2d38bd2831a19d91bc6ee7dc5297259929591ac3a6) (ReplayFast.packedGroup 6 0x2b3a36100ec01e00e829a43f4ea3078a0d91d9c76687646e77119d6e15b45836208ea216b858261241af1b981ae06d92b931dcad231d54232a68a922eb9e49454de4a8424c0365496b12cdc59a67447fb2cd8c011fdc7fa45487f54a6cb2a2fa8dfa8bb528370c8479470cb1274d861946cc0f26e04703182829a17e455f0ad855e17d46f71bd870146bca1e3e051a721396a9460ca9a7928bba8d1516b2aea0493d4cb1a0f68f51458d72208d96f5456db5a67342f339d82f1453c10600683e206194210bccdee0bc514b28e9a7144fcaa62a288b212688ad448cdde810510f224a3d1439dcc6389457315c8b11300cb1a2c98c01436c18e42ac956720455b291855a0d1a1410f7c2c20f7507b244a049065e3ae065506f8be92827e24b7720a8a0671f476b29482e77679e11065ca4e0b9894e2b3878674f876a22c8b7644f819541ac10656d50270be9c2e5daa30e7f2500784584b12e4c1de7524b430be9c2e2be8b422e492753fcc01600a8d5d3fac9664a64cdb3368cce8f14adf2528fea28283062b74feb0779c2e8b14f9f2a29d5d158c56290043e70418b1a0f98f533208f9d0f7c3de1824c03755a25630e8c221294bc70868f511dac76a30042e70b98bc52c8cb2273e4fe7041967d3dec10652f4f4f1d9a0ed3c9c76642a4ef3085926d3a8c5aa6214e9f3cd8f25394c1065a04e4b57ea25137dc50e5d34df337c8e4931fc10631f4daf0419c01181c106181460b041860917ec10617e45f704185f51aac1061aa46af04186ad369ce7e57a4d83041946d0facb260fa4d678a6a07d357d1620b44c9b3ce8d8117fc10617f4c7b2c69ccd313e0ae8d44c0331e9f552f1cc7a8034b430c0a4112c8c2e67c34b0b25c9fe12bbc06e4704ae73ce8e51177c5de869405f0179ba92b1c1068fd49d72c8a3e1258c872409402307e80227e1485b0418c9e5728c99041c05e0418aed1bcc84e24fa0ba77783668fc46b31bca2fd1a9c6b678186c911aca1628b92590e6e1e28a8410701781060e786a64a7410701786a60ea91e2041839a0fec1da71483f9115ccea893439b01786a60e7929e0ea805e1a991e201781060ea839a3cc86a675d9e764bb92e211a92e68819ee90e6c05e1a991e201786a63a481a10accf3239e8c1e45a410701786a68dd405f04193f201782b204194010acc10691b81060ac839a4c89d7e04191ae0fe439b04186b246b82b2017868e0ea920e7c69e7650ca3ee8a493fa45693c24f58dde3bd42b391a810701781064fd82b2041a032041938604182b21a393ee1b19da24f7839a50c926d0e6c1061a382b24fb86c676893de520913a407912e3fb908644a9cee37791a246786b20178f3e0859432497866e8a095861d58d5a3578d662f3839a12d81da8d2a1c24d9a10279ba43a2e68c4e41e439b50c925e19b91a60f4839a4d9871a79b9e620fb810210f439b0f4831271c9c2e10e9aba0b384550acc1060ac885a1ac91a60e692c10acc2b22168a5204182fa1ac91a62588c060d183d210e8406148897f0be9eae80049634699fed0acc2b225881350acc85a294810601791a60ac871a17cc2fa8aa42b374585f20ac496321686b2294a315216d26e2168c06041805e49793064d986b237b948619582ee0f4912e7838439216ccf604191a637f8e660c493861b189623568dae17793de18fa0ea1c1910e4c69cfe3bca18a32893ce57381de75c885a36a49638d28dfe71f93861b186b20c491a64c683d2301a306853844610e810211582d600c83620e093a2077826a4f39c0e90587b240a93b9251c94a85943c30e7929d041c3c2041875b0e792ad0f0c3c204184bf0ea91f10f0c3c279d943204193821ac91824dda3ee8cb937a85893890f0c6ce041c05e1d682a604194321d6805e12f805e251875a0419e763cf93fe4fa93ae0f0a1624f149471d6805e0a98106294875a01791b277984bd1d6c05e2518f3e1d681062588abe0e786c639a868e4aa8ac64b18dee196912a28a91222758f81258c68e0e786c64b19da279492bd251c75a04d875a25181062af839e1a392aa73c8d5a8164947041a15a1d6839e1ac92be8568dfe0c08a52746834a76d82aa88c92b27ba902a4ad475b04189461d682fa1b1868e0ea9dc29159209251c75a041805e79d897e50c8f3e1b18e6a2af868e25183c200b83522a995c625893e24d893b64e78a2a249a05d258c9622859da24ef993a4f4497f0419e761d6805e8d29e52251e30e3cf86c639a8abe1a383c286f8a262518dde768912224993b5251d31e4efa2928b593d11d6c1061ac8a520be8e6a2af868e0ea8da67ab9d1a7d882aa0b085f20ac9f1a452920247b8a16737a05e44a890a6dd9cee2608e9e1db886a31291fa22d818285042b32948c06449410733d810601782bd041d26e04186b21b18e6a2af868e0e9914e4988dde28a875a5209ce24489136356890a426897e2f1924e2519255041d26e1ac8e6a2af805e1a382b20e992464539cde44a913673b909a))) (q (q (ReplayFast.packedGroup 6 0x443d10e0685cc384d81a10f9c3e6068485b21681a10c8c322068510744181a172ce1c2068448f12381a1724e1d20684e5339481a11d9c7660685c8f7ee81a1542d50a0685c738a581a156bd5ae0685c5372381a12b1cac60685c338fb81a1626d89a068502b40a81a1703df820685c0381181a1516d45a0685bab87e81a1509d4260684ed73b581a13d8cf62068556f55b81a154ed53a0684f573d581a1010c0420685b9781c81a1126c49a06843d70f581a10f8c3e2068449712581a1120c482068448b12281a1064c192068448712181a111fc47e068446311881a1117c45e068446711981a1060c18206843d30f481a131bcc6e0684c8f32381a112ac4aa06843db0f681a1320cc8206844a312881a105ec17a068418706181a1327cc9e0685b930c49ea1454d15206849c773f89c5063c18e0685b8f6108f0a60a461f1b4861d0d1ce661a79fd9008c2fa0d1834246c82b60089b7b6de803d6e0d8ce39558e34e1854e4d958df7b19341636d1ee15391f14bfd2fe63698e216398dd478c142400511744591e1508d1165084c774458c75454d116454518344591816d8d11672441eb44581e9156d1161564cdb4458cd925fd11625f46f344586f16bbd1167a2479344587911f3d1161f35a9f445a12943fd11643f5a87445a345696d11690c5a13445a4350fad1160fa550b44595092ced1162ce59a7445a0e13bbd1163bb420f445820d29ed11629e59a34459d2d1b0d1161b0591b445a42956bd11656b5277445927505fd11605f58fb445a3c5313d1163134ae74458ae5633d1167564c9b4458c99629d116748527f445927d627d11674751c744591c5613d1166134d5f4458d5d623d1168a458874459e41615d11683558534459d89612d1167ca581b445a2c95efd116765574f4459d995bdd11674a56bf445a26d5a2d11685c46fb44586f931ad11631a5583445958154ed11654e47b744587b5208d116208545f445945d5a0d1167cb567f445a0f5593d116798562b4459b8d2fbd1162fb56234459cd533bd11633b56074459f9943ad11643a55fb4459e49362d1163624dab4458da957ad11676b55cf4459cc90b3d1160b345ff44585fd43bd11643b55cb4459d81570d11675555a74459b9531cd11631c4b3f4458b3d00fd11600f558b0bd834d55fc2f671255732db92dd556c2d20b6808a8ec45ab6bb921512cc4b206843c362d83c216c85aa651554f63f99fe16199dd551d54655696421689605551d5468a19571551c58616e9621515d64e55f858658a54470c08cf550aca52395541f50797c616897ad507c58616e97b1502d91691052ff4bf99b616199a54bfc5ba16899a14bed2fa4bf9a5a1699add4bfd2fa16f858a6a152fb633988e16398a54bddec20084c8b32281a14bccabe28a95894bbe06a06847db1ff87d94bae0a206852e71a486667309481160c58261444a712981a14b8c3a649052df2a1a0bd4b6d11680452d70398ff20ce52d3438966e3548edd3fcd1160098ff14a7ca4617cd11617c523b4da938a73793fd417d05e5dc51bf1b69ee145cc6da7c1515b456874e1d49a9d456da121d299f5445d54e8c39545406ca26848501789a81a112bc4ae0684c272148c2622b46d71b5940a1b794291b5c6d61b6941d404c64a153869235d945689f901532fcea209e492328a911517adda21d29e9113fcdde76a43c364685c66ad41a30f0923a13f81a217a92da1ae92dd17ac1a24baa34a79543c30f092fe06886c64b743c306892ea17a929e8e49e55068d2f206883c24bd46ab3ce8c8651143c34ba83a60e7923a7c6929d068d2de068890a4ba91721aa83c24b6839e1968de24a78cbe0e98b2e48e92ee78a8922471a37e1c64cbf4be8cbe57243c306883a648e90120f04cbf4ba947a6e98cbd404d2ea45ca29280d9b91068c3a64b892fa06892fe46f92d648e92ea0e7929e8e482fa4b786aa8a786924b992f628a866640492da1c39a8d404c6924b4860e15390121d58f324565013404901a3fe909a2b88a6229786854b9df1a4ba52e306892fe46f92d648e92ea45c839e4a792de77292ee471870e4b6972a57351bf48e83c204192ea45ca32e5709e764bd92de4b692e2378865a46f92fa75d92ee3cc9ba65a39ee64b951bf2cb80e24bb41a34ba91723b995a60e7929e0e9923a068a32e46f92f5572d5ca4ba55a757a92da0f092ea5698dde4bd8b428dd55a74ba95fa56983a628a923a2d092f557ecee606892e957ad2d63b992ea37b83a6192923a0e7929e068905a573df1a4bd55cb06883c1569cabe56955c73388f3d4bad8fa4bc51e36d8837a79849234ba89222468cbe47880924b855b7201881e2844b5f1048b5e39ea12e3cc9e660ac9d8a33286aa3229dd1325cad2325559f3848b2a5a2441310483023848b2a75d864259b9dc5561d586088823e5ef558760682565d654f32b4830256354c35949e691bdcd6a35f934506cc6f64b381b24e449af17989ad1bdd8561bd92ad52fc956903546f) (ReplayFast.packedGroup 4 0x4cb933e2ad8a163b98e760e9a05e0ea924224291ea8e382fa2949c2e0d88b3a57aa3e5738c3aa47a473f2af8dde738873e7a352a704192a55e6e1865d9821a5e65d5787c93f174bc6c64e15c672d59c6574ae0b229c5cc75ef8381195d366195925d72cc30a1c65c832c988525a048432109cb15adcd2a8798d2d509cb7234a4bcb2f28b3d210c8422b3902a5099bed210cc8e255884274a8d2930ccbe25ad484332881c207383d600f8c32335884282b4c3739d9389210c18e731884230d81de06a89561ad9c825099d2e0afc2be4fd5d2f74b93ee4e893ce377a3a174bdd4674b9d4b0e9924d751c3a64955d2f84684f530ccc8e2558c3234d9d2b10c9c9130cc95630c81da0778cfa0638f321ab9ba930dcc8e07781da07089563018e4e34a8f3630c8cfa2ee8dfa7318a9640a83d67e89a8530cc1c20738c3630c88b1748d23e0e99319747c2b67de48b32bea09a00f817e02388b1742d2b60e793b933cca5250a912633c4c971c19aed068cc960684c7731d81a173cde1e06854bf52f81a1735e22a0684f533d481a1733e36a068513f44f81a1453d14e0685ccb82181a11fec7fa0685b636d881a141ad06a0685cc778d81a1436d0da068500740181a1)) (q (ReplayFast.packedGroup 3 0x3678a422b48c8a77e8ece2aa95fa2fc83a60ea924237fa38e47a4f832ce836e19b81064d1a2f21da49d7668933d19bc6ae04183aa47a8b3a2b7933a0e992420be90da4d3866e28a932e1b19f0a39d8c8a44d8f824268bce5769336063884288389d622684a9436cb3a19b8a2a04183a60ea924247aa12e4ca8f32322947a4ce90da4cd8aba57689124229c9e4118bce349a08e3289f964cc466f0419ce2041866e4908b3a79d9f7a66893320aa933e7ba9c324cd4b3b0e792a51dad2a6041876a0ea91ea49d92e11dac1062ce934e1da81064b8476b1ab8f2e1da4b3b041932a) (ReplayFast.packedGroup 2 0x5318125317c2124fb42f30e782f11c5cc5e10842f31c5866e192868e4fd82f24e14cbf301a4092fcc2ba00f47170db839e85182124fb86ae294860e77d871633b9e152cec11232f4a432c5929919bc10619b93411dac95a442466f1ab866e04193463ce866e04193462ce836e3e0876a))))) (ReplayFast.packedGroup 0 0x49c39e04942f337f8f3a7e4412731782f24d983964978a52))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,114357),(3,14292153034888743),(4,609355678401694272516),(8,14867746340505),(11,12047289496209),(13,25546276491),(14,8667953517373066),(15,19632032900),(16,34426175164),(18,7642511608357),(19,3912690120793609),(21,58556086),(23,8883532698301061),(36,14664815948433),(37,12599998100115),(39,4440872984268297),(42,8670640303837831),(43,15973836479652),(47,8670640303840903),(48,2273100447004600392871),(52,34139094079),(53,26746787485194),(54,41434129),(55,18151611834377),(56,28635902609),(65,96949),(73,96799),(77,81040),(78,114320),(82,8811378329066123),(87,27702433451),(90,9329083434669060),(91,35990282253),(92,18427031591428),(93,8318657665518213),(94,38083211),(95,14107126602374),(96,53811851),(97,38083205),(98,7297273896444549),(99,53813901),(100,53811845),(101,4475396425771201168),(103,4440872984268294),(104,17419642186428),(105,4511953608862424235),(107,7259959083409935),(108,34136996927),(111,7297451941192012806),(122,14246310649476),(127,6132957650160657),(130,14179607584911),(131,9024756734320287),(132,61983),(146,2562975973163408393),(159,3826312857559310479),(169,34132786273),(172,17557486132382),(175,66662526),(179,14661581083782),(182,28501422229),(183,14592728181387),(185,17626478015192),(188,34022452889),(194,12599998097555),(197,33065624711),(199,12939161532441),(200,34422233745),(201,7436841672275993),(202,20573395025),(206,40183944),(209,4477016614660628),(211,33460399240),(220,6310050965820548),(221,24473320511),(224,21381065870),(225,25543128214),(226,25543128206),(227,25543126158),(228,13078081645710),(230,17547805933209),(235,76581413),(237,7633643508745),(240,8598068766211125),(241,39220176933),(242,66975412),(243,3842391036414468),(244,92837),(245,84613),(246,117413),(247,32796652165),(248,47532677),(249,60123822),(250,310078528485048634384875345061),(252,80913),(253,20217230548007),(254,12461755150993),(255,20493045880330),(260,17417087839897),(275,3912760048242185),(276,20492646374443),(277,27829026449),(278,20493049026061),(279,45962891),(280,61693611),(281,61691531),(282,28494053977),(283,8319617449154212),(284,16447353735821),(285,62215821),(287,49632933),(288,44911245),(289,62215845),(290,49632909),(291,34021144731),(292,12673878489058825),(293,49629837),(294,62212749),(295,114364),(296,25277581452),(297,31724754084),(298,31720032396),(299,31724754060),(300,31724750988),(303,37798458),(306,58536596),(310,3754182279005016196),(312,3392692600430419495),(313,6626366581143599),(314,33201937566),(316,14037734197265),(317,33325903969),(319,13238067542403637),(320,4440873385074182),(341,10774465299375634),(342,7506730054919306),(343,12600000721555),(344,16724382280342),(348,2254868888624959661109),(352,6626916070093365),(362,9023991281961013),(374,24467534393),(375,4512235083837045427),(376,24474634901),(377,17350658451109),(378,8744182524478),(379,13010166950546),(380,29040918169),(381,24340154516),(382,32796664996),(383,4223476318387901574),(384,23398795917),(385,16791892478100),(386,32796657812),(388,3842322986454537),(389,10911423485731878),(390,16792828323893),(391,10915890251719702),(392,24467522102),(394,4006810751191576243),(395,16040145816205),(397,25549431974),(398,33323806817),(401,31054196374),(403,6795584262522038809),(405,24467521593),(407,13237654558633497),(411,96820),(412,7015973527567),(413,4258024965102663224),(415,11052161512006698),(416,32935873173),(425,34291936319),(426,17419501664437),(427,129213),(428,5660993678332417050),(432,2272847925256315802244),(434,47799359),(435,39895610),(437,17478142426682),(440,6901629753436693551),(441,4620602808131479731),(443,33734350479),(444,4511354648157044369),(445,17066622249557),(446,7508379321836682),(448,32796657811),(453,2300770420452052520601),(457,8953760110427286),(458,13484352505929233),(460,32543459503),(463,4477021460677180),(465,31865277069),(470,41468474),(472,5604229980380176),(473,14314224820878),(474,52765324),(477,8744173071925),(478,11406618723912196),(479,1173569882257803485246),(480,11294247461),(484,4150820180396961430),(485,11773486375055),(489,28507738309),(490,14595962014340),(491,15695473642116),(492,15696547383940),(493,17281132122852),(499,2365785302631310005439),(502,8106795652188806),(509,208043527378743958832685169263624),(510,8988189510430372),(514,15833585258121),(518,4439755275991616150),(520,33483773161),(521,34422249577),(524,15970888681608),(527,13839371951271),(528,27557969553),(534,9024612844526756),(536,16108059989642),(542,5987717959399545356),(545,4511425017169654925),(550,16447353732758),(553,4511425016630686861),(556,605503752594999872791581830),(557,16245767637132),(560,28628561032),(563,24474874425),(564,11759150178276422),(565,34273582751),(566,11759150178276366),(567,16245362603660),(568,11759150042745870),(570,9023448234663561),(571,2310156276534588028047),(572,2273262788112291802255),(573,16383207118022),(574,14321487285390),(575,16383207117966),(576,16383207115918),(577,17556538482335),(579,12458799972436),(584,2292092597885238331),(589,4566455299665140412),(593,27824824972),(600,4370366807968269),(602,28357499529),(606,4402950633113561660),(607,4491964547178499204),(608,11969020535539732),(609,11970670340647444),(616,34017225417),(617,15147331848340),(618,17418832654996),(619,2328764938605728451220),(620,8600133716494996),(622,8192407150157),(623,9024618093459611),(624,9024756339535006),(625,3811544778657936735258),(628,15971963998916),(629,6344133946157108),(648,33341648985),(656,8883603977119924),(665,8319482699013775),(668,47270111824),(669,591413534971232147761690),(670,34290920149),(689,34010917509),(695,54345361),(696,24202299093072),(697,34022479001),(699,4439366594592057993),(703,22279762250253),(704,3840673048710671),(705,48887814732),(706,2273100658525167760019),(707,20976380976174),(708,16792832002101),(712,17626197498556),(715,4406377427793464),(717,6270866612578864),(718,6167798829357188),(719,32542149860),(720,17135753310865),(727,17557479583385),(728,7984500742729),(729,17626204326588),(733,4494186187614950084),(740,14251951205521),(741,8175715895529020),(743,17139791923348),(745,34421722832),(747,8213862748890262),(752,8142874722520726),(753,5232347847177),(754,2273317395497682570406),(757,1913227482698634791),(758,34425130712),(763,32542151369),(764,7504805369547908),(766,7634449865225),(767,31186575012),(768,7190142247837325),(775,9024411117903006),(777,2171499380150898100378),(778,16314218419850),(780,62770824),(781,33319351928),(787,13081035747974),(788,16791486146613),(793,7331287750703121),(794,17557481420975),(795,121579),(796,17418570550477),(797,9024616212310716),(798,1182846419240939062399146),(799,34426178229),(800,121573),(802,129773),(803,121549),(804,8917410466334860),(805,24607800964),(806,34022455983),(807,66443981),(809,12815647305127461),(815,33463808657),(816,17626205091995),(817,8536141875721),(822,4620604807855578812),(828,8777707388233369),(829,81048),(853,17212950832818),(855,6343445811893380),(857,605569995123327961802025604),(864,28369562253),(866,34290905269),(869,2183899827063255093),(873,34022483634),(874,17144094510261),(875,17693852422845),(879,8606190431797),(881,17350524261044),(882,17350658468020),(884,17350253193396),(885,11759150178275854),(892,17625670078677),(893,14179207291023),(905,25854794059832),(909,2292092597885236783),(914,9024754713187978),(915,34425133264),(916,64055956),(919,16449638321798),(930,4620674414092572303),(935,17556949259919),(936,12045542301316),(937,2256064555835748407),(948,17626207213756),(949,34291955900),(950,2365749202915385505932),(952,2237804076113101858),(954,4476813820862029),(955,7506870449025685),(956,77841),(957,4476534776959535),(958,3429009824908079669),(963,1206236493492571726492822),(964,8595173534886425),(965,7331287482267665),(966,17626477227246),(967,17626477227198),(968,34279874207),(969,7332599869283460),(970,17557085609150),(976,7732335187937758230),(977,203559),(978,208749),(979,7332595706436740),(980,60127406),(981,34426185909),(982,8986127918510737),(984,7191382291731588),(986,207629),(988,17626459618958),(989,24607800986),(990,12531281242258),(991,215833),(994,201509),(995,203557),(996,52221988367),(997,17555458440846),(999,17626207189147),(1000,2261910049683131898424),(1001,199463),(1002,5315868105148994566),(1003,17618531535365),(1004,199467),(1005,33191962760),(1011,11547633910583816),(1013,1967165125647685159),(1015,41506600503),(1016,213813),(1017,16800080816804),(1018,17208511928986),(1019,215863),(1020,24198324871),(1021,8735306836505),(1022,211771),(1023,196411),(1024,21381067406),(1025,8317555862216836),(1027,16868815232677),(1028,1117616278468430686767),(1029,66450101),(1030,47270107721),(1031,222017),(1032,16383070511758),(1033,6451199698348177),(1034,53840017),(1035,29032788625),(1036,215881),(1037,1118121352194846396996),(1038,20493315102218),(1039,213837),(1040,7659925611664938052),(1041,211791),(1044,217935),(1045,5984022775561750540),(1046,2256065244646371381),(1047,13484220707281481),(1048,2256098158049258004),(1050,31729216133),(1051,34425115289),(1052,16315023723140),(1053,34273058463),(1054,1118157803548867074616),(1055,199535),(1056,208745),(1057,215929),(1061,181071),(1062,220001),(1063,23380213668425),(1065,15969936550033),(1066,27554816652),(1067,7335878509758284834),(1070,203625),(1071,185097),(1072,64828040),(1074,20562050336844),(1077,7499696068109),(1080,64317077),(1081,24274246094904),(1082,14657823253130),(1083,2301041589711925258906),(1086,4618101967021958182),(1087,8667955132437636),(1089,17626477992636),(1091,14389937010852),(1092,16797136153241),(1093,5604848875937412),(1096,4477021452529684),(1097,17143959761079),(1103,14321217260187),(1106,2292093074486091289),(1107,24339096197),(1108,4620604325609191612),(1109,5916930096207273545),(1110,61962348),(1111,61963372),(1112,17611280622088),(1113,33461973640),(1114,2183901960053234232),(1115,15833180736585),(1116,26267917808175),(1117,12514070907413),(1118,62740111),(1119,7504669985289),(1120,1197078226514066123068548),(1121,4401786243832358924),(1122,4401786243312019976),(1125,22962928652814),(1126,32930621083),(1129,17688742431886),(1130,32932980379),(1131,2292129433136692280),(1132,56701575),(1133,20493046666767),(1134,39220169220),(1135,26267918594607),(1136,8597930526197813),(1137,14662791672465),(1138,2256100635178203156),(1139,17413595304644),(1141,58536080),(1142,37761552),(1144,10946969410187),(1157,17624981915701),(1160,3139575676928810000),(1161,3717098084220822031),(1163,8738250565118480),(1166,26284996521080),(1179,77968),(1180,17066905120825),(1182,12527377609785),(1183,34426702014),(1184,4006951485453448330),(1188,7497010912777),(1189,8777843493670038),(1191,28638264985),(1204,4565961478276998805),(1205,24199373447),(1206,11770663865476),(1207,17280318675652),(1208,24199086644),(1209,4476738648959536),(1210,17626196965531),(1211,34006455460),(1212,8744182530613),(1213,6274865519730308),(1214,8601228515792949),(1215,8597241716566570),(1217,66677823),(1281,8594625800462353),(1282,4511883240116152499),(1283,4474830789428650511),(1285,2183901958441824276),(1286,2256065244640866357),(1287,8597237660928524),(1288,8918926059745430),(1289,16386970984613),(1290,17144231350425),(1291,17555569810478),(1292,28635905689),(1293,47212569),(1294,32829983),(1295,2256100636117727288),(1296,12599598592648),(1297,48053399),(1298,23380216818196),(1299,4258307123239483448),(1300,7331431348992049),(1301,17622163343413),(1302,27564001425),(1303,14864787776657),(1304,15833180768905),(1305,11759152459977801),(1307,16796194539673),(1308,4406377427798072),(1309,16933634019990),(1310,34291949201),(1311,8388202029718660),(1312,51304526395),(1313,51304528439),(1314,41756302),(1315,4263986241497620),(1317,2292092596939418132),(1318,23376050819604),(1319,14246310650506),(1320,24607800974),(1322,34139045435),(1325,2256065243034980920),(1326,9024756742971039),(1327,32004741777),(1328,6450994479442056),(1329,29039080081),(1330,2291985805800398353),(1331,55465275963),(1333,50633437755),(1336,4477021450435637),(1337,4472546357176858),(1338,17480424174231),(1339,13238067541602357),(1340,17414664041093),(1341,16040145816196),(1342,97468),(1343,131260),(1345,6977933679333511),(1346,8918444620749493),(1347,12252776573075),(1349,28360124552),(1350,9023443394665016),(1355,27670125129),(1356,28628559496),(1358,19633871494),(1361,16795919009845),(1362,17557479561867),(1363,17616119818800),(1366,4566242677294705298),(1369,14183081222733),(1370,2337772031964966103692),(1371,47533192),(1372,8847526523674829),(1375,8633733098057365),(1376,66975465),(1377,7328126365360657),(1378,33460397704),(1379,15146913442949),(1380,11971014608316948),(1381,17075375286452),(1382,8883537412712613),(1383,8140189819546773),(1384,34291969231),(1385,157473952957908227077595094135958),(1386,55399466),(1387,65400557),(1388,16315023723145),(1389,4439367422055885961),(1390,61710025),(1391,4263986240721461),(1392,34291436772),(1393,17694793522895),(1394,34290390244),(1395,17419512173798),(1396,17692753206412),(1397,2183901135422660664),(1398,24202298039885),(1399,4475091667938863),(1401,17612085948441),(1402,10533713810569),(1403,17209454072986),(1404,34279887502),(1406,34023001316),(1407,17350658479828),(1408,17350658479796),(1409,34022468249),(1413,29175148210),(1415,4477021452532756),(1416,34290891957),(1418,25543122052),(1419,16245767616140),(1420,16039743163012),(1423,25924320132155),(1427,25543123588),(1428,29173310630),(1429,7331287751751697),(1430,12943191206448),(1432,24604910215),(1433,23531168391),(1434,53304491),(1435,32527967893),(1436,17488635882155),(1438,6132957785692806),(1439,8848352768280756),(1440,2337664474302238790810),(1441,31859758735),(1442,14864250907791),(1443,4620602260527876796),(1444,58556078),(1445,28507736741),(1447,27017945740),(1448,6132957785691273),(1449,11978432912009),(1450,17688741645454),(1451,4476742682307092),(1452,12530341715592),(1453,17488632469712),(1455,9023861104429231),(1456,19095687185),(1458,18826162193),(1469,8811231882058372),(1470,7335878853892539431),(1471,28103220877),(1482,4406374602403381),(1485,27952979976),(1486,16785836371985),(1489,4186672297880359484),(1491,12048901414532),(1493,2562979757172204040),(1497,3752000702277491721),(1498,12599999410835),(1499,17555203658922),(1500,11971292707461705),(1510,7328126371635721),(1511,8172413332250641),(1519,21380273284),(1524,8953900635320431),(1542,14383751438985),(1554,17418972417205),(1555,17005178898615),(1556,34291952316),(1557,19633869961),(1559,17135758298265),(1561,8597241712372266),(1562,31058927309),(1563,5604918132284041),(1565,1173410818727240891962500),(1567,14680278366460442),(1568,6626916070092853),(1569,34020645606),(1570,4402209556885172277),(1571,27824829073),(1572,8597929985124405),(1573,17616119867445),(1574,14114385648785),(1575,17626471431343),(1577,34291970761),(1579,14592978741811),(1581,6697971986495541),(1582,6569915692397938764),(1584,20217631886863),(1586,9021514956447797),(1587,33485083876),(1589,17624978237493),(1590,12526286038544),(1591,12389932116501),(1592,24452819507),(1594,16791486097968),(1598,4620604807452413116),(1600,55390856),(1601,41494664),(1603,7297966034447),(1604,14044185307789),(1605,55404723),(1606,7506318544153231),(1609,16796192172697),(1614,2201175560589974042),(1620,27417975433),(1623,13080606830133),(1624,20218438509095),(1633,40815057935),(1640,28630135441),(1641,12599194104452),(1650,8386822673037359),(1654,33333243965),(1668,17625667718325),(1671,7222131957261),(1686,6695977800504452),(1692,2292093078379196463),(1696,9023997992301106),(1697,4439156315410732164),(1698,8953906156915894),(1703,17626474072254),(1707,16449638323879),(1711,4403830231661834261),(1723,25547325060),(1729,24474904215),(1730,29165695118),(1740,2183901960054546488),(1742,20905631948297),(1743,4620072972751502383),(1746,14038809516682),(1747,41494673),(1748,2051558879628159169685),(1749,10915272179083798),(1750,4618313195390787115),(1751,25543124622),(1752,27552979590),(1753,32123737738),(1754,16247378778820),(1755,27835850399),(1756,25549431983),(1757,213845),(1758,5604642716716164),(1759,27017948296),(1760,8777707670325464),(1761,8425243860378778),(1762,32936921749),(1763,4602093623183964174),(1764,4169151857939541663),(1765,34006452364),(1766,17350658477748),(1767,31855302282),(1768,31855302287),(1769,34291948220),(1770,7754883074710668),(1771,4511425704489727115),(1772,16104964312714),(1773,17075369240229),(1774,3701240691969551),(1775,24755146904164),(1776,31049995919),(1777,4229353630354959),(1778,8319482694817423),(1779,32930621074),(1780,17281662946454),(1781,203589),(1782,166669),(1783,187149),(1784,1145665438433118786564),(1785,8318658068945035),(1786,28636426888),(1787,28506688165),(1788,27432946341),(1789,20549274440708),(1790,8776605868591748),(1791,33870084660),(1792,2337916957215948359818),(1793,8883537139820723),(1794,52089347088),(1795,8918441256908940),(1796,3302978648327917700),(1797,15966449766535),(1798,4439367835572841607),(1799,15696548432516),(1800,18423401945610),(1801,17280318675596),(1802,4511953607518947994),(1803,21380014731),(1804,14596085461649),(1805,16249398599851),(1806,8388202045202079),(1807,16662251263626),(1808,31588968627),(1809,32931145907),(1810,16862759955090),(1811,13378667734673980),(1812,14112771355281),(1813,25682597543),(1814,23380216818244),(1815,2143720754809997430916),(1816,66152509),(1817,12815647305140779),(1818,12393570708109),(1819,8178677569393288),(1820,3140512945699040576085),(1821,25854794051639),(1822,15695473642133),(1823,33484826825),(1824,4565926848232004250),(1825,16036111404687),(1826,33460398215),(1827,8318659144799365),(1828,53813896),(1829,17626477223095),(1830,8883537131694229),(1831,2183408072502833207),(1832,31588443803),(1833,17626477194911),(1834,25543126155),(1835,9024618758498456),(1836,4582389898097010835),(1837,17626476948149),(1838,2292232508724770869),(1839,24199113355),(1840,34291968181),(1841,10947103626372),(1842,12942658576012),(1843,60124334),(1844,29039080084),(1845,15145852572300),(1846,33461973652),(1847,51304494647),(1848,24196989492),(1849,13237930111314488),(1850,2898338761752727808538),(1851,213885),(1852,27567403665),(1853,16248989654703),(1854,17626208770748),(1855,211839),(1856,47412212283),(1857,34425115319),(1858,53558348),(1859,13378805574973493),(1860,8142461599575702),(1861,33468265108),(1862,33460399252),(1863,24333592209),(1864,45690926),(1865,24066471562),(1866,1985002572049323081),(1867,33341503),(1868,17626476142239),(1869,24474904213),(1870,16797136956100),(1871,32805067465),(1872,16797136956052),(1873,27688747598),(1874,26883441224),(1875,65359012),(1876,34289608370),(1877,66109501),(1880,34022468244),(1882,11759150178277958),(1885,34013014681),(1887,33860679777),(1889,31199157924),(1891,24200659508),(1892,213819),(1895,34291970805),(1896,4477021452532796),(1897,24607803528),(1900,193365),(1902,16796194517652),(1903,34426678959),(1904,28635902614),(1905,28636426900),(1907,13378667592840757),(1909,1736989333599501442574),(1912,17419646114492),(1914,9024618898758332),(1915,17419647425212),(1916,17419510339792),(1919,34291968205),(1920,7514119096196679700),(1922,27017945742),(1926,5912387943879447048),(1929,17626478013678),(1930,14317181022865),(1931,17625667169945),(1932,27836898975),(1934,34291932831),(1935,13833995626641),(1937,17418838702235),(1939,4296555239858202),(1940,28636441241),(1942,15970888659592),(1943,34022464145),(1946,14868009003144),(1948,52772505),(1949,27019522705),(1950,8918854247750298),(1952,14539333913813518),(1953,53310671364),(1956,4477021452532792),(1957,24199113351),(1958,34290919625),(1959,34279889550),(1961,12599194104974),(1962,66450133),(1963,33467740819),(1964,33468265096),(1965,25543128217),(1966,20217633197574),(1967,16448428265094),(1968,23932512403),(1970,39219120644),(1971,11758256690334734),(1972,16863704746628),(1973,17350658477780),(1974,8949360850971790),(1975,26267918560815),(1976,26267918594622),(1978,6677217972756),(1979,1173568825486730616334),(1980,52769430),(1981,8988395661241998),(1982,1108862022625356973090),(1983,11757088458445326),(1984,10947106513543),(1986,26267917515835),(1988,31595798214),(1989,13075526745105),(1990,33461973649),(1991,34425134316),(1992,8319690472528580),(1993,33468276383),(1996,8601642183247925),(1997,7047339143139972),(1998,17557083483807),(1999,16386434632887),(2000,17280317884556),(2001,34273584287),(2002,33753496735),(2003,15695473642125),(2004,26130208823867),(2006,16247378778764),(2007,11759152459979334),(2008,29032788616),(2009,8847525982609613),(2010,27017948308),(2011,27025814164),(2012,17626477228782),(2013,34291970798),(2014,40183953),(2015,34290913496),(2018,67236596),(2019,34425122999),(2020,34425138329),(2021,22967089928777),(2023,34273585327),(2025,14595008044168),(2026,17419508750993),(2027,34289082084),(2028,52769428),(2029,29031213191),(2031,29039080072),(2033,8706511870202504),(2035,17417889745540),(2036,8883743705385140),(2037,8318657663932555),(2041,27824827531),(2042,16313948932745),(2044,13238067549745208),(2045,14179603651209),(2046,17551438222534),(2047,4402210521105330229),(2049,8742591207155380),(2050,26267916727855),(2053,14106991597704),(2054,17132505542672),(2055,29727),(2056,80954),(2057,34011454148),(2058,13237652943040565),(2059,15695472822345),(2061,52784793),(2062,50633406007),(2063,4403268665779235474),(2066,2183901960056381496),(2067,6169038598510728),(2068,2183899827058797076),(2069,4263986234944020),(2071,2292127782259433527),(2072,2292093078384439343),(2073,14868009003143),(2075,17075374237876),(2077,4406372991004180),(2078,66974361),(2080,17626473549999),(2082,34139075191),(2085,14038137640073),(2087,1895035233745506820),(2089,12938356226065),(2090,2256065247200976952),(2091,49888915),(2093,27955369608),(2094,14321487258247),(2096,1173497366922792041531),(2097,8260440312333),(2098,27824824943),(2099,25540763790),(2100,13378666921752635),(2103,8917891906114700),(2105,16383068421777),(2108,2051487103508289498246),(2110,2292129434753871928),(2111,26130210138683),(2112,53555276),(2113,9024748270479539),(2115,31327619725),(2116,16797136145029),(2118,2292092596138572814),(2119,7259960828305030),(2121,24202298040397),(2123,34291936927),(2124,14592727393421),(2126,28501420683),(2127,17066905104435),(2129,77855),(2130,4620569551125407800),(2132,17416687291012),(2133,31326309001),(2135,14657823253125),(2138,24206058500176),(2141,24202299088457),(2142,31328406153),(2143,34290888351),(2144,31058927306),(2145,7328126363509257),(2146,13449173906783279),(2147,10492439893397005),(2148,7222131957775),(2149,7634449866762),(2150,14389802781321),(2151,6624438944561169),(2152,1182753896725525078029453),(2155,20149464254540),(2156,4403828994703649317),(2157,29043274376),(2158,7258857692533897),(2161,9019439255154229),(2162,14105726479),(2165,27418237575),(2167,8953760110427289),(2168,47526533),(2171,13378667731272252),(2173,39219120653),(2175,5911824375046506504),(2176,17614236609077),(2178,13378667594151477),(2180,52465695),(2181,17143954774676),(2182,26267918588990),(2183,28367743155),(2184,2256098984293591572),(2185,8178677569393348),(2187,17692232091788),(2189,17350247147173),(2190,8812479994763946),(2191,25681277591),(2192,17486879217319),(2193,25543127694),(2194,1173497823424394329102),(2195,31998164625),(2197,17557083487415),(2198,17350251357876),(2199,12390349482628),(2200,9024756742478037),(2201,52769415),(2204,5588936221332884502),(2205,12389946041481),(2206,2198916836731160961162),(2210,2292234640508090388),(2211,16455141252260),(2214,28367202948),(2216,34271477380),(2217,18156055965705),(2219,31452649103),(2220,28507685469),(2221,21247109770),(2222,7612355522146952),(2223,14179604701327),(2224,16386830994574),(2227,34548828296),(2228,16791480109621),(2229,4473854447875631),(2230,28501420679),(2231,17557085606609),(2232,8918855859934362),(2233,34426678943),(2234,2292127780511710255),(2236,34291970773),(2237,4477021452531732),(2240,7516476862385378330),(2242,4620072841106716719),(2244,26267917540414),(2246,22323212933),(2247,33460398227),(2248,16451657373322),(2249,8740413413935),(2250,66125435),(2252,40183943),(2254,25854790905911),(2255,13483184410630726),(2256,26267914632251),(2258,24607800977),(2259,34288004767),(2262,5357938585176137),(2263,8878850631330320),(2264,16797136160921),(2265,16039071025805),(2267,2198916658883004014218),(2270,33738538646),(2271,34279866001),(2272,17556666149043),(2273,52465689),(2274,26267914632247),(2275,8949358836396689),(2276,17546996429457),(2277,15146924716692),(2278,16245767637147),(2279,9021791982874644),(2281,15967523508359),(2284,17418833472196),(2285,24474890297),(2286,3429009824908079157),(2287,14313285033098),(2291,17626477190815),(2293,14661179749011),(2294,24337003141),(2295,10258700900485),(2298,4618310319376196113),(2302,4566454200273804939),(2303,1003045316364402118654990),(2305,8812479994764970),(2309,2292126543291644975),(2310,14592735259277),(2311,34421707409),(2312,31199162020),(2315,17488635880619),(2321,13755324074554),(2322,66673727),(2324,2716291240569613607439),(2326,14390073040969),(2327,9023448227847821),(2328,65092728),(2329,24755145328679),(2330,33862776929)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s26817,get4 s26817 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s26817 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x356a18a557912e2f390323f39c7e47d40b347c86c61a582fa399817e4bc920a2949d167ac8dfe0aa8aee01ba2221ee89ee02c99a648091e60ae86c200f91fe0d9a326862838247e912a06a813e0558ace73b9eee2aba1ee2428c4a709435763394290bcd1f20bc866e1a3835647791ee6368dee3fd9cde53986ea474912a44b913a0d48a6e0d79d923fb901e19f9b5619286e2273875640081aa1d8a196892435747c82f219b868e0d594e647b42f347c897a1ab92060e982f2474497b25e92024829206285866e27dd4d613f497b33b926e4818afa259866e29186ae48286c62b494f21048a2a1999f0a44b9136421909a7fc9cd280d8d5a0ae91f646ca362406803e47e8366215879a5a0496330e8d2522cc95e34b4837051803d0c9c8b220d832625996962588c0a11049632a5897229f881603e9b6222e48b30c989665a58a9629f874673548370c98426023883654583d28a64837259832622c969506fc3d205f409b13091b608b809a06f8fbd0c9c3d20c9811e16bc11a49b432749089f61f7832611f95aa25889da27b88362dc896e2598c0e373432727689ee20d8b7225b896629f897a49095160c985ae05f497b8968dce3908be645445af25e953e16b964125ec5b217295210c9c96625e83264964963436866e25b89721ab85763a492e24c0932a30689614cad49253485a652b530354d96ba16996194b8d69a54a85a658449f727b89da27d8c0a20d49f727b89da10c882a09d811e49b4953047833d22cca9e2a68a9627d8a7e49b8cf62549c2e0e081ce22c5243021a29947ad25e2449255027c4d20274efb3be941e5de470318287020a68b1205f51cf24b939624c91f9459c7ee8274607181989205f461b0b2a395182c60a186817d441c2ce3de50bf82b81ea58a449312490be8a9493f6bf893e6a341f71f481f623e40cb27889ea0324f9f5f8822a5c044e31389a01387c06a01e8339381cd1a12c49d72c98b3245449d30578c2a12942e73228c063ce8d25062cf2e441417f4d09d8e50d9242274934e05f932a4cb9cde44d909a38182fa8e3818a70b8aaa0d8933a57a82e645993450b9d136426912e42189d20b9934205f932a19b8e1a28a9c763cf95da3569de24cd49d30b99342381817e4ca8f323cd934a4d18de2233932e0e98b2e27592410b9d3420b9934628a89d2381817e4ca866e4cb8e1e4d39cde44b908671d8d5a3e7a38e4b84e1f05f82e64d188ce4ca8de22749342381866e51e9ba6614933a4cda2b2244a04a3568c8a3b442e74d092e22748a520b989d2381817e19ba38e3228cc1274ce0627493420e99f1a49049d305f9346233932a378934a2748e1e4cf8b2e4cb4e1f6688e05062c2fa2e493420629331381d1ea0ea9341274d436490417f19b817e4d39f9e4d083aa55d91e924fce1e6bd417f4d092e27388e063b989d24ce893e0c4a34a4718b424cb9302912933e593838682b93463cf8e768ba8ab600589224cd817e2428c8658b4e073b989d24ce893e38183aa47aa34a4c0a44a6cf4e0724f83128de8ca2274933a24f866e3819b0219b932e6ff8e7673e8eea4cd4e071b1932d274d3420c4893e73881de0e49b5e0d9949d1e4d5ba2598a3e51d9d1238187922fb89d124fc93e4cc93420e983aa4909e7647a49a31e19d3e47389a2363979b2148b3d24fc70e4d3932e39d87064c086b64d0893e4ce978f32da18a44c9136414909a5198a5a85d493f2b79ce1062dfe60ea901a47a9336077893e2138382522a0ba062803d5dfc10259351c31c091c15d5cb1a720559f041959d00ec03200e56e715f9f3106bc21606b446f11b84a5589c666589561f2faa4214b9c6c64b95607354a42d503cd462cf42e73cc82e51a9c6a64c147cf1f39a9d48ce4464e0521b0d49ea5448dc7647b41bb503923248681ba48a472f587a2f61cb912130ccc3233e424b0648249561c84251654278af9645089d5865e397f608999ed417c0a64b642634179ee1092c3d612c423308c973609896065b9423308c8249470df3247085662c44b7f2df94255b1cc9e22d564704f80ba00f56271929369581e1865d54a7b29e9e9955dc3121c3a2e68d3964e82b889a340801654e84ad557cdfe50a5557199866249851bb3dd92813e3cfc66614f6f1d498e93d9c86e095816e3d98f6e42e8f4a62e45bb3e391b9161d55616e8586589555755d858e5554efb50796c532fd646168955d326cefa8ee471733d8a5204d94c632f86ae29481063ce96063268bda1c55777291a36271e9d415d9c3126c156c75dd858e5df54135708f294a3cafa6e4528b00980c66a152873409f3a3cf426308f82265b1423308c9799092d76609882491b5c3a61b59286246928d1b5c92624492891afc6d61b186be0499411628c3ca729585b02ea0f14a9d916551529b4a6985a65385be647529b4a698c616e98a14a6c5b61739acd49dc5a26b3510b6cd99421689a7924bc92e24991f5436cc8a1ab4f8304992b933bc1264774c5f3398539) (ReplayFast.packedGroup 6 0x3b08ebe0958bf6041966e15d85a649b89aa00c801e0a887b20d089de57b8d222f88b3e3098c4206684a91afca4e49b46372308eae3b08ebe09580d6041866e17b96621af863633d85a62be8f322ec8c4654e9856056c15a12a4c472be80320a891ba61b84a92ecc436769862691298891afc0d63af825634881061af9f79230cebe0958cbe035810634886be7de955619b46bf598829a59b863654e8b3204484aa0a09da68ab46370a69c6a59b9cbe89d858712a8b3276984790a4c66e1c886be7ff42571ab8f323428d223ab866e0358eba55185863b082563af84aa0528c522fd8be20a49b4a88e8b3e355984e3db866e63a82f219b83aa09998e2695458b0a5a25e46c9b610a4cbe230286ae3cc8d0a3488eba19b82560358ebe12aa2d23148eae3b08e9232f8bf60418bce063a3660a48b3e35589e6613a3b2408a1320a58d650a4c4aa063866e5518586052a2d263a92fe31482aa0418c469018aa6357829218d811243a90c20a288c2076875216292424fb93fe4f4a3264c7463719b8c520a498ea33d91ae0e086b655581aa07682be18d84c66488ca66b046374c7931a4c5a11a4c344eb13084c660743070a5a131095c66e03586ae3ae8eae3b08cbe2fd90ca34884ea355830618d8b3e0959616442463719b8bb218d91090c1c4ea355848a19b8c5204192a64a38b3e2ec959e594842a0c18cf54a3c66e63a848a3be8586551846231092d61c844eb19b98ea1228efa16195464a392a6613846231084ea4b5caae0de828609382f14a9c66e1c6851658982260a182f14a3c9e619b8256613910b58986a67ff425719b98ea1228efa161954631481061188c421198aae0a5a2b680f945e0bca44a095910949dd5ca3ca51434b5953932fcf3a1ab4bfb0a781061699b060c09559230c7263db914117bc66e04192a5169c66e314810632f442b0be94e90c1c3060bea03d035cc06432842a0f580d6125843219b8d2216985ee0ce95560a3927517bc312041829a17b88c20b845a710a83d6035810610c85a60a69c1217b442b03590ca10a849611f84323018f3e34285e20ce8bf932fdb065d9944531ecf2a895a381035c6ae3ce8eae3ae8106035842a2fd8496436847e10c8cbe17b82da0a48d0a3cc8c0a31e8bfb2fe8cf531ed6521908c7a6134bfb04192721a9928e67997325ee99ae2fe9ab14a3c71a14d81da49dd6ca0bc51af82b8cf5462c4f64fb4cbf2fd843211f90da035842a3ae8eae3428f3230294422f88cbe2918c7a2cf90c23554cbf19b962604981060218c0a34882aa12584322f382e26fb8d6232f829688ba38e822858a0bca052461c3aa4f74cbf4fb83aa0a39209162d3be4de93c64ed86c639d91ad035c6ae3ce80d50edc05a2d588726f840d719b86ae3ae847e61984961628e9210c8d22342842a19b80d658994c255540d704b866e43692fa32f80d646299760ed9ae5432cf321ab45a710c9905035cc1a2d485a6315987a62a80d64314cbf04b99d26989a566978b5221b90ca40e458b1629185161c58632f524319b86663e1a02a45490f343c93f653393853e1cf864fa9d024e0515380a9db2564514719b92ce4b094964af4fcf0e993dd3e1d39e4f7901a0ea93b640a920132fccbe5824ca786c98ea11284aa0eb8f863e68fb23d291b6329886a451826e3f3514760885a260350233db866d359d02a19b81063b08f323ab91422bea38e0b68d6674e81de2789021450c71e0349ffd3f3d2766954fc367a99f21fa9705162cfc25ec858a5f14fc316f85a65eb4fbf0ab91d1056c15a6eb4e8f5d39489396c126358c66e4b092be4b1a0564aa4bdb2948bd933bcbea78b4b373b3928e57e45c773e8c9e7d0459316499461669909164c5c61649a7d16ccb3616c858e6754b372cd99e1308cd5a3d5497b0ea89792f9d83a21a982d2ddc58217dc5f605f4a6f350967e1048dcd0d9ceaa3a341e70d981e60e045731c0857205f4987283a0cd25fd5c25db95ca3c647d71f5950502cc3aa02c497b48380b248445fb17e817d170cdde6cc42f30bc9211167cb8662745831609881165c59e165951e1709551165c59616495111cfc432396473711b86eb30e8c22129459f5839562167952517ac69647c41f717a8d6a1cd873d055c0a600f40b30e78abe399914649b91de04e82fa02c91ee37b86d2521912a44b91327649cee3fb9052055817e1a792f21929d0e87b8d5a3588d7a07d84b647c98da6d594e6185867e273835229b835e30683fe0e08fc206a87625be88e107dd1ee1dd9202259920a294864a1a791420bc914673391b23019b8283c9a9a30499722e69ef9055c15650c9201055d1ee5219136426912a6dd86d22af8156482865a7a4415729c890a28582fa3b98a527469eae17c82aa0b089862608d5a1db81560e0897e1c68aa689981f647da17647f415724281ea47fa17647d8c062dd40b339991f21a586c602c976a79492022859da24828a527459eb237f85f20aa82c203386c21c1a28a47f91e6)) (q (ReplayFast.packedGroup 6 0x11ad3f64e181264b0866e4978ff64d9926e8d288424c693ba04992c24fd938625193ce8b5876a4e8413b3cc816a3af84aa0ef813a11a8f3a49b862233d82be0e9a102251a34a49292622ae91ea9128921188c12621083a648d45d328b8a2a498446b041a3b6288862219b868e15383a61748fde49a413b3ce81263b08eba19b846a1998b3a2fc813a8d88b8a42a969e5dd413b912866e1998126451988e5a781120a3827a24281aa52381392fccbf245181da78a981a09e4bf38d889aa0aea1122e28ea20448286805895a5dd446b04992c611a93e226a82ba84489b22cec3aa0bc49b329191c65318b3a1c6446b04992c60ea82f2210969e4ef9eea4e942af780912905acebe12a816a19b810626c98de0ab8f3a492897611a866e49889f63cc926926cc1260aa8ec23ae89b24968bfa48d49b33ae8ec20aa8fce04989b20e98bf24b04a231b39385095c6224d9416b0aa8eba19b868e26a8f3205a812609593624e093ea46192be539832b0bc83528e342573ce8f3205a866e09593864fb93f64d98a1e80e84fd095c16a3af84aa3ce8f323ae82aa26a81260358a162ad83aa0bc90a66fb902a09593fe4da92c64ef988e5598c3681742573cc866e58983aa0bc8ab68228d760caa04905acebe12a816a3ce8f323ae82aa26a9f6e6fb8c460959f7a0bc425719b82561998d765f199b667e9ac615090d5095c3aa4fb416b0aa8ebe3ae8106035866e288816a33c92f905aceba3af866e095875205a42572888c263af84aa3108eba0aa89aa19b8ca63cc82f20ea82564fb4ca73cc8eba0aa89aa78f8ebe6fb9abe311cf864f84c433af8eba6b74c273ae82aa28889aa3af866e2ec81264b092ae4b18a161998d7669087423cc92ce58f9ff1288ca2233d4bfb26c8bf3210926d288c66e3ae8ebe12a82aa3ce816a2be8eae3b080d6555963a66c97c249b915e04b9c223d78fb240e9ada34488420a189b25a5837a288416b69085be67d40df091816a0374bb304992bd2c2c1264ac4a2322d88ef23b8d29268d25a493925e49592522119d29230c2ae3f346eb0f481061ba8f363359a1119ec94e19e48631469a5919eca3e26887862f7a225197c69273a464f0e99385167c10619b95561939c4616798e2699464f43686ae898864e288918a1ae866e15381060b69a828418712197925a404923d197c66e0e98f124f7464f04182da19b936a4918f124d8459f0419c46188866e555a1c5161c0d62f382b20419272711866e4628586492a1c6491458711f81067118d5a193865e16186ca1679305197d35269999ba19e9ab9193c6b616183a64d9458719b83a61978de219393850ebc96680142b30eb80d61af86ae161866e4388cf65158eb23b282aa436810604d8ff20449902430815a8ad84ea2ab8e5a76983021c9966a0ac84a90ebc0d619b86be1ab858643894563ac8eca0418bb2360814a55388620b6955625d899e0eb486319b80d61af86ae16190e22ec954e36094563b28eb2052886213a88c203c8435218c6be2ec8d82035866e1ab858643894563b28eb20528b6a0418dce84c8b2a34f8296218843618d83360479e7a2c248631af8bb236086ae1618eca035866e43894563ac810684c82962ab814a12290da10b8862769802e5899b4a64a9ae266e973e2198c1a45f486310ba1320a59596400827e724988e218427f84c82966d29e7a09f4bb32068bb2035866e1af86ae16190e25158eb23b290da041843601ba29a0568bf200f80f20b44bf3041806e8a68eb23b282962ab8e8e59a4bb319b80d61af86ae16190e255381062da842e2308bf22678bb12fce13a373959611e8d3e52e9da614296264c19ab92ecc66e03586be1ab8586438954e5158eb23b290da25d896605684ea55583ad230c10619b86be161802600aa2da1039c4a25d96260eb481b43684a9161c6be035866e485829a04186ae436966e3548ece2b482e201b9d36906a13a16142b351e818e218a32256582b25998cf613ac2c62fc43af43680d664a9ae26b287820eb8866546886a3e29b4a6449ad23f2821666e8d0e09b84ea15146bf035866e63586271af8b6a0418d4615b8dce7718cf643686be2da81067018eca351856e46a8afa373991615d829e771803246e84aa3ac85de007802a20689a628f86263118121189c10635185760a7856e46a84361898385206c88e7b4a156206863210d46bf035989619b4637044a09505bcb5621c8c5a6f7816d169c6c65208ffe19f425735d93dd04ed3e28ff93e9035c2560358d4636b40d71ab8256041813a74d85a6095813a32f80d6041856a19b8f3258986a6622871e1c681da52245a7095813a0418cbe035866e74d8d223cc929a0bc962609998ee45d987904ec0d618d825604e86be2fe9ef249b413b03585ee18d813a3ab8ec23af82561698b3215988c2056c14a05648c330988c22ec803d309c40e10d80f249b4bb353c926d230c8c249b8e1e8c69bb212a48c304182e200fa33249b45a703585ee18d8eae) (ReplayFast.packedGroup 6 0x1680d619b806265685b663440630fd86ae01680d6618800e63f957a11f98e619b98d662591aa436806a3a48eca3ac85de056819a219888622398ca65280622d59c6643190ce3ec9bd646d877a5fa87de1f89f3665586e218943f7035805a19b98d611f85b661c95420edcc1a1ab8eb22d680d619b805a62598d6436800e01a8e923b285de056819a219888e3188fae0ed435f13291d5016c496003c05a11f80d619b94da537978a5f2817210c97aa5f690da5f7800e1099785003cb4630684ba2e683f60038fd60ff84523d29082212835e315a4662b28a75055c06a04f815505ad0da11f80d66b899ba05a9ac9016c05a058817311f8819016c16211f80d6122805a1d4999d016c16212284264368432035866e1699a3e65b9a462e68c1a0168b4612a8c5a43190ce4348fa642e8f6a2f486527ae800205c43f73ee8f4619283f5169c1621d4848912acc1a219886e6fca19a1f79b466658bd668e405b10c80d619b84260169a2a6d099922d1a18e3ee90ba199a465016cc1a2d5805a21c8c5a4348f6a05c448b11f80d667f99ba43684aa10c9ad66b88b46306842665e8b9a2f58fd61f788666fc951905bd0da11f80d66b897ca66e9aca306824e05b447f16986e211f82b2169848a0be85aa268448b16986e211f848a04d811209e917a0ac89a116ad17a0e3851a22645a71ab847e43680d61698e7a16a9f720ac8d2516ac5aa33d80d604185a662888c211f866e6d99cbe62545ab1ab8cf6035810616998a2230847e19b820e0b69895169c5aa0ba8cf6112866e1a38a3a4e193ee4fd85a649ba34a6384a3b0e985aa0ba8cf6112866e1a39262492926a169854e49ba34a49145ab0ba866e55585aa2688bce28e85d20e99262492923e69c926928ed31a4e193ee497914a4fd45ab19b82ea55585aa11f80d63288a624e193ee49793f639d8a3a880a0f9298c2be91285aa1b38ca211f844a035866e1a3a34244a9d9219f854a62549a343680d634945ab1ab81060b682ea16a8d8e36c9cbe11f90da03582b270f8d2516ac6ae04182da2b4896672f8cf62be847e43680d61da91ba16a48c311f810671185a9059c05a2bf9bda05945ab035866e04185a91b5c9fa2ee90ed0bac1061b882ea29886ad0bac6e20ba81060b680d619b86d619898b11b5c2ea04186e20b680d61b5a3b662c46d71c586e249780d61b542eb1c586e203588c2497925a0ba86d774186ae1b8926e2b782e679786d632889a10bac1061c586e249782be49b866e8ed92461dd92660ba8c062b79faa0a4a1010bac66e1a381da288854e5399cde0d4912e0e08fee0ba861d230c8c219b4a630359cad28bcb2a2c795fa77849ff2799fc5258c96212b49bf3cc8ed126cdb4e04d49470419c4523be45e12a476b2a289bd1b8c6e273687151b8c6e243086ae1b880d62f6810a7e289fe27c81060358e3e3678eca5738ec60b882966e18d251b8c0d67e446873638db22cf46235949cd1185c0ba59e45ef13a8a4646c43b77a190cd0e1c1264b0408702184a90cac9ee25b8bc90a4c3a60af923e49595de491416b04b8c1a0ed413b244891a7429cf22c240d71ab8f320e18cf60e1813a122847e1128ebe3ae80d619b868e049816a4ab92ce1b18f3a4b186660ca85a618882f2152890a0a1866e0a48a667ff438704e847e3ab8ec23ae80d619b81063cc83864c185ee10e861615a9ffe3ce962517bc0d604e847e3cc83861c6850a10e43873cc8afa04e848a11f8ebe3ab8ec23ae866e04183861c1966a1a19c5617b98ea3148efa0568aae09383620de82f28f78d5d1a1c13a11f80d610e4623520892244a8a628c046172be89720d89b5e2ab850e59a43870c483862a9813a00da0ae2be847e3ab8ec23ae810619b861611e940a5858c5217c9559185cf328d2926e0ca82f111acdf610f42d314484390abc47a2c980ad04ec2ae49b813a0ab82d21258ebe3ab8ec20358cf6063846a59895390b4d26e063818604184963af8eae3b08eba035866e33d846a0b4856a31442af3cc812604e8ebe3ab8ec23ae80d60ab92ce0ca86160bc432b0ea81690abc13a0ab81264ab816a3af8eae3b08eba03586210abc16a04e8ebe3ab8ec23ae80d60ab832a188c6162ce446b2be897211a46170638afa125810617b914211ac362522826e23b432b0c0955e049866e4b18a2a27d81362ec817a43a42af1b1816a0498496035866e0ab92aa192854e737813644b91360638fee4269d0a185901a0fb8b0a045843d0abc16a0ab8f3a19b936a28a89f60ea936266882f10abc66e1a394e60ea832905aceba05a8f3a4fb416b4fd938639d86c604992c219b868e19992e67c2912a44b9d9242194ee4f789aa05a98e24d986861b883524c6991a400416b29181264b08eee4c6854253182f104ecebe3b08eba035866e12a83be05a81263cc813a4e193f64b086c611a82ae55793ee19992e67c2912e42194ee4f789aa0aea1123bb931a15089b20bc42af4e1866e1a398e24d9864a0ab9cdd))) (q (q (ReplayFast.packedGroup 6 0x301a07a37c806262f82de6d9427f00397ee10996e9067c00e1389969027c00e0299ff684784ad012cc160274003035804a000806700384a6145850e3398462067843e019806a8a8419f2fd958249d406700384a614381463398d2a10fa1ba24ea095000c00e01284a633984b60358ee6083806614282ae0009a1660f998a067a1ca6c8419f0038c0a2fd8d226c68b02219886a7d39b0d000c00e305827e5f997ee2e8819e32e800216e90dd09fc00e305827e65a82b26608d222e58cba41f8f8d0acc23e2328b0e15142af0039b2a610998e09fc0a214040670128ce62618f2a2aa838a04d404b003873600380d6129814609f804a01981363e582ad019dff611a404b035827e0838c0a019800e348a10e257993e6ca9b122198049019c00e12980d6051827e04d847a3048b325609f3a2f880660ac886615c800e083857e0b882c664d42b30039b4a182429700389bd019c00e0a580d609f82b22f88c0a56080663cc9ba622c406700384a6051813611e8c127ce820e01982ea15f82e26c699360b1892e54b93a10bad60211e42e3003820e30584a615f82e20b188668759006108a3da49b42e300398f264c92265f99ff637d956d0b1cb5a86b83c5019c00e348a10e257993e6ca8f1a6c488663058dc6019857e0f342b300380d604d84a6051847a2c98c3e7ce80ad0a5cf367c7427f00380d609f82961298146338847a59a8c3e8b088fe281a2ce3c6429700384a60519e9e825427f00384a6035813e33886ee59a827e5a986168db843e3488c1e3a2427f00384a68ab8c122cc8b261bb8ce23a780d604f88c607c9f3a1088296007807a01a857a10f860609f8ce22428d2e7c48f3228295fe580855a49b42970038ce21298e9e2bd81ea40189720d897563fa95fe1c0427f09f8d226869b2a5d4844e663427f003974a6c699821139a0906ec00e08281ba610420f003915905cc12a02884ce3ea98c105bc00e129416b1f78681059cb6a503415b5228cf504ec9f20ca404f0038d1e3418d1a09d9b1268698426c99b2a013975104cc00e53f41270038609041c00e2c485f9035c00e12c408700384ad018cfbe480405b70a9071003c00e01682aa0ce8062125813a4368126035866e041808662882ea21086ae5558e925f2816a9079bf1021c062125805a0aa813a0db90da0498216003847e035866e041808649c99fe6b8973e66e97ca026982607695e6491827e48f854e12e90f9021c062125813a04980d604188421ab8e9272b96968ed816a5f2406304e812605c817a04181865ef805a0aa90da11f80d619b989663591aa25198a20ba86be23b8381016c13a035810601686e20ba98a21aba3b6056405b04e80d604181324368126085847e19b805a5559ae266e964a62c82da25d806212588425f2812e0599aca1ab8b8a2669b8a2638b366fc405b003805a049813a79d99a202184966fb875205b408704e80d6041813262883124368126003866e0a5a34a70b99a2083833a021801e0a6948a677954e077858e692959661d8c32349429719b9556083c0d667f4133083866e589813109fc12e0119bf6116413304e836e4368126003847e03593066b8973e66e9aba1c681da67f9826026c132026408711f810684c80860b8420f1ab866e589813a436812604180d662c9d36699a13e638820e89899a2161859e1b3420f035812604e86ae62c820e1b29aba19b810674d9a66638800e5cf90da6b883ca0b6a2da0c69f622798f1a397997a62b948e1249151083c106035820e8e482d9056e2f28e7413b1c58cf603590da918838628a815a09f86ae4ab8296049800e04ea1260ac4297422909273f908652092ce8988b5e3569c764aa413b54c833a0b1890a0e1813a82d828a3e081d600f427f918866e056866603581064af8d7633da14a041815a19ba4620e18a2a4af92ae27d92ce0f28d762ad8666049800e035827e35892aa0aa8de21aea04a404890a3ed92a20a28f1a14b8f1d09fc106056866e918838628a92be4ab89f64b383ca35d8ab6199812600380d67258ca209f8f820a582b37249d090a5c91226ea04909fc15a4af8386918866e28a92ae27d92ce51e8125056c21291841574259019049c12605c815600380d619b926e04d82f21b8a2e648b98da0ce85e2699415700380d6055824e0909721055c12600380d65b7825a5ea412749b84961b88063003805b0ac8445003c12649b81260038062436805a035866e056921604d829a1ab81561da9001056c12604d800e056813e478415b00380620418336049806a6d2858a0038062041833617c805a1b882b20498d8240080a613a8dca3ac827e1488439049c00e018805a01a80d619b810609a818e05e8d5e0a5829a522921633d9d0a35681168f581264ac8bb22d892c1018c05a003806a035866e635989646a806209a817a056819b7318cf5056c05a035866e003806209a98d662591aa40089b1018c35e035866e01698d6436847e01899ba592992a0ed9ae1018d0da) (ReplayFast.packedGroup 6 0x1f985e106ec06a01c80d504bcfe615c4007301800604b8d263378cd22269c6104bc0063229c61001cc0604b817e38685860c683b606e95ae31b8c827e483ce11c80061678cde1cc8df20b69896140940e173835d001cb4e6ef90b242d8fb23e2903a0019ec90f3cb4e11d83ce87da0c63e6838a42085126ef859d06ec3b61618b4e0c6816e3498512147838a6f1832904bc12e3018d2634d8cde334889a12180860f698ce7e49c620c6820e11c926e06e826e0ca448712085121479c620c683b60f3838a687832904bcc8a56b849a12184b62f59f92718831a0f3926e33d84720859f26076930604ba196151832a0bc859e3f18f9214983892fcc43a144816d2f9cc067df4bd73cd81312f4cc8a76782952f2d5ae25898cd2f1c6921c682f12ecc39e4fb4ba35658f3a3744b9b0bf9c19208ca1e27d47d781b87d613a45830b685810d5c8220d54a2f5e997a23a58495003c00e28b4b9700397452ddc00e3b6496300389611aac00e1aa45b300385b1165c00e165470300387012d9c00e2dd4737003873515cc00e15c45c700385c5181c00e1814b5f0038e05092c00e092418b003818924fc00e24f49d300389d12d6c00e47049d700389d52d5c00e5614b4700392e92cec00e73e4b370039b8d2c8c00e6e54b1300398992c3c00e6ea47fb00387f92c2c00e7034b030038ed52bfc00e7144adf00394592b2c00e4bb4a7700392d10f0c00e0f041a300381a11b9c00e1b94a6300396e528ec00e31d49f30039de1270c00e3d449bf0039cc926ec00e40149a3003910d261c00e336494700399c924dc00e3c5492f003a0a523bc00e86748e70039b59232c00e791448f003848d230c00e71c48b30038b21226c00e63e486f0039659212c00e62d481b0038b111f4c00e330431f003831d1e5c00e614477b003a3091dac00e513473b0039c011c5c00e55a46ef0039ba51b8c00e31a458300385811afc00e5a3467700386751abc00e53e449f003849d010c00e010446f003846d1a3c00e2d946830039ded19bc00e597466b00394b1194c00e5e046270039af5185c00e6bf461300397cd182c00e6a446030039b11178c00e68145df0039a6d16ec00e3b745b70038ed1169c00e60c459f0039b29163c00e6be458b0039aa1161c00e64f457f003992d15ac00e680455b0039af1140c00e62f44fb0039a4d13bc00e69a44e70039725138c00e51a44d700395e1132c00e68344c30039a9912ec00e6a944b30039a0912bc00e5b344ab0039749129c00e65c44a30039a95125c00e5e444930039709122c00e60a447f003975d11cc00e673446b00399a9116c00e604445300399e1113c00e5ed4423003972d0ffc00e6a343f700397f90f3c00e5f543c70039b1d0edc00e6c9438b003998d0e1c00e6aa435f0039b2d0cdc00e69d432b00398410c6c00e68642f30039b010bac00e57e8c7277a42e3003884e860868624d42df00384a222784a50b1c00e12842af063926d09fd31a0ea91e507cc00e2138b221f481f25aa423f0638135067cc9e05b41233a189c1037d5fa5708f3d018c04601886ee02e87967ce809f6f08421018c0463a781520008ee6083806210c804a027820a18080de0f4817e48b8e4a348966a89e409f0838ee60118002018843201286ee3a79f3a027817e48b8602037c00e3c58d228fa9a19012c00e6a899e265c804a5cb409f0f48001018c6ee01181520008af63498d2a3cc844201c809e02996a2250893a23981ea0489f3a25c83622ab80620f49c428ab40638f58ad9011cce6332819e8ab800e0008ce633880623428d123c2819e11c823e5959452339800211c8046037800e339820e21b91e609f9dd66e3427f0038b02135997d011c00e339800211c80de01187426bd40df00397b61ce97cd011c00e0838b460008ce6109886e0f48f6605f91e60b7800e04a84d65d09a8e01187ee19a80dd08fc00e0839a0e6829a025e4886e08f97fa595827e65a84265c287ee2f1427f13e91e508fc00e0838b465e49a0a37d809e65a970a3c58046459419f00380623c28d123428ce2339800208384ae01f823e6839a0a2d1827e509809e067996a184970909fc00e6669a0268297fa13b91e6319842665a9bba247893250b423f00382ae0188f0a3448d0a3cd8ce6000820e0f4817e08f8426319827e0b182df6e3873a60442c700384c24a4922a199972d09fc00e66f873a66a423f003827e67197f265999c208fa19109fc00e13984ae01f820e0b1998209f92925fb427f003827e08f922a19999710b1c00e0b19b1660d823e3e49c090b1c00e0838c1a2d18b9a2f58fd664387de21998323d88be50abc00e3388ce612b8062342800201f94260278441018c00e3388cd633980020839a1a0f683d2570817e01899ce06e9842082a2be0279ca65d49b5a15a825a487922269d41bb00391b64a48fba5d48f461098432914406300383d205f83da7eb8ce2339847245e97d661082220189aaa48b8f7219981b9018c00e05f8ce6)) (q (ReplayFast.packedGroup 6 0x755869675f4003013926e027804e01787120f9827e000806202b83d226f8c8e5ac813e82540af0f4816d018dba201840031c486b60ca8b36000409f013805e1c483e649b827e06a871202b8f0a000cefe2518af64008a8a2a783d20698001013c05e1c483e602781aa0139d2202b8f363c281b502bc31a23984de13384721679aae0e2404f40b81122798a4609e828a4009fa62aa804e0f484461cd8d223c6409f017812e02781128789d1e70b91168ef832a34885cd027c05e1c483e674880ae07381ee12185da0e184523c2858a13184d211a809e12941ef3cd86ea0c688e63a7847102bc3e602b412f1c483e688f837e04b80af0ca80ae116412f0f9871288f9d220c389ea04b8d8a06dc4861768452137858904bc6b63c29ebe13d84ce0e240af3cd85da121405f0f980e20199622121805e17683fe1b281ee4d981b64db405f03883e604b96224a782b27b5805e0f480ad017d622017a2a10acc0e20f9812e58884860f7893e8a886c904bcbf63018ee6560927e3488d0a3458f2a38083d204b816e00080d6370977e05184be1b296b2156858e15a848a13782b112fd66682b91050f9c3e614080e212f870e0f298a27ce8d0a1328742189450311580e285f84be1c38bce0f983ca7e798a27ce85264a18d125df87362e588426fc43e70c4870e0f944bf1c3831271883e723586460f483e615887fa2cf43b7338a34d07bc6ba19683fd038ce920eda12e3cc86ee1e586be11580e218084be07b936112fe12e1bb8f321dc935a07bc65a0e140e3038a12e1bb8f3201984568ac84be24981ee4d88692378865a05f8f56356916912fc0e284b86ee3cc80664d68692378865a05f8c8a3d58c7e3568d928129fae2428d2d07bcf321a48b62308817d038c45678ea12e01986ca4d9931a37887961bb93ba28c8f3219693de404817e31f8c8a3d58d5a364909e7eb9b7643d882638b406714080664e3a12e4d4865a3cc86ee1e5937a1e992326b240674e1806612f40473408045019c06614081b61c3851e4d480e2893937d038c65a3788456246905a82a817e35a93820e980e2492406706d851e115a0e64df891a140845628ca16a428901e4239b76422904601981b6147930a07b87be5dc919675a938206a84de14191c63e5927a1d5451f2af84563288ce24df891a1efa176422904675a81ef2c4937906dc1b63398712019850211581ee3e5a24617683a649186ba0ff41ef1478abe85d81ee076908e73b9dce05f87120e983aa31391d1147cf221c484b614781da0ea8761147c3a6891925506dcf224df8502115806633981b638393521968e02376891a416a0aa05f8d5a35a93821b39112649812e2b39bf106dc7122af89063ca937e2a18e620f2a1764239cee3a69c4e356938244486cd019c456140869e05f8696019870e1c493520ea8de219685ea4538b120f9937a1eb892652da0aa4e08d5a64986cd019c69e05f8696147937e01983aa15185e9019cabe115a176424908642290461ef869e05f869606d81aa0769ece4de8c8e0f4806603541b714081b61a7817e1a58f963179b5e14f93521178de21969ce64e083d21019105147cf221a7817e0ea85ea45381de2528f2506dc6963288ce63388abe115930a4df891a1efa17642290467d78dd64de81b62c485e9140cbd612144f715a8f0a0c644874fb863a4fb84868e484f5121c4560ed850212193ee28983a6498851e246a37e4f4451f4e293ee2afa16a4239cee83499a24f886f604483d212ca2ce0c645034c783b64fb8abe115a37e4f4891a1efa1762c4908a4ef904646584de75a44871a593890edc3b64fb93f212192060e8a07a49744874e19f1a8bc9f763cb86ea4f7817e0b698de1a485010edc4560e983aa0ed8bd24999f1a48343b74fe8f321bb87964ef93e22d883b63568f566764457115848681e8571121e2124e9851e4ea848611593a288492b20eaa37e47d451f11587964e78a1e88492b284b93561968de21bb93962b09e3a4c386a63cc9376404817e31f93a22c08f562a08d5a364a04a7eb890a1f39565115d3ae4e883a60e7924e4ac84564e98ee61478a522d0945e0d8a38d115d3a20e78e1a1158dde4e88a2a4dd93aa4ac948244b90861b4817e27d86660e9939e38a83aa4938ad235691f60be958e26aa36270b9fce13a88ca7c046d34dd948244d909a4e8a3864939d764e783aa29c91f670c988e5599395151d14e59344573b993a23a484863cf93764ac86c61a583a625e82f249384561518719173c3d211145872528f3a322898677c45738e1924d149dca67ce928601144874e892b275293a212185264d585474eb92f205f8e9225e9e52409939e0aa872d149c4864eb93a23a4865a1b49e9225e99a24e744874e884864e785264d583aa47d93765ca80e205f45271c391c6147c3aa47d44874dd8d6a4e88a2a4e6a0fe447911a0ea909a42191f65769c764e593561c38f590f3d3ee0e9839e4989e764b143b71f788661dc86be180435f12c8492) (ReplayFast.packedGroup 6 0x9c843205b85166bb81350accbe22fd82b21c044d36f28085034c6b606c9b7203444cf1a4a0210f0cc9a6e283c1131cf9e09682365b8422b131825a08a9805131d6f208d971d0b9c25a08a980909bc1963ce8c8a1f484c636882e6061817a393827609b9cc633d958a45042e71338ad63228f3a30182e634d8986257906e49b44cf3ce84c636689d62b9926d131cf3a32285b512fca4e11543c768e874e0f144af54c8cf512acc6e05b448b118816d121d84a3d5415b0569539066c8ca0664473084802d11adab60ff859a694441f68887ea68b43fb0e792b50f9c94e115432312483221324243096824212543df124824e12b421b5c3979608697fd0f3c74e194439b03596860b1438b3cf813109ec27a0e24393813850e0e2d6c200143875728f3d0cac2fa07c431b4c6839e4a8430f08e830e12c423b099823a0fd425f0c6825d0c9d7be07c43231fa85e1097c4b209784910c6c26609684a90c3c23616942f318284a21f884c10b2c95a11541f35229b7903ec5b267e40b30bf803d024c0fa11540471f08455001c046481897a011921248191f21b1809205f91da47480b247e8aba0e791de0be800600b8a2a27d892248091ce2448ad256391fe42f9b6e1e48719001d1f2011809205f91da47492121b18a523ce80067e38bc502cc04648491f21b1809202c802e05f8f3a1a08c8649b80063a08bc633b889902cc046024817e48491f24818a2a27d9482199920244b926e04d90867fc8d5a76e946e1e68c8627c88ca57e9eb640084126468719024c04648491f21b1920604d80924808ab60b28ad602c84561aa802e520892249b912a2469b7647f9e3232181f26da9f5a23080826d88aaa42f82b672c40b302c81350b2d1f2024920204d926e02c804647e92062858ab64848e761b184564739eea248a05e0aa802e74591ed024dd7649b404704d92060008af647c82f2480879629e920e00b926e17a8a2a02491fa0c680460b29f52446a34e0c342cb0be802e28f89662bd8d5a8d7911264982ca2a2833e7ad8f0656d431b29e8af602491fa0be802e1e5920e0c6a35e0b29f690c6ca2a7d4911a8b9830f42191210bcd1f248180022ad8a160bc86ee84b9e3a62991fa1a991ee479802e1968de2404817e0279cc23e891fd0bcd1f2481800248385ea49b8e6a0bea07a293802e47282aa25442d789094be37d42b35038b6509fc2ba2b384ea6d89be5095ca4a6fe41ef35081ee34d87b634b41ef3aa8f3d06dc9660c99bed069ca9a0eb86828964197065926e3ce8c8a16d819636687d2035808606984322f288ea6c2873d069cc8a3ce90161618bd60018c060b9896230c41973228f3a30189622b9412f0458455048d17a30e886211e40e320c845502cde7249b40af047845500bc02e4f493ee0ea839e0e9920a4b1926207782fa4008b920e3938a2a28a9e2aa845600086b61bc93fe4ef901a4229cfe832a341027c0023cc95a256e8c7e572406757c800100bcbb200b80664b188c65f493ee0278001019d2c6019809e4fb40930248195019d3ee00b931e11580022468a264ff86da019946629a8a5a1df40674119052422913285d8a5e862402f019918a2ec92c600b80ae0fe897a4fb40af00b8bb24b1839a462402f4e280ae4da86ba2ec92c601993fa1a5918a4fb817e00b93fe1c4a3920f2995e0bc804631e402f1a594e602c835200b40af4fb8bb24b1a34a18e409f0f38639019d3ee4e28c8a0198f3291893fe39d80ae4f88ab6285809e4ef81221158b62249901a356a05e42288ca4da90460389ea5048d38a4ff86c64fb9b6e04893d206a81da24495da482a0c27a09089027d3ee027a46102bd38a0198f324ff8e764fb8c8a2b4812e11580ae3288cd233a8cde34493d21a18eea16e93be7d995f904bc0663cca4624ff93ee19e93be04881da18e41232ae9b6e4f489124e286c6048908a2b883aa1749e0a48241234e28e7673f89c6486923902bd38a0198f3291893fe39d93ee28980ae4ef8aba249901a817908a4da90461c18312038839214f853a123841e1188685038c1aa07e91964f440af4fb809f2d58639019cc8a16d80620198cd2337984a918938a4ff99da1b182f21c19c4684f8335019c06232287d24fb8d2e242a4624ff8066115809e4ef832218e409f4fb8a264e28e762aea05e3dd9369019d3ee2568639018cc8a3399dbe7899e3a1b8a0820488e0a2a0868e2cf846225f4003000817e0f98bd612186661158a320388066718805e01382fa018936e1ae8de215383aa48381128e4988e4c893d6404891a4f989c22bf8a4685793c28ae87ae2ae85de13987ea575406336f8abe882911e0ea909a47ba176623935d017d3f236f9365013e46a36f8255000c3e61ab8712000804e748914e0f48ade018809e522805e02b817a57480d502bd8568b3a3bd027cc0226f40631cd8cfe8a3405f0f9948a3de82d672d848617699fe6ba84de609404f0f4902e04489e611196b27478766560a2dd000c00201980e2)))) (q (q (q (ReplayFast.packedGroup 6 0x4de83027ac834a00b95be12f46f3197811200145cb044814e6fa935116fd32e1bc8112063937a05e83da0f5814e4d493861bd844210386fe4e09c1e1c59eea1dc8b6217285be18247170b280e11bfca4613a9e691bdd386044818e4de814e4d48c06158802e56f9bea4e046f3044932e05393524e18436111840e2f386ce063818605e937a00f8b5a3568c06158802e406866643946cf1b3811226f82791bac6663778aba5ab8d960aa86e11b4c17a00f46cf80792ae07694a20539351193c18e17a448f07781f107dc0e603f82fa07681f1062cb82174414f4e183aa183938605393820628002193924a123939207d839e00b92ae1b48a520be968a0d280fe03981f1123c64e492818a000938605393822ad848e00b839e1968de24aba07673982fa0aa91021b8909a85d937e170c1de019448f193a07a492418b4e186ce062814e4e085c24e1839e4ab82fa123937a1b89eea2d88d5a1728e524cb46e312f812e0cf448f4e1839e4ab860e06386ee32786d2197962d062d3860539382285860e0aa83a6492848e327818e0e792ae1b88d5a5129b7643d908e71d8a7200b890a062962e1b446e33279dfe23286d1123d3861d6814e4e0937a0aa93867ba81a304b84be7d8414f170860e4e186ea2b483a60e7874a49292ae2919d760be958e1b8802e28a8de20538d5a71d910242683420ae9c4a068937a45a95da406890a4df812e01185a1068cc9e0639fd622f803e2a981ce400414f2b482fa5639d76291896626aa36274d848e39e9dfe75481a280b814e052448f12386d11bad3861709c620e9839e49294324ab45c34e183aa80885c22888a460be81120d245c34e1875a4e183aa17093860e9a0191b8c2fa1b2c1120d345c34e09386285860e00b865a0ea83a649286ca4e481f600086d21238d5a1709ff224290f66dd9c5a1db8c8a083a39a21a93791b4c2fa7ad838207687191b2d3864e0865a0ea83a64928de22ad86ca077937e1b480020a586ee356907a4de46d34e1938219683aa3788d6a51c8ea682a876e312890a244937a06388b51b2cde24e18066400937e2a28b020008d6a51c8ea682a876e312890a244a39a4de46bf1c486bd1b1c12e0a246bf076838d1aec04624046ab04a8046115468f11594f6168414f0ec814d19ec04623e4217085a3590a3c21691642030858201081c216081420b0858209001c28e00142870a180050a2c28a00142cb0b28005046c11a00140ef03b800504bc12e001418f0638005197c9560014653252800509cc272001427709d8005040c10200141e30788005076c1da00140eb03a8005073c1ce00141d30748005075c1d600141df0778005070c1c2001417b05e8005061c18600140e7039800503fc0fe00141cb0728005071c1c600146471ae865d18eca6e7f4422f0d89cb1088c6fe08b41730888171189cad62dd4367350836513fca1e13f46173278715147ca7e14746030078e8d17acc9e83742973228295177c7de29545d31f787b116cc7de1ea445720e845516bc82a11545a320b8455167c942115459b2048455164c816115458f1e18455161c78e115457f201845515cc802115456b1ff8455158cc0a115411b0468455156cbde11545471e28455149c80e1154503207845503bc0ee11540f703d8455043c10e115442b28f84550fac7ca11543b31f1845504aca4a11540a32cc83e9004c0a20ec812a004426b7ec8455091cc0e115422f32da389086c50200041130448005066c21a066822e0919761066d6d208896ed052d5fa62185b9034c0d23029bf1034cb8a5a580d228e81161108bbe3228d25034cb8a5a5808e8549bf228f81b6045826a3638dba3ad8eaa11080d271b883a27f868627e819a0529c5e34a89fa2829b8672883621e587261cc883d066dc3602140d36fc80d2066426b045808e5a59bf22e2a1520348c8a09a423308c82830a0800509aca3e16e95fa71b819b256926d034c1160348339056c0864b68279053caf63828a11034d6966fc8a3e46c80d1047c25a09396d5034d69613a9d760238b8a8549bf228f81166df8a0204780d209e814e8fe40d36df8a027d8a0362a88aaa3a08e7a39f9b522fb842a0349e5a2569f16001411f5a59bf20459b7e13a954a10a86ad045c15a045811e6fc41170568076045811e7b4411705680760669d761ea95b2045419b056819a0479fe9066c15a01d819a045c11626e419b01d87ae2c78a6205f415b3228076151852605e826a0669ed203b8159066c07606645271498b21151cc8a149807626e452716b9bf1147ca9606d88ad141cbe25af441f20c8456141851e1079715147c7e21fb9711141c8321159a2e5c687e6689450309b802d0e4c39210f44f72ca896e5a044ef24c892a4ee40034fc83aa001839e4b28b560e792ca0e992660ea800662393d64f08aba24484ee115800228994028c993228d2936e8caa05d13bc39e4b283a649983aa79d8005139c3d271844ab164861615f85a213b443311884a904dc1ba) (ReplayFast.packedGroup 6 0x2da95fa09b83ae00a81920608ad62c08c9e028868611b98761c686ad028cafa2ce818e00c8ad63278ba2214975622b836205a898a0369b61015d3ce088936500ac56200c8c9e00a8d2a3348686015818e327803234a80a206785120d5843d028c056064818e327803234d8eaa2b5851e3bc80ae12f96f6038845622389fa2ab83060cf405709b817e00c8c9e134823204680ae555822500acad62c080323278d2a34d80561a18cfa2bca0267d6884e1728586151940e2cf818213d8306028802a06340a37b0879100ac36a00a81fd015c0322b58c9e2e8858e7c8404302b877d00ccad6047865e268836600ca3963bc40330d980320478c9e09282ea0108d220288eaa268893a19781960158ef2264897632780d6060824a2b58b0221996f613a80f210f9c168e982d610580c66a284c67b6871a284878206c96750d9c0320478c9e09282ea01080a23aa80d62d9830612788850bac17e8a68595010c11e32780d60608ad62c0865e0f9819605f80a235680562d18b3a0108a9a39f92820ba8dce1778b6a2ff42eb36c850628e42d354c86f9065cf3a0288d9a00c8da6367811e05f82ea2f68581047c65e015848206580a20478c9e01584822b582d222f884e2a98a8e7f583d62e180323bc80f200f950e0aea06e373880a34f8aed0d5c0ae3bc411f01584820b48c9e2b588be213811e2f38b0209e82d611043171509319047c05612082d21718d22047979d0b4c3d601584820288b8605f803232782d20d585d2758898a0f584820c58ef221b84260f58482188834258982f6417824e08d97590c5cc9e0c5435714985920c5cef2056dfb60cf82f605642d3028816a0f9417712f8a4617440fb45b8a11028c3e6197817e00c881a27c8e8232785ba77f800e01580322b5848205d83da2c2814a17480a211780fa0b489aa3bc42d3912817e72f8412589871a11a40fb885835672f40a32b58c9e16e81760f680561208b0a17480a27aa802d028c00e2b583da05289f22a480562a68c9e2329282102817e05380323a4886670f86661a4820e2c190c603e84fa16284a63e9854e658405700c8ad63278e9206783e601580a216d85ba05381760f685d205f826e3488d1200b86661a4867613084fa12e860a16283ba34e875e3b840a315d82d23bc836605f819e2e1805681b95fa3738d3e0eb80a20b483d635683e600c8ad65bd8b0224e85de0c5863e190840245b969228445df00b8a32589a08a38a83aa43c4377520814d0d9c0a20678b8601583e60f585d200c8da63ce83d62e18c9e2ce82ea2f686262fa8dfa0608d264608cf5028c2d20288a523bc40a306780562e1a06e57e80560f989de27680323278086221817e0c1802e1778ad62c080a102fc69205340a332780860ce80f20849b620539ec24af88224b340570158a460d9405732780568ec889602140572b589660678b863638d9e0d98576060889626984ea03c80be0158d2218c40573aa84ea3278ad6723817e367819e3638966105840e101868658980a20318b9a6a18376015963518cc3662b58576060889626984ea03c8441028ce163c080a102fc2fe3278b3a0ba8a925088bc21f58d262ed80bd15dcc9e02143673bc82d3327818e02140db7ed8ef100cc3e615d919a00c85762b58c9e0368e8239e836629d9c466f3802a0a782d226988b209ba06e6ed816645b9bd218c84390b4c0da15d9bce0a79c463a08e7a0d980323518b820ba94223849bd22ee8c9e34940db15d80da220816a0b4a2e22be89b10b4c5762e085d202389a1069c11233d40db00c857619780da25c89662a581a68878c929069b628198ef1036c6821978576327802e0b49bb603588862be821203642d32b590e2269403315d8d461ed80323738a460abcef2197403315d80323aa89de2768b864668c9e22180d500cc7b627789da3518ad63278b461b997566f380320ab8b6a2e1819e11e82d234942af2ce8c9e373863a26282ad1edcc9e3918d9e3668a526f3801e17482af0ab862515dcad6327800e16d857615b87c21ed814a2788d223449f3d1f0c3e62b58c9e29d9d420038576007802a15b87b61748b0a06387c279a8ef11f0dcd208547b705f87b62dc8b591edc3da32789a22e3478f01f84f1043c10e1e347b315880ae17347af6e283391eac11a15885cd1e9c186001479b07682851e4c1ea172478f03d803d1e2c45e13c434b09194290b0deae00f82c203f833902cc0b20d245bb2a08aa216e40633cc80611e1c9324f3477f0ec84551d9c89280b476304b9eb11cfe02e061873d139c4e60e6475b07782891d0c16e22a82c51cfc006046810280b473305184f11cbd17a23d472b1a5814d1bfc3e61bdcc8e34a46f3011859e7fe46cf16b811611546bf8c4a21a08645cb2138679053d3860e9814d16fc1da528430307686be1c49ef5053c14e4e142231ca8221053d24a0ea830216f82c20ad814e4d4811255b83d210386d21b345bf04483390c0d32e0539352044938616f85ca4e086f2)) (q (ReplayFast.packedGroup 6 0x2384f207f419b02380426bb808201d82c6143819a0a0419f0108d5235084aa17e4197023818a01084321ad840210293065729411062cb7a2db8d2905dc51a05b414302084f2050a1a100cd7be00c416b265899a049415f18a8105037c16e1d182c5023c01e1668592022c042111401f010801e02280de05b408b007804202082c5007c08e010808a007816a180801e037804226880d605785b209d84ad05ac47a2c689a280b408b0238042022808201d8b5e0e49b9e035408b023808a01080de00f89a203480d680b963209d8b1a2c78b8210f847a106857a1814027006802605a8ef1023c01a023416b0ca83f1023c0de010808e05e80d5023c0de057408b02280de023815f01089a2034408f010815e843808d057c08a037815301080d5037cb7a1d940d3035816e0208731031c152030c0a6081408f09d8445013c0a608540430378ef2037815e01080c20f480d205d96b60138c061108bbe05a808e2e2825606d818e05e969680b84562828a0627e80c607b803e36189962cf900e1b59ebe0d89ca21c94177010815e037849a05acef200140c3013808e2e282562f9404f04c83d205f80de0348b8a00b8f3e55580c27019c6213e8cf67d1814e01398e1030c17e555802e000817e35b9c6212e404305781320f480d2000817e037816a8ed804200b8f3e35b8d22344844208983ca03481b6372959a6e6898a3ca8cf61c480c1010c1b6037815e0238b8a095804204c8e4233d8afa38e8ef2110928a05d97be6a18bc212387d905dc17a0708279010c0de33d8afa05780de0f4816a8ed81220238b8a0958e1a04c80d2000817e06d8d2234484423958a0e71884c211484ba1628d7a6ef90823f49b3a11696fe010985905ac08e2e283d203480de04c817609581b633d831205a8afa0ab8a1280b856905dcf3e34483ca7ce8cf505acdfe3838f3d057c0de05782ae866415f2e280de0238ef2046a02e1748ace33d818e1e68b0d056c2e645840b72848aae3c380b5037c0de0f4815a082834e55f8339037c15a08880de22588922e2808e05d83e630180861749b82885846617b415b0f480d2000817e00b8d6e08880de22588922e2808e05d865e0f985d2082815a2679406096824e5b640df0888b8a02380de174816a0579dba09f817646c40df15883d202b8222062816a00a815e2e2808e05d80d206d845627e83ea34d86fe3cf80de7eb9d5209288a60658085062c15e2e2808e05d818a02b82460d28a06115418b088816a0578b8a02381761749dba46c827d05acc8e088415f0888c8e0f480d205a9c9a37285e6088820a2e2808e05d9fb605781820b4415f58b815e067416b0f482220238b8a06285d205a8ace3619c8a0a8a31e6d8418b2e2808e05d80ae09181890a8c02a5e688b9092d62e0a89b61088c3d22e2808e05da02e02b9fbe034800205f822200b962635b833a6e282271a784b9088c0ae09190c21eb9429034c00e034420b04483f22e2808e02ba02e17480f205d82fa0ca83420ae9b624b68c8e02141ff1e681da05e948a0a280ee00f41ef395857228441af61289f1067e3d600f4197120917a08c418b86d8455059d8ce0e1415f021815208c414b1ca8001048c4221d39705047c66605f40b7352a42d028c15e30a808501fd66a1cb40433478442143808500cc0b607f402b2ca8b160038ba62f88d2a7eb8cde2ee8f3e00c88b6035808e00a85d22b38b0d00ccba60038b2a2c58be234a9fae3cf8bbe7538b1661a8be234a8cde2e9800e2ca9fae3cf8bba2ed8b26147807e063818200a80da3bc81662948a1230c9a860cc89b100ac00e04a85ae1638a41003c00e2f880323278d2a00c800e00a826e32785ea16ea06e5b1898a185879e2158a962ed8bba6a189b100ac032003986a2c58ad6327818e064802a156811e22b80a20108ef1047c00e00c986a00a83b2156826e32785ba223a06e10a85ad00ac0320038c9e064818e2c5826e2b58b02036802a81b83ae07b8ef25bd8a460478be234a411f3378bb62ee8166284402b06380da06481820038b162b58b0200c8c9e27c92de2f88d2a3378bb600a9182028c1763bc402b912820a06b8722611400f05f80322b58c9e00a800e27c85ba232814a70992de19387a22e28b6e060819e34a917a04884ce0c3402b00c8c9e00a80a25b185ea2148686062808e03540a300a826e05f8032327818e00b80a234a811e33380da05386661a484a1059cafa08281ae540411f00c80a2064802a1a1826e00b817e053818a19986920bc40a32da95fa2ce8d0a028811e327846288e411f0288b6a09b802a2f381920638d5a2b58b0205f803232781661a18b3e1748d3e8e6811e00b81920609aee3259cc658985164bd8e2606782aa43d83be3f880be175411f09b817e3bca1de58986a61c780be0ff40a32da95fa2ce8d0a09b802a06481820638ad62c0817e00c8c9e02881b21c8811e1a182e211b820a06b98765899815047cad600c8c9e21488ae05a89b1036c91e1e140a3) (ReplayFast.packedGroup 6 0x94864aa40c705880bb0448279013ca260a1816201340770b286c5013d01a4249032423903e42290462498aba211803a7e5887e06a8ca2312828a4558d2900ec1564654033194875900ad23e8c99269009c12e091808a008c2461c5401b05f84de1a48321003c0220038075005c016006400f00e8ef200e800e008802a32381920fc80262999aed009c182031803a02e800e33a80da037810e0fc82f603d819207c400f031803a00380da03781820648ef203080f604382f607c83f1003c02200a8c8e34d800e02e95c6333986a03780c60008182064803a0098a520388e3a36a803205f869e08e4027008802a3238d3600380ba5718cce2bc80de060819200e804e0388e3a00c91a617289ee00940332bc803225a88f1013c03a278812a01391a5038c02a4499cce6e040df00a808a0318c8e00a802200e841e03880da24c9cf60c540c7008802a00e80c611180425cd825a10740c7031802200e8c8e00a8d363bc80ba3c2800e3cf80de02e802a00387361c68042109985e55790e22e7a235037c02200e8c8e02e80c606081920fc97be14b8176010913e0e040c700e83f23238ef20649aee02e80221cd804244f9eb502ec02a00886f502dc3a2497402b3018562037803a00a83aa003802275584a21d484b100ac02e003803a24c826675584521ab838a196870e4d9400f0088c9e00380b600a80ba1228be206b957257e40bb0f4800d00ac00e0f48022327802a003906a02d81822b5873a031800e36e8c9e2b580222f8856261285d27c840b70088c9e0038d2a0f487360f48bf1015e07a00b402302d8056064818200e893a00882ae02e817e000833a17ba2da84c82f60d3802e3728d6e5ce822a5898206325820102ec2ae02d8182227819203c803e0bd8972008817e0f9893a015800200e83f22be81f282b83622219ff604d852e39883ca0538d261a68f3e74682aa17b9062461402302d893a064818200e83d20b783d23bc83f200880fa7fd820602e956d03ec32a03c84463488159008d74e6bb80220ca850a27880f254140d30ea9319015c0b600381820f480d2216819200e893a0f986ee3488056111843a103803e1578215015c3aa4fd80564c640d300383d202d889e12280d202d889e00383d2122808e761984a2e39509034cbe23488485031cdb600340b7034893a00e8ef20fc80b60238c8e2378086090900203183dd034c03a3bc83f2034808e32388de7ad84e64004097025a1e200f40d302d808e3278ad622f966a02140b702380b63278ad67f588de003803a2b1808603483f1037c3f200e40b700e83f202d8c8e03540b7023803a02d8c8e23780861179c6203480723bc88ee1459eb5034d74e73140b7023803a0f88ef232388de021974e400401b006820500ec65e00e40ab02981c282b803d024c0fe33d40773238029016c4be04b85a100ecc8e063802b05488b5009c0aa085400b0108432009800a14c853e00a843601da17a417870226782b100ac02600e400b00280260108436023818a010843201d802a25980928558116016a02e0b1842a15f8d3211781666a1409325980762be808e062804210c874270e845e5ef803a03e8bae5188b3e6a18d3e353810500ec04210e402b01d8afa023818a0108432037a17a1749c1e1178d2a04e850215f8092228888a32797be00f836202d400b009808e062800a00e8076174802900ec04210f803a08f862d00ec08e01080d600e82c5002c026023804200280d21d0851608f8231034c042002808e050851600e80d20a241430b18536020813e13c81d233d812754c803d00ec4761458231002c08e0628076002a02e00ac0ae33d400b010802a0b1845e035808e062843210e8c9e2228ace01d896603e81268ad81421c7984e43f803a581803e2ab80f20029e95050c9662bd95ca02a9c2a0b383c9049c0fa2b380762599d42049871e2bd95ca02a803e2d9829e2eb940d049cc9e1c2984e43f9672749940e70a961e0029b9900ac08e062804210c805a1d088aa223851634a88fe00a80fb262898e049402b163818222a8076259808e03e871e61390fe749802a6d8849e02a402b00e830a159802a2cf40fb0638af657280aa6d882160bd8bae03e405b01d808e062a02e654811a1e28535009c08e062804205a805a148850a0b1874280b8142046802613c4143010808e05a805a0508522023804205a850a02380420b181960fc8179065c74213682c505ac08201d82c61438231016c142065808e062804210c840a1018b3e067805a06681b6117816a08f803e0a69c1e0f082ce05f41b7037853a12b9645066c08e10b8d2a22a84766548539016c04210c840a2cf896e10180d60b1845e05aa2b60dc805a05f819a212405b00285fe016419b05f9c6232783c105ac1265038c9a17d4143065808e062804210c840a2cf819a14282c61d081b605e814235081ed050c52214282c6020818a1d0a02e1ae80de1028b3e25b8afa05a814107bc40a2cf8d5204141b7020a02e))) (q (q (ReplayFast.packedGroup 6 0x4d9876200b404f003801200693f6076931a1b681de4f38cb61af913206a93ba41491961ea403b003801207381c2006803e0df93f6076931a1b681de4f38cb61af912e44c81aa4ee90524658846236890a23889ce26d803265487ba3fb912a6dd803a013822e0b393de1a38ac2260812a1db802e1c58bce818404f003801a00481da4fd931a1b681de4f38cb61af81aa4ee9132414919621188e21ee837e07381c200f8972236890a00c837a654817e01380521a384be0b640530038afa10a9a8616884562ea8b6e010899a6e28246274815e569404f1b8925e05386920c7403b25c8afa4fd82aa1b8822e7b098de15293de187842a18a936500cc11a001401300693f6003801a2ba93ba468804e74b80324f3884600e94a205393667378dee44a912e44c913640c8f7e3fb9052016890a0b29efe1ef9f963288cae01d8082033827607d925e19582ee28da2721878f420cb855252980520044083003803a52893660539cde44a913644b90323fb8aea37b805a0b2913241493ba00c93ce211890a7bf9f963288cae01d913a4078e7674b948a09e8186002817a731803e2a2835261f9e4e4f7817e186925e19582ee89c87560fb9d560328dba8ec407700382ca764814e39d94a24d980324f39d2e4ee807609e8186002817a7318a8a0d4987e19193de05f861a49786560bb867289c40771ef890a4d98dee0db8aea033827607d925e19582ee28da2723d09e1a05c874e19a405b00394a24d980324f393ba0a281f649782ee016952e1ef8a363d0866e1d395f5016c28a0a1806a07f403b00380324f39d2e4ee931a00e8002399a416016403b09b802e3778039016c2ca0a1828a01a817a03b832500ec00e4ee803a3bd93ce00cc65200c810203a8029013c01a4b0a146084802e04486ca09e82f60bf8e1e1b440238cf86bd006c00e0069d0a003801a008a10100ec2ca0468289008c00e00e801a00893b24f182fa01d838e05386b639d804e16f978e4c4404f003801a4f1803a0be814e39d90020d48a8a01d8a2600893b22469eda4d681f6737a05e0a2912a8ac808e764861a191817d00ec00e00680224ec93c606a803a07081da07393121b68cb61af913244d9052426a1020be804e13a86e22468dd5013c00e8aca176068403b003801a0fe4023003801a00881de7424023194801a0a1828a01a802100acf4e07c4023003a10202c9d09006c022006865200a81a60a2402b00882a6008801a07881b207581ca194839e33d831a00e901a4229cfe00a403b00381d6072804604b84be01680061158082049862d00ac6be3289092421802a00b8112036402b28a8dde46f80023228d2a2f38e2238ca33a356811e4aa88ca025401b008801a0e792b9008c01a2ae802207694a2053802a4f6803a4d78e762498a26817402b076948a194803233a828601a947d008c02a00886520778032522806a013901a42283a673f809a02cc0e60ca409b0af923e51f86da32886bd013c1de194867a2a9885e731402300a801a4c593da1b6802200e813e07383a649582fa1b882aa01e84ea00f93ca0ad817e0d186ea086403b01d9d45008c01a4f693161b6802a2ae8926406908a3fe9cfe1af8ca200e814e38d802e09b80020088696112894500ec00e24986da2ae99520e99256013803a4d7404f0539eb238d802d00acafa0068aba00a81de0739316464918e4f686da013860e053831239d809a2498a26406a0c238d908a4238dda3798dea00b8ffa73f9cee09b86be0008caa1a59f5287b8c4a2d4808642b844a8ab8fda1a2867e2c9835a45b85564a58d7e4f2409b0b2800604b9d45013c01a00a81de4f693161b6935e00e82ca001812e0a4403b37b8aba2498a26830814d00ac01a0a186524f6828619493161b682ca406908a73f86be32c8caa4249032289918e464827a033890a2ae814e8028e362728de61fd40237b7935e05383121a583820d486b1006c01a00a804e00881aa00e827a03382860b28a26406909240ca1fe2449e1a4229cfe00694a205394aa02694820af409b2d281aa0a182ca406908e73b802e09b800239a86967d4a1ee3568c4a21c808628b86121429bc60f3404f0068cf500ec01a33d801a00e802b0e9802900ec36e2118aba2448162006802206a803a0b2901a423903e21f8c4a4228ffa2898276528814e52a818605e9cc60d4809a000826e232802e35685da822a04900ec04e0a283a633d806a07f8029008c01a244803a0b283a633d802a07698021d385a5006c9122ae801a06a803a0b2812e001816202c8ae226d8a2a7b3802e412802240f887902cc03a2448aba422908e411903e7b390561ee876e016401b24488462ae8076289901a00e87be422908e4248ffa4119cfe40f9086234804e031905621f876e1dc8c4a02e82760e780b20be90020e3814e0d486b6026800209b88ca1f4802e3568d225209c764fa937275d87060069325026ce6a1a5993a1a284e202684d502cd2be54c8a46061817a02c40db09b9eb2) (ReplayFast.packedGroup 5 0x344033003814e00184ee00c83aa00dc002004814e00982fa017936605f8de21968b2e24340330048f320a58b02568809e3568ab23768e0205f88ce15ba04a1a498e20cd40273bc8005007c7b205f401b00183f20068f3600b80620008ce61c4907605f83ca7e786663ca8dda053941a017401b0049d328f387127d240130fc800700181a604c800e053801217080062bd8f363cc80021a5801a3bf87123c2801e009839a09c80a6070837a01c8b7e028803e25c8aae2b6803204ba3d613a8a4680b89ad00cc00e001802609c814e0048f320008696006870e3cd802e17085da128a10254b8119009c00e001814e0048f320008696006870e1c48f0a0078f3600b828634781ba035a19a03a832a176876a840401f003995201a948a04480ea7488836251401b0038006006995201a9629006c006004801a01c80aa58a401b03582c630b8d0200d830211e40070018562001808a1c54007001801a009801e1788752182401f003801d009c00e0068006009801f0078b6e1e9a02d009c74e0049a2a3cc8149006c0261d3874a3f08042006843d009c00600985e2132849200787ee12c40271d48006110860a006c00e00780421cf801a0a28c8214a8735001c76e00180260c8875213087ea0484027001876e1d3874a3f0400704c8bce1db80123cd8f323488d0a00b80020a28006084813e1ca835e1d4814e39a943e009a34e33d92be17b89b1009c0123488d0a0a28d163cd802e0848bce3cc80021ca820e1db835e1d48ee600981da7218049009c00e4ad92c24aa8aba21a9c9d004c0320048cf5006c00e062873d004c01a00c92c211c801a014804e00493f600c92c21b7802600e931a01681d6072803e54c93de09b9eb20b080024d9877605f405b00393ba4f3952e1ef8cb6008403b0038052013802600693f600c92c21b793ba00481aa07881c607493ce54b803e21187be46582f654c8022412904e41493de328903e6dd903244c8ac2286949a1dc82aa21d87f20cf8c4a2f38a5200e8f3e3494053044803233d404f00c8092003802600693f600c92c24ee801206a87a619493ce465905244c8396497803a000943a521802e7ac936500ec26e053948200b402700680324b0821200b80268514033003801a4ee93f600481aa07781c207681ce4f3931a21186da32d86be44c905223691962428032061803e82b800e00481aa00693ba07793ce4fd81da4c686da32d86be44c9052465803a013817e198864a199925e)) (q (ReplayFast.packedGroup 4 0x1912e421808e0098a460fc82fa0069ff2356a3b26498002538817d006c666770817d005c016003803a00493f64ee800a1b682621dc8ac224291a24678006150948245c86be29a8e7239b8cb2006909e40d90663b89041006c08e35c8d7642b900a1a885e1005c00e00e80124fd93ba44a912e6dd9086427949a13f8d5a0aa8e5205f400b002803a4c6400b001803a0fc8ef20029d5600582420078496124825200680ad007c24e1d4844d006c00e12c84960a3821e07e83f5005c00e0fc8ef20be81e613c806a01e825e24b833e07e828e12f400b00380060fc8ef20be81e60028e1e13c400b00e80124fd800609b802e0fc8ef20be81e6322801616a800a2c881be0538ef20fc92e6208869209382364f7847e2918ad264689a5005c00e05b878e02140130098056003801a004814e00982fa001801e1c3a12e0eda34e8b9838e72a8002344801603084f21a58935007c00e001803200784ee0a383aa00d8f320f1401f003802600787960a58d5a00e93ba4d993de378865a50582aa09a403b0ea8005007c0060ea814e009805e0074033006801205380260be8af60018ce2019803212f859e01186f201f8a822a58aa62c0985a2849eb60008f061a5877a) (ReplayFast.packedGroup 3 0x689164f38046007802615880ae115401f00e800612f80b5006c00e007803a00693ce0118016001800a150801268e8f3e3bc84be15886cd007c03a00693ce005800609183561aa401b003800a00e80124fd86da4ee801a0014017003800a00e80124fd86da4ee8006242801616793ce006ccb653289ca00840170018ef20038016001828e000c00e00b826e000803a4ee80124fd80060fc82fa7f9801a1a79cba4f785ee746401b00183f20be802e294800a12d801205f834e7469eae17c806e1c68dfe1b0401700e80124fd8a3200593de0dd800e002803a00493f61b693ba))))) (q (q (ReplayFast.packedGroup 2 0x5c5401f0f4817e19999ed000c00e001801a13b8016002854212c800202f817d000c5ce003800600684ee005800a150803a0079366000865a67b4003006800a00e80124fd86da0008059007c10a03c8016001801a0fc800a00e80124fd86da016976a07a8029006c00e005803a4ee8006) (ReplayFast.packedGroup 1 0x63bc800e001801a13b801600285420048002301802e68e8d163428f3e68c9a363a4801e63d8aca2c88cc60518636)) (ReplayFast.packedGroup 0 0x0)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2009:=zu 38 0 [36,34,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2382:=m.sepC 46 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  intro h14 h16 h22 h32 h56 h64 h78 h81 h84 h88 h92 h93 h112 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u96 := (R u32 (m.sepC 31 (by decide)) 32)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s26817 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 28 2 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u84 Z967 84),(R (R (zp true [13,61,62] [] 0 0 (by decide)) u14 14) u78 78),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1866,(R (zp false [6,23,39] [] 0 0 (by decide)) u88 88),Z1866,Z1866⟩,(R u120 (zu 51 1 [55,59,35] (by decide)) 120)⟩,⟨⟨(R u84 Z179 84),(zb 59 4 (by decide)),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1167,(zp false [6,39] [46] 0 1 (by decide)),Z1167,Z1167⟩,⟨Z2047,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z2047,Z2047⟩,(R u120 (zu 55 1 [54,53,63] (by decide)) 120)⟩,⟨⟨Z348,(R (R (zp true [7,13,41] [] 0 0 (by decide)) u14 14) u78 78),Z348,Z348⟩,⟨(R Z1357 u92 92),(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,bk107.2.2.2.1.1⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [13,22,25] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1592,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),Z1592,Z1592⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [29,30,63] [] 0 0 (by decide)) u64 64),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zu 62 1 [63,58,54] (by decide))⟩⟩,⟨⟨⟨Z35,(zb 37 3 (by decide)),Z35,Z35⟩,⟨(R (R (R u84 Z1040 84) u88 88) u92 92),(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),(R (R (R u84 Z1040 84) u88 88) u92 92),(R (R (R u84 Z1040 84) u88 88) u92 92)⟩,⟨Z1890,(R (zp false [6,29,63] [] 0 0 (by decide)) u64 64),Z1890,Z1890⟩,bk113.2.1.2.2.2.1⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (zp true [7,13] [16] 0 0 (by decide)) u14 14) u78 78),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u32 Z1209 32),(R (zp false [9,63] [40] 1 0 (by decide)) u64 64),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u120 Z2081 120),(zp false [17,30,39] [] 0 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,bk113.2.2.2.2.1.1⟩,⟨⟨(R u16 Z364 16),(R (R (zp true [11,13,25] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1410 u92 92),(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zu 59 1 [57,63,51] (by decide))⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R (R (zp true [13,25,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u32 (R u16 Z1633 16) 32),(zp false [3,29,30] [] 0 0 (by decide)),(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨Z2522,(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),Z2522,Z2522⟩,(zb 0 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 44 4 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1127,(zp false [3,53] [46] 0 1 (by decide)),Z1127,Z1127⟩,⟨Z1970,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z1970,Z1970⟩,(R u120 (zu 53 1 [55,49,21] (by decide)) 120)⟩,⟨⟨Z283,(R (R (R (zp true [13,28] [32] 0 1 (by decide)) u14 14) u78 78) u93 93),Z283,Z283⟩,⟨Z1308,(zp false [18,20] [46] 0 1 (by decide)),Z1308,Z1308⟩,⟨Z2177,(zp false [18,29,39] [] 0 0 (by decide)),Z2177,Z2177⟩,(zu 57 1 [56,59,61] (by decide))⟩,⟨⟨(R Z402 u88 88),(zp true [11,26,59] [] 0 0 (by decide)),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1488,(zp false [30,53] [46] 0 1 (by decide)),Z1488,Z1488⟩,⟨bk109.1.2.2.2.1,(R (zp false [24,51,63] [] 0 0 (by decide)) u64 64),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,bk109.2.2.2.1.1⟩,⟨⟨(R Z772 u80 80),(R (R (R (zp true [13,28,41] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1756,(zp false [5,18,29] [] 0 0 (by decide)),Z1756,Z1756⟩,bk113.2.1.1.1.1,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 51 5 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1151,(zp false [5,33] [46] 0 1 (by decide)),Z1151,Z1151⟩,⟨Z1995,(R (zp false [9,33,63] [] 0 0 (by decide)) u64 64),Z1995,Z1995⟩,(R (zl 54 0 [55,52,62,38,22] (by decide)) u56 56)⟩,⟨⟨Z328,(zp true [35,38] [32] 0 1 (by decide)),Z328,Z328⟩,⟨Z1324,(zp false [20,33] [46] 0 1 (by decide)),Z1324,Z1324⟩,⟨bk43.1.2.2.1.2.1,(zp false [20,29,39] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(zl 57 1 [56,59,61,49,41] (by decide))⟩,⟨⟨Z499,(R (R (R (zp true [13,14,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z499,Z499⟩,⟨(R u32 Z1575 32),(zp false [3,5,6] [] 0 0 (by decide)),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨bk45.2.1.2.2.1,(R (zp false [27,33,54] [] 0 0 (by decide)) u92 92),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zu 61 1 [63,45,29] (by decide))⟩,⟨⟨(R (R Z904 u20 20) u22 22),(R (R (zp true [13,37,61] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,bk113.2.1.1.2.2.2,(zb 20 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 31 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z971 84),(zp true [14,22,62] [] 0 0 (by decide)),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1875,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),Z1875,Z1875⟩,(m.sepC 52 (by decide))⟩,⟨⟨(R u84 Z184 84),(zb 61 1 (by decide)),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1187,(zp false [9,17] [40] 1 0 (by decide)),Z1187,Z1187⟩,⟨Z2051,(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),Z2051,Z2051⟩,(R u120 (zu 55 1 [54,63,39] (by decide)) 120)⟩,⟨⟨Z352,(R (R (zp true [7,13,62] [] 0 0 (by decide)) u14 14) u78 78),Z352,Z352⟩,⟨Z1365,(zp false [24,33] [40] 1 0 (by decide)),Z1365,Z1365⟩,⟨(R u107 Z2241 107),(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,bk107.2.2.1.2.2.1⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1618,(R (zp false [3,23,33] [] 0 0 (by decide)) u88 88),Z1618,Z1618⟩,⟨(R u49 Z2505 49),(R (zp false [29,33,63] [] 0 0 (by decide)) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zu 62 1 [60,54,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 38 3 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R Z1064 u22 22),(zp false [3,6] [46] 0 1 (by decide)),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨bk109.1.1.2.2.1,(zp false [9,17,29] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,(R (zl 53 0 [52,55,49,61,37] (by decide)) u56 56)⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [11,22] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1266,(zp false [17,24] [40] 1 0 (by decide)),Z1266,Z1266⟩,⟨Z2088,(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),Z2088,Z2088⟩,bk113.2.2.2.2.2.2⟩,⟨⟨(R u16 Z368 16),(R (R (zp true [11,13,37] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1417,(zp false [29,30] [46] 0 1 (by decide)),Z1417,Z1417⟩,⟨bk107.2.2.1.1.1,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92)⟩,⟨⟨Z618,(R (R (R (zp true [13,26,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z618,Z618⟩,⟨(R u32 (R u16 Z1642 16) 32),(R (zp false [3,29,63] [] 0 0 (by decide)) u64 64),(R u32 (R u16 Z1642 16) 32),(R u32 (R u16 Z1642 16) 32)⟩,bk49.1.2.2.2.1,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨Z87,(zb 47 2 (by decide)),Z87,Z87⟩,⟨Z1131,(zp false [5,9] [40] 1 0 (by decide)),Z1131,Z1131⟩,⟨Z1981,(zp false [9,24,57] [] 0 0 (by decide)),Z1981,Z1981⟩,(zu 53 1 [49,61,37] (by decide))⟩,⟨⟨Z292,(R (R (zp true [13,38] [32] 0 0 (by decide)) u14 14) u78 78),Z292,Z292⟩,⟨Z1312,(zp false [18,30] [46] 0 1 (by decide)),Z1312,Z1312⟩,⟨Z2197,(R (zp false [18,33,63] [] 0 0 (by decide)) u64 64),Z2197,Z2197⟩,(zu 57 1 [56,61,25] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u32 Z1520 32),(zp false [33,53] [46] 0 1 (by decide)),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(m.sepC 61 (by decide))⟩,⟨⟨Z776,(R (R (R (zp true [13,28,62] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z776,Z776⟩,⟨Z1771,(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),Z1771,Z1771⟩,(m.sepC 50 (by decide)),(zb 17 3 (by decide))⟩⟩,⟨⟨⟨(R Z162 u20 20),(zb 53 4 (by decide)),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1155,(zp false [5,57] [40] 1 0 (by decide)),Z1155,Z1155⟩,⟨Z2017,(R (zp false [9,53,63] [] 0 0 (by decide)) u64 64),Z2017,Z2017⟩,(R u120 (zu 54 1 [55,52,22] (by decide)) 120)⟩,⟨⟨Z332,(R (R (zp true [7,11,13] [] 0 0 (by decide)) u14 14) u78 78),Z332,Z332⟩,⟨Z1328,(zp false [20,54] [46] 0 1 (by decide)),Z1328,Z1328⟩,⟨bk43.2.1.1.2.1.2,(R (R (zp false [23,24,27] [] 0 0 (by decide)) u88 88) u92 92),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zl 57 1 [56,61,49,41,25] (by decide))⟩,⟨⟨(R Z506 u78 78),(R (R (R (zp true [13,21,22] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u32 Z1579 32),(zp false [3,5,30] [] 0 0 (by decide)),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨bk109.2.1.2.2.2.1,(R (R (zp false [27,39,63] [] 0 0 (by decide)) u64 64) u92 92),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zl 61 1 [60,63,57,53,29] (by decide))⟩,⟨⟨(R u84 Z920 84),(R (R (zp true [13,38,59] [] 0 0 (by decide)) u14 14) u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨bk107.1.1.2.2.2.1,(zp false [5,29,39] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,(R (R (zl 51 0 [50,49,55,59,19] (by decide)) u20 20) u56 56),(zb 23 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(m.conC 11 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R Z988 u81 81),(zp true [14,38,59] [] 0 0 (by decide)),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1879,(R (zp false [6,27,57] [] 0 0 (by decide)) u92 92),Z1879,Z1879⟩,bk113.2.2.1.2.1⟩,⟨⟨Z189,(zb 62 0 (by decide)),Z189,Z189⟩,⟨Z1191,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z1191,Z1191⟩,⟨Z2058,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),Z2058,Z2058⟩,(R u120 (zu 55 1 [51,63,39] (by decide)) 120)⟩,⟨⟨Z356,(R (zp true [7,22,28] [] 0 0 (by decide)) u93 93),Z356,Z356⟩,⟨Z1385,(zp false [24,57] [40] 1 0 (by decide)),Z1385,Z1385⟩,⟨bk43.2.1.2.1.1,(R (zp false [23,33,39] [] 0 0 (by decide)) u88 88),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(R (zl 59 0 [58,57,63,51,43] (by decide)) u64 64)⟩,⟨⟨(R u16 Z577 16),(R (R (zp true [13,22,61] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R (R Z1622 u93 93) u96 96),(R (R (zp false [3,23,63] [] 0 0 (by decide)) u64 64) u88 88),(R (R Z1622 u93 93) u96 96),(R (R Z1622 u93 93) u96 96)⟩,⟨bk113.1.1.1.1.2.2,(zp false [29,51,54] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 41 2 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1072,(zp false [3,20] [46] 0 1 (by decide)),Z1072,Z1072⟩,⟨Z1939,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),Z1939,Z1939⟩,(R (zl 53 0 [52,49,61,37,21] (by decide)) u22 22)⟩,⟨⟨Z247,(zp true [11,41] [32] 0 1 (by decide)),Z247,Z247⟩,⟨Z1284,(zp false [17,29] [40] 1 0 (by decide)),Z1284,Z1284⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zu 57 0 [56,61,25] (by decide))⟩,⟨⟨Z372,(R (R (zp true [11,13,59] [] 0 0 (by decide)) u14 14) u78 78),Z372,Z372⟩,⟨(R u32 Z1425 32),(zp false [29,39] [46] 0 1 (by decide)),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(m.sepC 60 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [13,26,41] [] 0 0 (by decide)) u14 14) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [5,6,30] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,bk49.1.2.1.1.2.2,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 47 5 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R Z1142 u88 88),(zp false [5,20] [46] 0 1 (by decide)),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1986,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),Z1986,Z1986⟩,(m.sepC 54 (by decide))⟩,⟨⟨(R Z298 u78 78),(R (R (R (zp true [13,47] [32] 0 0 (by decide)) u14 14) u78 78) u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1316,(zp false [18,53] [46] 0 1 (by decide)),Z1316,Z1316⟩,⟨Z2202,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),Z2202,Z2202⟩,(zu 57 1 [59,61,25] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [13,14,22] [] 0 0 (by decide)) u14 14) u78 78),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R (R Z1544 u14 14) u22 22),(zp false [39,51] [46] 0 1 (by decide)),(R (R Z1544 u14 14) u22 22),(R (R Z1544 u14 14) u22 22)⟩,⟨bk109.1.2.1.2.1,(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zl 61 0 [60,57,53,45,29] (by decide))⟩,⟨⟨(R u32 (R u16 Z794 16) 32),(R (R (R (zp true [13,35,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨Z1776,(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),Z1776,Z1776⟩,bk49.2.1.1.1.2.1,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨(R Z167 u20 20),(m.conC 3 (by decide)),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1159,(zp false [6,17] [46] 0 1 (by decide)),Z1159,Z1159⟩,⟨Z2022,(zp false [17,20,57] [] 0 0 (by decide)),Z2022,Z2022⟩,(R u120 (zu 54 1 [55,62,38] (by decide)) 120)⟩,⟨⟨Z336,(R (R (R (zp true [7,13,21] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z336,Z336⟩,⟨Z1341,(R (zp false [23,29] [40] 0 0 (by decide)) u88 88),Z1341,Z1341⟩,⟨bk107.1.2.2.2.1.2,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R Z510 u78 78),(R (R (R (zp true [13,21,35] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1583,(zp false [3,6,17] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (R (zp false [27,53,63] [] 0 0 (by decide)) u64 64) u92 92),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zl 61 1 [63,57,53,45,29] (by decide))⟩,⟨⟨Z926,(R (R (zp true [13,41,59] [] 0 0 (by decide)) u14 14) u78 78),Z926,Z926⟩,⟨Z1849,(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),Z1849,Z1849⟩,(R u120 (R u84 (zu 51 1 [50,55,19] (by decide)) 84) 120),(zb 25 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 35 2 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u84 Z1031 84),(zp true [22,38,59] [] 0 0 (by decide)),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1886,(zp false [6,29,39] [] 0 0 (by decide)),Z1886,Z1886⟩,bk113.2.2.2.1.1⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 62 3 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R Z1196 u88 88),(zp false [9,51] [46] 0 1 (by decide)),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2067,(zp false [17,29,39] [] 0 0 (by decide)),Z2067,Z2067⟩,(R u120 (R (zl 55 1 [54,51,63,39,23] (by decide)) u88 88) 120)⟩,⟨⟨Z360,(zp true [7,38,59] [] 0 0 (by decide)),Z360,Z360⟩,⟨Z1401,(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),Z1401,Z1401⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(R (zl 59 0 [58,63,51,43,27] (by decide)) u64 64)⟩,⟨⟨Z593,(R (R (zp true [13,25,35] [] 0 0 (by decide)) u14 14) u78 78),Z593,Z593⟩,⟨(R u32 Z1627 32),(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨bk113.1.2.1.1.1,(R (zp false [30,33,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(R u120 (zu 63 1 [62,61,55] (by decide)) 120)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 42 2 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R Z1091 u81 81),(zp false [3,29] [46] 0 1 (by decide)),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1962,(R (zp false [9,20,63] [] 0 0 (by decide)) u64 64),Z1962,Z1962⟩,(zu 53 1 [52,61,37] (by decide))⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R (R (R (zp true [13,21] [32] 0 1 (by decide)) u14 14) u22 22) u78 78),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R Z1304 u81 81),(zp false [17,57] [40] 1 0 (by decide)),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zu 57 0 [59,49,41] (by decide))⟩,⟨⟨Z386,(zp true [11,25,26] [] 0 0 (by decide)),Z386,Z386⟩,⟨Z1468,(zp false [29,57] [40] 1 0 (by decide)),Z1468,Z1468⟩,⟨bk45.2.1.1.2.2.2,(zp false [24,29,57] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,bk45.2.2.2.2.2.1⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [13,26,62] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1742,(zp false [5,9,57] [] 0 0 (by decide)),Z1742,Z1742⟩,bk113.1.2.1.2.2.1,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 51 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R Z1147 u88 88),(zp false [5,29] [40] 0 0 (by decide)),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1991,(R (R (zp false [9,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z1991,Z1991⟩,(zu 54 0 [50,62,22] (by decide))⟩,⟨⟨Z309,(R (R (zp true [13,62] [32] 0 1 (by decide)) u14 14) u78 78),Z309,Z309⟩,⟨Z1320,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z1320,Z1320⟩,⟨Z2206,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z2206,Z2206⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨(R Z485 u14 14),(R (R (zp true [13,14,35] [] 0 0 (by decide)) u14 14) u78 78),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R (R (R Z1569 u78 78) u93 93) u96 96),(zp false [51,57] [46] 0 1 (by decide)),(R (R (R Z1569 u78 78) u93 93) u96 96),(R (R (R Z1569 u78 78) u93 93) u96 96)⟩,⟨Z2329,(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),Z2329,Z2329⟩,(zu 61 1 [60,57,29] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [13,37,38] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1781,(zp false [5,24,57] [] 0 0 (by decide)),Z1781,Z1781⟩,bk113.2.1.2.1.1,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨(R u84 Z175 84),(zb 59 0 (by decide)),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1163,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),Z1163,Z1163⟩,⟨Z2041,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),Z2041,Z2041⟩,(zu 54 1 [50,62,22] (by decide))⟩,⟨⟨Z344,(R (R (R (zp true [7,13,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z344,Z344⟩,⟨Z1352,(R (zp false [23,33] [46] 0 1 (by decide)) u88 88),Z1352,Z1352⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,bk107.2.2.2.2.1.1⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (R (R (zp true [13,21,47] [] 0 0 (by decide)) u14 14) u22 22) u78 78) u112 112),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1587,(zp false [3,6,57] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [29,30,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64)⟩,⟨⟨(R Z957 u20 20),(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1858,(zp false [6,20,29] [] 0 0 (by decide)),Z1858,Z1858⟩,(R u120 (zu 51 1 [49,55,59] (by decide)) 120),(zb 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 28 5 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u84 Z968 84),(zp true [14,22,26] [] 0 0 (by decide)),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1867,(R (zp false [6,23,57] [] 0 0 (by decide)) u88 88),Z1867,Z1867⟩,(R u120 (R u84 (zu 51 1 [55,59,19] (by decide)) 84) 120)⟩,⟨⟨Z180,(m.conC 0 (by decide)),Z180,Z180⟩,⟨Z1168,(zp false [6,51] [46] 0 1 (by decide)),Z1168,Z1168⟩,⟨Z2048,(zp false [17,24,29] [] 0 0 (by decide)),Z2048,Z2048⟩,(R u120 (zu 55 1 [54,53,39] (by decide)) 120)⟩,⟨⟨Z349,(R (R (R (zp true [7,13,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z349,Z349⟩,⟨Z1358,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),Z1358,Z1358⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,bk107.2.2.1.2.2.2⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1615,(R (R (zp false [3,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z1615,Z1615⟩,⟨bk49.1.1.1.2.1,(zp false [29,33,39] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zu 62 1 [63,58,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 38 0 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R (R (R u84 Z1041 84) u88 88) u92 92),(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),(R (R (R u84 Z1041 84) u88 88) u92 92),(R (R (R u84 Z1041 84) u88 88) u92 92)⟩,⟨bk45.1.1.2.2.1,(zp false [6,30,39] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(zl 52 1 [53,54,60,36,20] (by decide))⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (zp true [7,13] [32] 0 0 (by decide)) u14 14) u78 78),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R (R (R Z1224 u20 20) u22 22) u56 56),(zp false [17,18] [46] 0 1 (by decide)),(R (R (R Z1224 u20 20) u22 22) u56 56),(R (R (R Z1224 u20 20) u22 22) u56 56)⟩,⟨Z2082,(zp false [17,30,57] [] 0 0 (by decide)),Z2082,Z2082⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z365,(R (R (zp true [11,13,26] [] 0 0 (by decide)) u14 14) u78 78),Z365,Z365⟩,⟨(R Z1411 u92 92),(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk107.2.1.2.1.1,(R (R (zp false [23,53,63] [] 0 0 (by decide)) u64 64) u88 88),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zu 59 1 [57,63,43] (by decide))⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [13,25,59] [] 0 0 (by decide)) u14 14) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u32 Z1636 32),(zp false [3,29,33] [] 0 0 (by decide)),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 4 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1128,(zp false [3,54] [46] 0 1 (by decide)),Z1128,Z1128⟩,⟨Z1973,(zp false [9,24,29] [] 0 0 (by decide)),Z1973,Z1973⟩,(R u120 (zu 53 1 [55,61,37] (by decide)) 120)⟩,⟨⟨Z285,(R (R (zp true [13,35] [32] 0 1 (by decide)) u14 14) u78 78),Z285,Z285⟩,⟨Z1309,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),Z1309,Z1309⟩,⟨Z2178,(zp false [18,29,51] [] 0 0 (by decide)),Z2178,Z2178⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨(R (R Z403 u80 80) u88 88),(zp true [11,35,37] [] 0 0 (by decide)),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1489,(zp false [30,54] [46] 0 1 (by decide)),Z1489,Z1489⟩,⟨bk109.2.1.1.1.1,(zp false [24,53,57] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R Z773 u80 80),(R (R (R (R (zp true [13,28,47] [] 0 0 (by decide)) u14 14) u78 78) u93 93) u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1768,(R (zp false [5,18,63] [] 0 0 (by decide)) u64 64),Z1768,Z1768⟩,bk113.1.2.2.2.2.2,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 53 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1152,(zp false [5,39] [46] 0 1 (by decide)),Z1152,Z1152⟩,⟨Z1996,(zp false [9,39,57] [] 0 0 (by decide)),Z1996,Z1996⟩,(R (zl 54 0 [55,50,62,38,22] (by decide)) u56 56)⟩,⟨⟨Z329,(zp true [35,61] [32] 0 1 (by decide)),Z329,Z329⟩,⟨Z1325,(zp false [20,39] [46] 0 1 (by decide)),Z1325,Z1325⟩,⟨bk43.1.2.2.1.2.2,(zp false [20,29,51] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,(zl 57 1 [56,59,61,49,25] (by decide))⟩,⟨⟨Z500,(R (R (zp true [13,14,59] [] 0 0 (by decide)) u14 14) u78 78),Z500,Z500⟩,⟨(R u32 Z1576 32),(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [27,33,57] [] 0 0 (by decide)) u92 92),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zu 61 1 [57,53,29] (by decide))⟩,⟨⟨(R (R Z905 u20 20) u22 22),(R (R (zp true [13,37,62] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,bk113.2.1.1.1.2.1,(zb 23 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 31 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u84 Z972 84),(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1876,(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),Z1876,Z1876⟩,bk49.2.2.1.1.2.2⟩,⟨⟨Z185,(m.conC 7 (by decide)),Z185,Z185⟩,⟨Z1188,(zp false [9,20] [46] 0 1 (by decide)),Z1188,Z1188⟩,⟨Z2053,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z2053,Z2053⟩,(R u120 (zu 55 1 [53,51,63] (by decide)) 120)⟩,⟨⟨Z353,(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),Z353,Z353⟩,⟨Z1381,(zp false [24,33] [46] 0 1 (by decide)),Z1381,Z1381⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zl 58 1 [59,56,62,50,26] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R (R Z1619 u93 93) u96 96),(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),(R (R Z1619 u93 93) u96 96),(R (R Z1619 u93 93) u96 96)⟩,⟨bk113.1.1.1.2.1,(zp false [29,39,51] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zu 62 1 [58,54,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 38 4 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R Z1065 u22 22),(zp false [3,9] [46] 0 1 (by decide)),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨bk109.1.1.2.1.2,(zp false [9,17,30] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,(R (R (zl 53 0 [52,55,49,61,21] (by decide)) u22 22) u56 56)⟩,⟨⟨bk65.2.2.2.1.1,(zp true [11,26] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1278,(zp false [17,24] [46] 0 1 (by decide)),Z1278,Z1278⟩,⟨(R u120 Z2091 120),(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),(R u120 Z2091 120),(R u120 Z2091 120)⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨Z369,(R (R (zp true [11,13,38] [] 0 0 (by decide)) u14 14) u78 78),Z369,Z369⟩,⟨(R u32 Z1419 32),(zp false [29,33] [40] 1 0 (by decide)),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2294 u112 112),(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),(R Z2294 u112 112),(R Z2294 u112 112)⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [13,26,35] [] 0 0 (by decide)) u14 14) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R (R u32 Z1647 32) u64 64),(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),(R (R u32 Z1647 32) u64 64),(R (R u32 Z1647 32) u64 64)⟩,bk49.1.2.2.1.2.2,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 47 3 (by decide)),Z88,Z88⟩,⟨Z1138,(zp false [5,9] [46] 0 1 (by decide)),Z1138,Z1138⟩,⟨Z1982,(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),Z1982,Z1982⟩,(zu 53 1 [49,61,21] (by decide))⟩,⟨⟨(R Z294 u78 78),(R (R (zp true [13,38] [32] 0 1 (by decide)) u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1313,(zp false [18,33] [46] 0 1 (by decide)),Z1313,Z1313⟩,⟨Z2198,(R (zp false [18,39,63] [] 0 0 (by decide)) u64 64),Z2198,Z2198⟩,(zu 57 1 [56,41,25] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [11,41,59] [] 0 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u32 Z1523 32),(zp false [33,54] [46] 0 1 (by decide)),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨(R u32 (R u16 Z783 16) 32),(R (R (zp true [13,35,37] [] 0 0 (by decide)) u14 14) u78 78),(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨Z1772,(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),Z1772,Z1772⟩,bk49.2.1.2.1.2.1,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨(R Z164 u20 20),(zb 53 5 (by decide)),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1156,(zp false [5,57] [46] 0 1 (by decide)),Z1156,Z1156⟩,⟨Z2018,(R (zp false [9,57,63] [] 0 0 (by decide)) u64 64),Z2018,Z2018⟩,(R u120 (zu 54 1 [55,50,62] (by decide)) 120)⟩,⟨⟨Z333,(zp true [7,11,14] [] 0 0 (by decide)),Z333,Z333⟩,⟨Z1333,(zp false [20,57] [46] 0 1 (by decide)),Z1333,Z1333⟩,⟨(R u43 Z2225 43),(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zl 57 1 [59,61,49,41,25] (by decide))⟩,⟨⟨(R Z507 u78 78),(R (R (R (zp true [13,21,25] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u32 Z1580 32),(zp false [3,5,51] [] 0 0 (by decide)),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨bk109.2.1.2.1.2,(R (R (zp false [27,51,63] [] 0 0 (by decide)) u64 64) u92 92),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(zl 61 1 [60,63,57,45,29] (by decide))⟩,⟨⟨(R u84 Z921 84),(R (R (zp true [13,38,61] [] 0 0 (by decide)) u14 14) u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨bk107.1.2.1.1.1,(R (zp false [5,29,63] [] 0 0 (by decide)) u64 64),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,(R (R (zl 51 0 [50,49,55,35,19] (by decide)) u20 20) u56 56),(zb 24 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 33 2 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u84 Z1018 84),(R (zp true [22,26,28] [] 0 0 (by decide)) u93 93),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1882,(R (R (zp false [6,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z1882,Z1882⟩,bk113.2.2.1.1.2.2⟩,⟨⟨Z194,(m.conC 6 (by decide)),Z194,Z194⟩,⟨Z1192,(zp false [9,29] [40] 1 0 (by decide)),Z1192,Z1192⟩,⟨Z2060,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z2060,Z2060⟩,(R u120 (R (zl 55 1 [54,53,51,63,23] (by decide)) u88 88) 120)⟩,⟨⟨Z357,(zp true [7,22,38] [] 0 0 (by decide)),Z357,Z357⟩,⟨Z1397,(zp false [24,57] [46] 0 1 (by decide)),Z1397,Z1397⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [23,33,51] [] 0 0 (by decide)) u88 88),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(R (zl 59 0 [58,57,63,51,27] (by decide)) u64 64)⟩,⟨⟨Z579,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u14 14) u78 78),Z579,Z579⟩,⟨(R Z1623 u96 96),(zp false [3,24,29] [] 0 0 (by decide)),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [29,51,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 41 3 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1078,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),Z1078,Z1078⟩,⟨Z1943,(zp false [9,20,24] [] 0 0 (by decide)),Z1943,Z1943⟩,(R (R (zl 53 0 [55,49,61,37,21] (by decide)) u22 22) u56 56)⟩,⟨⟨(R (R Z268 u14 14) u22 22),(zp true [11,61] [32] 0 1 (by decide)),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1296,(zp false [17,29] [46] 0 1 (by decide)),Z1296,Z1296⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [18,20,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zu 57 0 [59,61,49] (by decide))⟩,⟨⟨(R u16 Z373 16),(R (R (zp true [11,13,61] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u32 Z1426 32),(zp false [29,51] [46] 0 1 (by decide)),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨bk45.1.2.1.2.2.2,(R (R (zp false [24,27,63] [] 0 0 (by decide)) u64 64) u92 92),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,bk45.2.2.2.2.1.1⟩,⟨⟨bk109.1.1.1.1.2,(R (R (R (zp true [13,26,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [5,6,39] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,bk113.1.2.2.1.1,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 48 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R Z1143 u88 88),(R (zp false [5,23] [40] 0 0 (by decide)) u88 88),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1987,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),Z1987,Z1987⟩,(zu 54 0 [52,62,38] (by decide))⟩,⟨⟨(R Z299 u78 78),(R (R (R (zp true [13,47] [32] 0 1 (by decide)) u14 14) u78 78) u112 112),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1317,(zp false [18,54] [46] 0 1 (by decide)),Z1317,Z1317⟩,⟨Z2203,(zp false [20,24,57] [] 0 0 (by decide)),Z2203,Z2203⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨Z455,(R (R (zp true [13,14,25] [] 0 0 (by decide)) u14 14) u78 78),Z455,Z455⟩,⟨Z1563,(zp false [39,54] [46] 0 1 (by decide)),Z1563,Z1563⟩,⟨bk109.1.2.1.1.2,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(R (zl 61 0 [63,57,53,45,29] (by decide)) u64 64)⟩,⟨⟨(R u32 (R u16 Z796 16) 32),(R (R (zp true [13,35,59] [] 0 0 (by decide)) u14 14) u78 78),(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨Z1778,(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),Z1778,Z1778⟩,bk113.2.1.2.1.2.2,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨Z172,(zb 54 5 (by decide)),Z172,Z172⟩,⟨Z1160,(zp false [6,18] [46] 0 1 (by decide)),Z1160,Z1160⟩,⟨Z2026,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),Z2026,Z2026⟩,(R u120 (zu 54 1 [55,62,22] (by decide)) 120)⟩,⟨⟨Z340,(R (R (zp true [7,13,22] [] 0 0 (by decide)) u14 14) u78 78),Z340,Z340⟩,⟨Z1342,(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),Z1342,Z1342⟩,⟨bk107.2.1.1.1.1,(R (R (zp false [23,27,30] [] 0 0 (by decide)) u88 88) u92 92),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,bk43.2.2.2.1.1⟩,⟨⟨(R Z511 u78 78),(R (R (R (zp true [13,21,37] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1584,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),Z1584,Z1584⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [27,54,57] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(m.sepC 62 (by decide))⟩,⟨⟨Z927,(R (R (zp true [13,41,61] [] 0 0 (by decide)) u14 14) u78 78),Z927,Z927⟩,⟨Z1850,(zp false [6,17,29] [] 0 0 (by decide)),Z1850,Z1850⟩,(zu 51 1 [50,59,35] (by decide)),(zb 26 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 35 3 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R (R (R u84 Z1036 84) u88 88) u92 92),(R (zp true [25,26,28] [] 0 0 (by decide)) u93 93),(R (R (R u84 Z1036 84) u88 88) u92 92),(R (R (R u84 Z1036 84) u88 88) u92 92)⟩,⟨Z1887,(zp false [6,29,51] [] 0 0 (by decide)),Z1887,Z1887⟩,bk113.2.2.1.2.2.2⟩,⟨⟨bk1.2.1.2.2.2.2,(zb 62 4 (by decide)),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨(R Z1197 u88 88),(zp false [9,53] [40] 1 0 (by decide)),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2076,(zp false [17,29,54] [] 0 0 (by decide)),Z2076,Z2076⟩,(R u120 (R (zl 55 1 [53,51,63,39,23] (by decide)) u88 88) 120)⟩,⟨⟨(R u16 Z361 16),(R (R (zp true [11,13,14] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R Z1407 u92 92),(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [23,39,54] [] 0 0 (by decide)) u88 88),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(R (zl 59 0 [57,63,51,43,27] (by decide)) u64 64)⟩,⟨⟨Z606,(R (R (zp true [13,25,37] [] 0 0 (by decide)) u14 14) u78 78),Z606,Z606⟩,⟨(R u32 (R u16 Z1628 16) 32),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨bk113.1.1.2.2.2.2,(zp false [30,39,57] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(R u120 (zu 63 1 [62,59,55] (by decide)) 120)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 42 4 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R (R Z1093 u81 81) u93 93),(zp false [3,30] [46] 0 1 (by decide)),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨Z1964,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),Z1964,Z1964⟩,(zu 53 1 [52,61,21] (by decide))⟩,⟨⟨(R (R Z273 u14 14) u22 22),(R (R (zp true [13,22] [32] 0 1 (by decide)) u14 14) u78 78),(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨(R (R Z1305 u81 81) u93 93),(zp false [17,57] [46] 0 1 (by decide)),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2155,(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),Z2155,Z2155⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨Z392,(zp true [11,25,59] [] 0 0 (by decide)),Z392,Z392⟩,⟨Z1471,(zp false [30,33] [46] 0 1 (by decide)),Z1471,Z1471⟩,⟨(R u45 Z2312 45),(R (zp false [24,29,63] [] 0 0 (by decide)) u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,bk45.2.2.2.2.1.2⟩,⟨⟨Z750,(R (R (R (zp true [13,28,35] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z750,Z750⟩,⟨Z1745,(zp false [5,17,24] [] 0 0 (by decide)),Z1745,Z1745⟩,bk113.1.2.2.2.2.1,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 51 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1148,(zp false [5,29] [46] 0 1 (by decide)),Z1148,Z1148⟩,⟨Z1992,(zp false [9,29,30] [] 0 0 (by decide)),Z1992,Z1992⟩,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨Z310,(zp true [26,61] [32] 0 1 (by decide)),Z310,Z310⟩,⟨Z1321,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),Z1321,Z1321⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zu 57 1 [61,49,25] (by decide))⟩,⟨⟨Z488,(R (R (zp true [13,14,37] [] 0 0 (by decide)) u14 14) u78 78),Z488,Z488⟩,⟨Z1572,(zp false [53,54] [46] 0 1 (by decide)),Z1572,Z1572⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zu 61 1 [63,57,53] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [13,37,41] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1782,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),Z1782,Z1782⟩,bk113.2.1.1.2.2.1,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨Z176,(zb 59 1 (by decide)),Z176,Z176⟩,⟨Z1164,(zp false [6,29] [46] 0 1 (by decide)),Z1164,Z1164⟩,⟨Z2043,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),Z2043,Z2043⟩,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨Z345,(R (R (zp true [7,13,35] [] 0 0 (by decide)) u14 14) u78 78),Z345,Z345⟩,⟨(R Z1354 u92 92),(R (zp false [23,39] [40] 0 0 (by decide)) u88 88),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk107.1.2.2.1.1,(R (R (zp false [23,27,53] [] 0 0 (by decide)) u88 88) u92 92),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,bk107.2.2.2.2.1.2⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (R (zp true [13,21,59] [] 0 0 (by decide)) u14 14) u22 22) u78 78),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1588,(R (zp false [3,6,63] [] 0 0 (by decide)) u64 64),Z1588,Z1588⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [29,30,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64)⟩,⟨⟨(R Z958 u20 20),(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1859,(R (R (zp false [6,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z1859,Z1859⟩,(R u120 (R u84 (zu 51 1 [49,55,19] (by decide)) 84) 120),(zb 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 29 5 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R u84 Z969 84),(R (zp true [14,22,28] [] 0 0 (by decide)) u93 93),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1870,(R (R (zp false [6,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z1870,Z1870⟩,(R u120 (R u84 (zu 51 1 [55,35,19] (by decide)) 84) 120)⟩,⟨⟨(R u84 Z181 84),(m.conC 1 (by decide)),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1185,(zp false [6,53] [46] 0 1 (by decide)),Z1185,Z1185⟩,⟨Z2049,(zp false [17,24,30] [] 0 0 (by decide)),Z2049,Z2049⟩,(R u120 (zu 55 1 [54,51,63] (by decide)) 120)⟩,⟨⟨Z350,(R (R (zp true [7,13,59] [] 0 0 (by decide)) u14 14) u78 78),Z350,Z350⟩,⟨(R Z1359 u92 92),(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,bk107.2.2.2.2.2.2⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (R (zp true [13,22,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1616,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),Z1616,Z1616⟩,⟨bk49.1.1.1.2.2.1,(zp false [29,33,51] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zu 62 1 [63,54,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 38 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1042,(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),Z1042,Z1042⟩,⟨bk45.1.1.2.2.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,(m.sepC 53 (by decide))⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (zp true [7,13] [32] 0 1 (by decide)) u14 14) u78 78),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1254,(zp false [17,20] [46] 0 1 (by decide)),Z1254,Z1254⟩,⟨(R u120 Z2085 120),(R (zp false [17,33,63] [] 0 0 (by decide)) u64 64),(R u120 Z2085 120),(R u120 Z2085 120)⟩,bk113.2.2.2.2.2.1⟩,⟨⟨Z366,(R (R (R (zp true [11,13,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z366,Z366⟩,⟨(R u32 Z1414 32),(R (R (zp false [27,63] [40] 1 0 (by decide)) u64 64) u92 92),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨bk107.2.1.1.2.2.2,(R (R (zp false [23,57,63] [] 0 0 (by decide)) u64 64) u88 88),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zl 59 1 [58,57,63,51,43] (by decide))⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R (zp true [13,25,61] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u32 (R u16 Z1637 16) 32),(zp false [3,29,39] [] 0 0 (by decide)),(R u32 (R u16 Z1637 16) 32),(R u32 (R u16 Z1637 16) 32)⟩,bk49.1.2.1.2.2.1,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 47 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1129,(zp false [3,57] [46] 0 1 (by decide)),Z1129,Z1129⟩,⟨Z1975,(zp false [9,24,30] [] 0 0 (by decide)),Z1975,Z1975⟩,(R u120 (zu 53 1 [55,61,21] (by decide)) 120)⟩,⟨⟨Z286,(R (R (zp true [13,37] [32] 0 1 (by decide)) u14 14) u78 78),Z286,Z286⟩,⟨Z1310,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),Z1310,Z1310⟩,⟨Z2195,(zp false [18,29,54] [] 0 0 (by decide)),Z2195,Z2195⟩,(zu 57 1 [56,59,25] (by decide))⟩,⟨⟨(R (R Z404 u80 80) u88 88),(zp true [11,35,38] [] 0 0 (by decide)),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1490,(zp false [33,39] [46] 0 1 (by decide)),Z1490,Z1490⟩,⟨bk109.1.2.2.1.2,(R (zp false [24,57,63] [] 0 0 (by decide)) u64 64),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R Z774 u80 80),(R (R (R (zp true [13,28,59] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1769,(R (zp false [5,20,63] [] 0 0 (by decide)) u64 64),Z1769,Z1769⟩,bk113.1.2.1.2.1,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 53 1 (by decide)),Z139,Z139⟩,⟨Z1153,(zp false [5,51] [46] 0 1 (by decide)),Z1153,Z1153⟩,⟨Z2006,(R (zp false [9,39,63] [] 0 0 (by decide)) u64 64),Z2006,Z2006⟩,(R u120 (zu 54 1 [55,52,62] (by decide)) 120)⟩,⟨⟨Z330,(zp true [37,38] [32] 0 1 (by decide)),Z330,Z330⟩,⟨Z1326,(zp false [20,51] [46] 0 1 (by decide)),Z1326,Z1326⟩,⟨bk43.1.2.1.2.2.2,(zp false [20,29,54] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(zl 57 1 [56,59,61,41,25] (by decide))⟩,⟨⟨Z501,(R (R (zp true [13,14,61] [] 0 0 (by decide)) u14 14) u78 78),Z501,Z501⟩,⟨(R u32 Z1577 32),(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨bk45.2.1.2.1.2.1,(R (R (zp false [27,33,63] [] 0 0 (by decide)) u64 64) u92 92),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zu 61 1 [57,45,29] (by decide))⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R (R (zp true [13,38,41] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u64 64) u92 92),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,(zl 50 1 [51,54,58,34,18] (by decide)),(zb 23 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 31 4 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z979,(zp true [14,26,62] [] 0 0 (by decide)),Z979,Z979⟩,⟨Z1877,(R (zp false [6,27,39] [] 0 0 (by decide)) u92 92),Z1877,Z1877⟩,bk49.2.1.2.2.2.2⟩,⟨⟨(R u84 Z186 84),(zb 61 2 (by decide)),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1189,(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),Z1189,Z1189⟩,⟨Z2054,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),Z2054,Z2054⟩,(R u120 (zu 55 1 [53,51,39] (by decide)) 120)⟩,⟨⟨Z354,(zp true [7,14,59] [] 0 0 (by decide)),Z354,Z354⟩,⟨Z1382,(zp false [24,53] [40] 1 0 (by decide)),Z1382,Z1382⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u88 88),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(m.sepC 59 (by decide))⟩,⟨⟨Z565,(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z565,Z565⟩,⟨(R (R Z1620 u93 93) u96 96),(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),(R (R Z1620 u93 93) u96 96),(R (R Z1620 u93 93) u96 96)⟩,⟨bk113.1.1.1.2.2.1,(zp false [29,39,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 38 5 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R Z1067 u22 22),(zp false [3,17] [46] 0 1 (by decide)),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨bk109.1.1.2.2.2.2,(zp false [9,17,39] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,(R (R (zl 53 0 [52,55,49,37,21] (by decide)) u22 22) u56 56)⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [11,35] [32] 0 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1279,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z1279,Z1279⟩,⟨(R u120 Z2094 120),(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),(R u120 Z2094 120),(R u120 Z2094 120)⟩,(m.sepC 57 (by decide))⟩,⟨⟨(R u16 Z370 16),(R (R (zp true [11,13,41] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u32 Z1420 32),(zp false [29,33] [46] 0 1 (by decide)),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨bk45.1.2.2.2.1,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92)⟩,⟨⟨bk45.1.1.2.1.2.2,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u14 14) u78 78),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1678,(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),Z1678,Z1678⟩,bk49.1.2.2.1.2.1,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 47 4 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1140,(zp false [5,17] [46] 0 1 (by decide)),Z1140,Z1140⟩,⟨Z1984,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),Z1984,Z1984⟩,(zu 53 1 [49,37,21] (by decide))⟩,⟨⟨(R Z295 u78 78),(R (R (zp true [13,41] [32] 0 1 (by decide)) u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1314,(zp false [18,39] [46] 0 1 (by decide)),Z1314,Z1314⟩,⟨Z2199,(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),Z2199,Z2199⟩,(zu 57 1 [59,61,49] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1526,(zp false [33,57] [40] 1 0 (by decide)),Z1526,Z1526⟩,⟨bk109.1.2.2.1.1,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(R (zl 61 0 [60,63,57,45,29] (by decide)) u64 64)⟩,⟨⟨(R u32 (R u16 Z785 16) 32),(R (R (zp true [13,35,38] [] 0 0 (by decide)) u14 14) u78 78),(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨Z1774,(R (zp false [5,23,39] [] 0 0 (by decide)) u88 88),Z1774,Z1774⟩,bk49.2.1.1.2.2.2,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨(R Z165 u20 20),(zb 54 0 (by decide)),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1157,(R (zp false [5,63] [40] 0 0 (by decide)) u64 64),Z1157,Z1157⟩,⟨Z2020,(zp false [17,20,24] [] 0 0 (by decide)),Z2020,Z2020⟩,(R u120 (zu 54 1 [55,50,38] (by decide)) 120)⟩,⟨⟨Z334,(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),Z334,Z334⟩,⟨Z1339,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),Z1339,Z1339⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(m.sepC 58 (by decide))⟩,⟨⟨(R Z508 u78 78),(R (R (R (zp true [13,21,26] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u32 Z1581 32),(zp false [3,5,57] [] 0 0 (by decide)),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R (R Z2381 u78 78) u112 112),(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(zl 61 1 [60,63,53,45,29] (by decide))⟩,⟨⟨(R u84 Z922 84),(R (R (zp true [13,38,62] [] 0 0 (by decide)) u14 14) u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1833,(R (zp false [5,51,63] [] 0 0 (by decide)) u64 64),Z1833,Z1833⟩,(R u120 (zu 51 1 [50,55,59] (by decide)) 120),(zb 24 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 33 4 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u84 Z1019 84),(R (zp true [22,28,62] [] 0 0 (by decide)) u93 93),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1884,(zp false [6,29,30] [] 0 0 (by decide)),Z1884,Z1884⟩,bk113.2.2.1.1.2.1⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 62 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1193,(zp false [9,33] [40] 1 0 (by decide)),Z1193,Z1193⟩,⟨Z2062,(R (R (zp false [17,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z2062,Z2062⟩,(R u120 (R (zl 55 1 [54,53,51,39,23] (by decide)) u88 88) 120)⟩,⟨⟨(R u16 Z358 16),(zp true [7,22,59] [] 0 0 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1398,(R (zp false [24,63] [46] 0 1 (by decide)) u64 64),Z1398,Z1398⟩,⟨bk43.2.1.2.2.2.2,(R (R (zp false [23,33,63] [] 0 0 (by decide)) u64 64) u88 88),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(R (zl 59 0 [58,57,63,43,27] (by decide)) u64 64)⟩,⟨⟨(R u16 Z582 16),(R (R (zp true [13,25,26] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1624 u93 93),(zp false [3,24,57] [] 0 0 (by decide)),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨bk113.1.1.2.2.1,(R (zp false [29,54,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 41 4 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R (R Z1089 u81 81) u93 93),(zp false [3,29] [40] 0 0 (by decide)),(R (R Z1089 u81 81) u93 93),(R (R Z1089 u81 81) u93 93)⟩,⟨Z1955,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z1955,Z1955⟩,(R u120 (zu 53 1 [52,55,61] (by decide)) 120)⟩,⟨⟨(R Z269 u14 14),(zp true [11,62] [32] 0 1 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1301 u81 81) u93 93),(zp false [17,30] [46] 0 1 (by decide)),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨Z380,(R (R (zp true [11,13,62] [] 0 0 (by decide)) u14 14) u78 78),Z380,Z380⟩,⟨Z1429,(zp false [29,53] [46] 0 1 (by decide)),Z1429,Z1429⟩,⟨bk45.1.2.1.2.2.1,(zp false [24,29,30] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,bk45.2.2.2.1.1⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (zp true [13,26,59] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [5,9,24] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,bk113.1.2.2.1.2.1,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 48 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R Z1144 u88 88),(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1988,(R (zp false [9,27,54] [] 0 0 (by decide)) u92 92),Z1988,Z1988⟩,(zu 54 0 [52,62,22] (by decide))⟩,⟨⟨Z300,(R (R (zp true [13,59] [32] 0 1 (by decide)) u14 14) u78 78),Z300,Z300⟩,⟨Z1318,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),Z1318,Z1318⟩,⟨Z2204,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),Z2204,Z2204⟩,(zu 57 1 [59,49,25] (by decide))⟩,⟨⟨Z459,(R (R (zp true [13,14,26] [] 0 0 (by decide)) u14 14) u78 78),Z459,Z459⟩,⟨(R (R (R Z1566 u78 78) u93 93) u96 96),(zp false [51,53] [46] 0 1 (by decide)),(R (R (R Z1566 u78 78) u93 93) u96 96),(R (R (R Z1566 u78 78) u93 93) u96 96)⟩,⟨bk109.2.1.2.1.1,(R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u92 92),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zu 61 1 [60,63,57] (by decide))⟩,⟨⟨(R u32 (R u16 Z797 16) 32),(R (R (zp true [13,35,61] [] 0 0 (by decide)) u14 14) u78 78),(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨Z1779,(R (R (zp false [5,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z1779,Z1779⟩,bk113.2.1.2.2.1,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨(R u84 Z173 84),(m.conC 9 (by decide)),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1161,(zp false [6,20] [46] 0 1 (by decide)),Z1161,Z1161⟩,⟨Z2032,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),Z2032,Z2032⟩,(R u120 (zu 54 1 [55,38,22] (by decide)) 120)⟩,⟨⟨Z341,(R (R (zp true [7,13,25] [] 0 0 (by decide)) u14 14) u78 78),Z341,Z341⟩,⟨Z1343,(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),Z1343,Z1343⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp false [23,27,33] [] 0 0 (by decide)) u88 88) u92 92),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,bk43.2.2.2.2.2.2⟩,⟨⟨Z512,(R (R (R (zp true [13,21,38] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z512,Z512⟩,⟨Z1585,(zp false [3,6,29] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (R (zp false [27,54,63] [] 0 0 (by decide)) u64 64) u92 92),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64)⟩,⟨⟨(R Z934 u81 81),(R (R (zp true [13,41,62] [] 0 0 (by decide)) u14 14) u78 78),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1853,(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),Z1853,Z1853⟩,(R u84 (zu 51 1 [50,59,19] (by decide)) 84),(zb 26 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 37 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R (R (R u84 Z1037 84) u88 88) u92 92),(zp true [25,26,59] [] 0 0 (by decide)),(R (R (R u84 Z1037 84) u88 88) u92 92),(R (R (R u84 Z1037 84) u88 88) u92 92)⟩,⟨Z1888,(zp false [6,29,53] [] 0 0 (by decide)),Z1888,Z1888⟩,bk113.2.2.1.2.2.1⟩,⟨⟨bk1.2.2.1.1.1,(zb 62 5 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨(R Z1198 u88 88),(zp false [9,53] [46] 0 1 (by decide)),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u120 Z2078 120),(zp false [17,29,57] [] 0 0 (by decide)),(R u120 Z2078 120),(R u120 Z2078 120)⟩,bk49.2.2.2.1.1⟩,⟨⟨(R u16 Z362 16),(R (R (R (zp true [11,13,21] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R Z1408 u92 92),(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk43.2.2.1.1.1,(R (R (zp false [23,39,63] [] 0 0 (by decide)) u64 64) u88 88),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zu 59 1 [58,57,63] (by decide))⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R (zp true [13,25,38] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u32 Z1630 32),(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(R u120 (zu 63 1 [61,59,55] (by decide)) 120)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 44 0 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R (R Z1094 u81 81) u93 93),(zp false [3,39] [46] 0 1 (by decide)),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨Z1965,(R (R (zp false [9,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z1965,Z1965⟩,(zu 53 1 [52,37,21] (by decide))⟩,⟨⟨Z276,(R (R (zp true [13,25] [32] 0 1 (by decide)) u14 14) u78 78),Z276,Z276⟩,⟨(R (R Z1306 u81 81) u93 93),(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2175,(R (R (zp false [18,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z2175,Z2175⟩,(zu 57 0 [61,49,25] (by decide))⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (zp true [11,26,28] [] 0 0 (by decide)) u93 93),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1477,(zp false [30,39] [46] 0 1 (by decide)),Z1477,Z1477⟩,⟨bk109.1.2.2.2.2.2,(zp false [24,30,39] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,bk109.2.2.2.1.2.2⟩,⟨⟨Z764,(R (R (R (zp true [13,28,37] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z764,Z764⟩,⟨Z1754,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),Z1754,Z1754⟩,bk113.1.2.2.2.1,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 51 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1149,(zp false [5,30] [40] 1 0 (by decide)),Z1149,Z1149⟩,⟨Z1993,(zp false [9,29,57] [] 0 0 (by decide)),Z1993,Z1993⟩,(R (zl 54 0 [55,52,50,62,22] (by decide)) u56 56)⟩,⟨⟨Z320,(zp true [26,62] [32] 0 1 (by decide)),Z320,Z320⟩,⟨Z1322,(zp false [20,29] [46] 0 1 (by decide)),Z1322,Z1322⟩,⟨bk43.2.1.1.1.1,(R (R (zp false [20,27,63] [] 0 0 (by decide)) u64 64) u92 92),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨Z489,(R (R (zp true [13,14,38] [] 0 0 (by decide)) u14 14) u78 78),Z489,Z489⟩,⟨(R u32 Z1573 32),(zp false [53,57] [40] 1 0 (by decide)),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨bk45.2.2.1.1.1,(R (R (zp false [27,30,63] [] 0 0 (by decide)) u64 64) u92 92),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zu 61 1 [63,57,29] (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (R (zp true [13,37,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1784,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),Z1784,Z1784⟩,bk113.2.1.1.2.1,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨(R u84 Z177 84),(zb 59 2 (by decide)),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1165,(zp false [6,30] [46] 0 1 (by decide)),Z1165,Z1165⟩,⟨Z2044,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),Z2044,Z2044⟩,(zl 54 1 [52,50,62,38,22] (by decide))⟩,⟨⟨Z346,(R (R (zp true [7,13,37] [] 0 0 (by decide)) u14 14) u78 78),Z346,Z346⟩,⟨(R Z1355 u92 92),(R (zp false [23,39] [46] 0 1 (by decide)) u88 88),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk107.2.1.1.1.2.2,(R (R (zp false [23,27,57] [] 0 0 (by decide)) u88 88) u92 92),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,bk107.2.2.2.1.2.2⟩,⟨⟨bk107.1.1.1.1.1,(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u14 14) u22 22) u78 78),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1589,(zp false [3,9,29] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [29,30,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨(R Z959 u20 20),(R (R (zp true [13,59,61] [] 0 0 (by decide)) u14 14) u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1862,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),Z1862,Z1862⟩,(R u84 (zu 51 1 [49,59,19] (by decide)) 84),(zb 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(m.conC 5 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u84 Z970 84),(zp true [14,22,59] [] 0 0 (by decide)),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1874,(R (zp false [6,24,27] [] 0 0 (by decide)) u92 92),Z1874,Z1874⟩,(R u84 (zu 51 1 [59,35,19] (by decide)) 84)⟩,⟨⟨Z182,(zb 61 0 (by decide)),Z182,Z182⟩,⟨Z1186,(zp false [6,54] [46] 0 1 (by decide)),Z1186,Z1186⟩,⟨Z2050,(zp false [17,24,57] [] 0 0 (by decide)),Z2050,Z2050⟩,(R u120 (zu 55 1 [54,51,39] (by decide)) 120)⟩,⟨⟨Z351,(R (R (zp true [7,13,61] [] 0 0 (by decide)) u14 14) u78 78),Z351,Z351⟩,⟨Z1360,(zp false [24,29] [40] 1 0 (by decide)),Z1360,Z1360⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,bk107.2.2.2.2.2.1⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1617,(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),Z1617,Z1617⟩,⟨bk49.1.1.2.1.2.1,(zp false [29,33,54] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zu 62 1 [60,58,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 38 2 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R Z1063 u22 22),(zp false [3,5] [46] 0 1 (by decide)),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨bk109.1.1.2.1.1,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(zu 53 0 [52,61,37] (by decide))⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (zp true [11,13] [32] 0 1 (by decide)) u14 14) u78 78),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1255,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),Z1255,Z1255⟩,⟨(R u120 Z2087 120),(zp false [17,39,57] [] 0 0 (by decide)),(R u120 Z2087 120),(R u120 Z2087 120)⟩,bk113.2.2.2.2.1.2⟩,⟨⟨(R u16 Z367 16),(R (R (zp true [11,13,35] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1416,(R (R (zp false [27,63] [46] 0 1 (by decide)) u64 64) u92 92),Z1416,Z1416⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92)⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R (zp true [13,25,62] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u32 (R u16 Z1639 16) 32),(zp false [3,29,51] [] 0 0 (by decide)),(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,bk49.1.2.1.2.1,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 47 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1130,(zp false [5,6] [46] 0 1 (by decide)),Z1130,Z1130⟩,⟨Z1976,(zp false [9,24,53] [] 0 0 (by decide)),Z1976,Z1976⟩,(R u120 (zu 53 1 [55,37,21] (by decide)) 120)⟩,⟨⟨Z289,(R (R (zp true [13,38] [16] 0 0 (by decide)) u14 14) u78 78),Z289,Z289⟩,⟨Z1311,(zp false [18,29] [46] 0 1 (by decide)),Z1311,Z1311⟩,⟨Z2196,(R (zp false [18,29,63] [] 0 0 (by decide)) u64 64),Z2196,Z2196⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨(R (R Z405 u80 80) u88 88),(zp true [11,37,38] [] 0 0 (by decide)),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1519,(zp false [33,51] [46] 0 1 (by decide)),Z1519,Z1519⟩,⟨bk109.2.1.1.2.1,(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u93 93)⟩,⟨⟨(R Z775 u80 80),(R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1770,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z1770,Z1770⟩,(zl 49 1 [51,53,57,33,17] (by decide)),(zb 17 2 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 53 2 (by decide)),Z141,Z141⟩,⟨Z1154,(zp false [5,54] [46] 0 1 (by decide)),Z1154,Z1154⟩,⟨Z2009,(zp false [9,53,57] [] 0 0 (by decide)),Z2009,Z2009⟩,(R u120 (zu 54 1 [55,52,38] (by decide)) 120)⟩,⟨⟨Z331,(zp true [61,62] [32] 0 1 (by decide)),Z331,Z331⟩,⟨Z1327,(zp false [20,53] [46] 0 1 (by decide)),Z1327,Z1327⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [20,29,63] [] 0 0 (by decide)) u64 64),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zl 57 1 [56,59,49,41,25] (by decide))⟩,⟨⟨Z505,(R (R (zp true [13,14,62] [] 0 0 (by decide)) u14 14) u78 78),Z505,Z505⟩,⟨(R u32 Z1578 32),(zp false [3,5,29] [] 0 0 (by decide)),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨bk109.2.1.2.2.1,(R (zp false [27,39,57] [] 0 0 (by decide)) u92 92),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩,⟨⟨(R Z907 u20 20),(R (R (R (zp true [13,38,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨bk107.1.1.2.2.2.2,(zp false [5,29,30] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,(m.sepC 51 (by decide)),(zb 23 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 31 5 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z980,(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),Z980,Z980⟩,⟨Z1878,(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),Z1878,Z1878⟩,bk49.2.2.1.2.1⟩,⟨⟨(R u84 Z187 84),(zb 61 4 (by decide)),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1190,(zp false [9,24] [40] 1 0 (by decide)),Z1190,Z1190⟩,⟨Z2056,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),Z2056,Z2056⟩,(R u120 (zu 55 1 [53,63,39] (by decide)) 120)⟩,⟨⟨(R u16 Z355 16),(zp true [7,22,26] [] 0 0 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1383,(zp false [24,54] [46] 0 1 (by decide)),Z1383,Z1383⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [23,30,53] [] 0 0 (by decide)) u88 88),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [13,22,59] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R (R Z1621 u93 93) u96 96),(R (zp false [3,23,57] [] 0 0 (by decide)) u88 88),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [29,39,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 41 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1071,(zp false [3,18] [46] 0 1 (by decide)),Z1071,Z1071⟩,⟨bk109.1.1.2.2.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(R (R (zl 53 0 [52,55,61,37,21] (by decide)) u22 22) u56 56)⟩,⟨⟨bk65.2.2.1.1.1,(zp true [11,37] [32] 0 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1283,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z1283,Z1283⟩,⟨(R Z2097 u112 112),(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),(R Z2097 u112 112),(R Z2097 u112 112)⟩,(zu 57 0 [56,59,61] (by decide))⟩,⟨⟨(R u16 Z371 16),(R (R (R (zp true [11,13,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1423,(zp false [29,39] [40] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk45.2.1.1.1.1,(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92)⟩,⟨⟨bk45.1.1.2.1.2.1,(R (R (zp true [13,26,38] [] 0 0 (by decide)) u14 14) u78 78),bk45.1.1.2.1.2.1,bk45.1.1.2.1.2.1⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [5,6,29] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,bk49.1.2.2.2.2.1,(zb 5 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 10 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1141,(zp false [5,18] [46] 0 1 (by decide)),Z1141,Z1141⟩,⟨Z1985,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),Z1985,Z1985⟩,(zu 53 1 [61,37,21] (by decide))⟩,⟨⟨(R Z297 u78 78),(R (R (R (zp true [13,47] [16] 0 0 (by decide)) u14 14) u78 78) u112 112),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1315,(zp false [18,51] [46] 0 1 (by decide)),Z1315,Z1315⟩,⟨Z2201,(R (R (zp false [20,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z2201,Z2201⟩,(zu 57 1 [59,61,41] (by decide))⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (R (zp true [13,14,21] [] 0 0 (by decide)) u14 14) u22 22) u78 78),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u32 Z1532 32),(zp false [33,57] [46] 0 1 (by decide)),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(R (zl 61 0 [60,63,53,45,29] (by decide)) u64 64)⟩,⟨⟨(R u32 (R u16 Z787 16) 32),(R (R (zp true [13,35,41] [] 0 0 (by decide)) u14 14) u78 78),(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨Z1775,(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),Z1775,Z1775⟩,bk49.2.1.1.1.2.2,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨(R Z166 u20 20),(zb 54 2 (by decide)),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1158,(R (zp false [5,63] [46] 0 0 (by decide)) u64 64),Z1158,Z1158⟩,⟨Z2021,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z2021,Z2021⟩,(R u120 (zu 54 1 [55,50,22] (by decide)) 120)⟩,⟨⟨Z335,(R (R (zp true [7,13,14] [] 0 0 (by decide)) u14 14) u78 78),Z335,Z335⟩,⟨Z1340,(R (R (zp false [23,27] [46] 0 1 (by decide)) u88 88) u92 92),Z1340,Z1340⟩,⟨bk107.1.2.2.2.2.2,(R (R (zp false [23,24,63] [] 0 0 (by decide)) u64 64) u88 88),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,bk43.2.2.2.2.1.2⟩,⟨⟨Z509,(R (R (R (R (zp true [13,21,28] [] 0 0 (by decide)) u14 14) u22 22) u78 78) u93 93),Z509,Z509⟩,⟨(R u32 Z1582 32),(R (zp false [3,5,63] [] 0 0 (by decide)) u64 64),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2382,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z2382,Z2382⟩,(zl 61 1 [60,57,53,45,29] (by decide))⟩,⟨⟨(R u84 Z923 84),(R (R (R (zp true [13,41,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1837,(R (zp false [5,53,63] [] 0 0 (by decide)) u64 64),Z1837,Z1837⟩,(R u120 (zu 51 1 [50,55,35] (by decide)) 120),(zb 25 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 33 5 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u84 Z1025 84),(R (zp true [22,38,47] [] 0 0 (by decide)) u112 112),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1885,(zp false [6,29,33] [] 0 0 (by decide)),Z1885,Z1885⟩,bk113.2.2.1.1.1⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 62 2 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1194,(zp false [9,33] [46] 0 1 (by decide)),Z1194,Z1194⟩,⟨Z2064,(zp false [17,29,30] [] 0 0 (by decide)),Z2064,Z2064⟩,(R u120 (R (zl 55 1 [54,53,63,39,23] (by decide)) u88 88) 120)⟩,⟨⟨Z359,(zp true [7,26,59] [] 0 0 (by decide)),Z359,Z359⟩,⟨Z1399,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),Z1399,Z1399⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zl 59 0 [58,57,51,43,27] (by decide))⟩,⟨⟨Z589,(R (R (R (zp true [13,25,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z589,Z589⟩,⟨(R u32 Z1626 32),(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),(R u32 Z1626 32),(R u32 Z1626 32)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [29,57,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zu 63 1 [62,61,59] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 42 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R (R Z1090 u81 81) u93 93),(zp false [3,29] [40] 1 0 (by decide)),(R (R Z1090 u81 81) u93 93),(R (R Z1090 u81 81) u93 93)⟩,⟨Z1959,(zp false [9,20,57] [] 0 0 (by decide)),Z1959,Z1959⟩,(R u120 (zu 53 1 [52,55,21] (by decide)) 120)⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R (R (zp true [13,14] [32] 0 1 (by decide)) u14 14) u78 78),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R (R Z1302 u81 81) u93 93),(zp false [17,54] [46] 0 1 (by decide)),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp false [18,23,63] [] 0 0 (by decide)) u64 64) u88 88),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zu 57 0 [59,61,25] (by decide))⟩,⟨⟨Z383,(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),Z383,Z383⟩,⟨(R u32 Z1432 32),(zp false [29,54] [46] 0 1 (by decide)),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨bk45.1.2.1.2.1,(zp false [24,29,33] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,bk45.2.2.2.2.2.2⟩,⟨⟨Z724,(R (R (zp true [13,26,61] [] 0 0 (by decide)) u14 14) u78 78),Z724,Z724⟩,⟨Z1731,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),Z1731,Z1731⟩,bk113.1.2.1.2.2.2,(zb 5 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 48 5 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R Z1145 u88 88),(zp false [5,24] [40] 1 0 (by decide)),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1990,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z1990,Z1990⟩,(zu 54 0 [50,62,38] (by decide))⟩,⟨⟨Z308,(R (R (zp true [13,61] [32] 0 1 (by decide)) u14 14) u78 78),Z308,Z308⟩,⟨Z1319,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),Z1319,Z1319⟩,⟨Z2205,(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),Z2205,Z2205⟩,(zu 57 1 [59,41,25] (by decide))⟩,⟨⟨Z475,(R (R (R (zp true [13,14,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z475,Z475⟩,⟨(R (R (R Z1568 u78 78) u93 93) u96 96),(zp false [51,54] [46] 0 1 (by decide)),(R (R (R Z1568 u78 78) u93 93) u96 96),(R (R (R Z1568 u78 78) u93 93) u96 96)⟩,⟨(R u109 Z2328 109),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zu 61 1 [60,63,29] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [13,35,62] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1780,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),Z1780,Z1780⟩,bk113.2.1.2.1.2.1,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨Z174,(m.conC 2 (by decide)),Z174,Z174⟩,⟨Z1162,(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),Z1162,Z1162⟩,⟨Z2038,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2038,Z2038⟩,(zu 54 1 [52,62,22] (by decide))⟩,⟨⟨Z343,(R (R (zp true [7,13,26] [] 0 0 (by decide)) u14 14) u78 78),Z343,Z343⟩,⟨Z1350,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),Z1350,Z1350⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp false [23,27,39] [] 0 0 (by decide)) u88 88) u92 92),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,bk43.2.2.2.2.2.1⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (R (zp true [13,21,41] [] 0 0 (by decide)) u14 14) u22 22) u78 78),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1586,(zp false [3,6,30] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (R (zp false [27,57,63] [] 0 0 (by decide)) u64 64) u92 92),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64)⟩,⟨⟨Z936,(R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z936,Z936⟩,⟨Z1856,(zp false [6,18,29] [] 0 0 (by decide)),Z1856,Z1856⟩,(R u84 (zu 51 1 [50,35,19] (by decide)) 84),(zb 26 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(zb 37 1 (by decide)),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1889,(zp false [6,29,54] [] 0 0 (by decide)),Z1889,Z1889⟩,bk113.2.1.2.2.2.2⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [11] [16,32] 0 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R Z1199 u88 88),(zp false [9,57] [40] 1 0 (by decide)),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2079,(R (zp false [17,29,63] [] 0 0 (by decide)) u64 64),Z2079,Z2079⟩,bk113.2.2.2.1.2.2⟩,⟨⟨Z363,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u14 14) u78 78),Z363,Z363⟩,⟨(R Z1409 u92 92),(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [23,51,63] [] 0 0 (by decide)) u64 64) u88 88),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zu 59 1 [58,57,51] (by decide))⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [13,25,41] [] 0 0 (by decide)) u14 14) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u32 (R u16 Z1631 16) 32),(R (R (zp false [3,27,63] [] 0 0 (by decide)) u64 64) u92 92),(R u32 (R u16 Z1631 16) 32),(R u32 (R u16 Z1631 16) 32)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,(R (R (zl 63 1 [62,61,59,47,31] (by decide)) u96 96) u112 112)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 44 1 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1126,(zp false [3,51] [46] 0 1 (by decide)),Z1126,Z1126⟩,⟨Z1967,(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),Z1967,Z1967⟩,(R u120 (zu 53 1 [55,49,61] (by decide)) 120)⟩,⟨⟨Z277,(R (R (zp true [13,26] [32] 0 1 (by decide)) u14 14) u78 78),Z277,Z277⟩,⟨Z1307,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),Z1307,Z1307⟩,⟨Z2176,(zp false [18,29,30] [] 0 0 (by decide)),Z2176,Z2176⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨(R Z401 u80 80),(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1487,(zp false [30,51] [46] 0 1 (by decide)),Z1487,Z1487⟩,⟨bk109.1.2.2.2.2.1,(zp false [24,30,57] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,bk109.2.2.2.1.2.1⟩,⟨⟨Z767,(R (R (R (zp true [13,28,38] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z767,Z767⟩,⟨Z1755,(zp false [5,17,57] [] 0 0 (by decide)),Z1755,Z1755⟩,bk113.1.2.2.1.2.2,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 51 4 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1150,(zp false [5,30] [46] 0 1 (by decide)),Z1150,Z1150⟩,⟨Z1994,(R (zp false [9,29,63] [] 0 0 (by decide)) u64 64),Z1994,Z1994⟩,(R (zl 54 0 [55,52,50,38,22] (by decide)) u56 56)⟩,⟨⟨Z321,(zp true [35,37] [32] 0 1 (by decide)),Z321,Z321⟩,⟨Z1323,(zp false [20,30] [46] 0 1 (by decide)),Z1323,Z1323⟩,⟨bk43.1.2.2.2.1.1,(zp false [20,29,30] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨Z495,(R (R (zp true [13,14,41] [] 0 0 (by decide)) u14 14) u78 78),Z495,Z495⟩,⟨(R u32 Z1574 32),(zp false [53,57] [46] 0 1 (by decide)),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(zu 61 1 [63,53,29] (by decide))⟩,⟨⟨Z883,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u14 14) u78 78),Z883,Z883⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,bk113.2.1.1.1.2.2,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨Z178,(m.conC 8 (by decide)),Z178,Z178⟩,⟨Z1166,(zp false [6,33] [46] 0 1 (by decide)),Z1166,Z1166⟩,⟨Z2046,(R (R (zp false [17,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z2046,Z2046⟩,(R u120 (zu 55 1 [54,53,51] (by decide)) 120)⟩,⟨⟨Z347,(R (R (zp true [7,13,38] [] 0 0 (by decide)) u14 14) u78 78),Z347,Z347⟩,⟨(R Z1356 u92 92),(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk107.2.1.1.2.1.1,(R (R (R (zp false [23,27,63] [] 0 0 (by decide)) u64 64) u88 88) u92 92),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,bk107.2.2.2.1.2.1⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (R (zp true [13,21,62] [] 0 0 (by decide)) u14 14) u22 22) u78 78),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1590,(zp false [3,9,57] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨(R Z2456 u64 64),(zp false [29,30,57] [] 0 0 (by decide)),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(zu 62 1 [63,60,30] (by decide))⟩,⟨⟨(R Z960 u20 20),(R (R (zp true [13,59,62] [] 0 0 (by decide)) u14 14) u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1864,(R (zp false [6,23,30] [] 0 0 (by decide)) u88 88),Z1864,Z1864⟩,(R u84 (zu 51 1 [49,35,19] (by decide)) 84),(zb 28 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
