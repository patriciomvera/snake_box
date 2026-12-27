import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s16791 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139653010145376) (lf 57349) (lf 57349)) (lf 1062952877965000868) (lf 778263) (lf 1139548160517701820)) (node (node (lf 11476885643) (lf 8855365006862502707272) (lf 11476885643) (lf 11476885643)) (lf 31339638579237) (lf 1892581) (lf 3350935)) (node (node (lf 434197) (lf 129752305074196) (lf 434197) (lf 434197)) (lf 1564735) (lf 68727060930637) (lf 3375485)) (node (node (lf 26940786663461) (lf 127555160834096) (lf 26940786663461) (lf 26940786663461)) (lf 1044953874296258756) (lf 68727329415221) (lf 109962437656616))) (node (node (node (lf 2483134469) (lf 8855337962174994251806) (lf 2483134469) (lf 2483134469)) (lf 11476983951) (lf 16711950553) (lf 3350935)) (node (node (lf 1171471) (lf 10738532360) (lf 1171471) (lf 1171471)) (lf 134702859493557) (lf 16443580645) (lf 3391821)) (node (node (lf 153935386165256) (lf 15973220462) (lf 153935386165256) (lf 153935386165256)) (lf 1581121) (lf 15906676941) (lf 102264245534736)) (node (node (lf 57728186064937) (lf 1540176) (lf 57728186064937) (lf 57728186064937)) (lf 59928820162573) (lf 1117027414004498612) (lf 139650057355316))) (node (node (node (lf 2617319431) (lf 7527109350565335220276) (lf 2617319431) (lf 2617319431)) (lf 1369129474381381648) (lf 794717) (lf 3408153)) (node (node (lf 13892837519) (lf 91268860657676) (lf 13892837519) (lf 13892837519)) (lf 136902151184565) (lf 16577847527) (lf 3375457)) (node (node (lf 10551960982613777367054) (lf 11006509092) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 5167980613) (lf 17114718439) (lf 123154966773776)) (node (node (lf 128105521160329) (lf 16375513168) (lf 128105521160329) (lf 128105521160329)) (lf 1071978770998051014) (lf 13872496543863466164280) (lf 131953878499386))) (node (node (node (lf 110510650499205) (lf 131955220676686) (lf 110510650499205) (lf 110510650499205)) (lf 12953460881) (lf 2089183) (lf 3211559)) (node (node (lf 88520417992841) (lf 12617629710) (lf 88520417992841) (lf 88520417992841)) (lf 138001394393267) (lf 132506789388457) (lf 3342701)) (node (node (lf 1315079681179164676) (lf 101166478721066) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 40136939708425) (lf 132507192107241) (lf 9371873810140984098832)) (node (lf 12684976293) (lf 62127843418185) (lf 16980599019) (lf 136352864600136)))) (node (node (node (node (lf 1106053) (lf 138555109113976) (lf 1106053) (lf 1106053)) (lf 1062952877964951692) (lf 1540295950055555094) (lf 14093884496544365527102)) (node (node (lf 1206973497100812292) (lf 8855446073854818779212) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 64324987412517) (lf 1990891) (lf 3506497)) (node (node (lf 98966046916740) (lf 11409817642) (lf 98966046916740) (lf 98966046916740)) (lf 69823216705567) (lf 132507057873101) (lf 3473789)) (node (node (lf 31339370061863) (lf 101167015591986) (lf 31339370061863) (lf 31339370061863)) (lf 1044953874296258696) (lf 68727329300533) (lf 138549740404776))) (node (node (node (lf 4630814725) (lf 98967321215016) (lf 4630814725) (lf 4630814725)) (lf 16040583335) (lf 761883) (lf 3293449)) (node (node (lf 9961593097067773902854) (lf 90169080578056) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 6936804533563976614036) (lf 15906676933) (lf 3211601)) (node (node (lf 3959676955) (lf 8560036937906308562980) (lf 3959676955) (lf 3959676955)) (lf 175926222979120) (lf 69826572574799) (lf 113259361976336)) (node (node (lf 97318121824393) (lf 16376103028) (lf 97318121824393) (lf 97318121824393)) (lf 130305886822541) (lf 8523817079) (lf 1671244))) (node (node (node (lf 11208302727) (lf 9150512901047276126260) (lf 11208302727) (lf 11208302727)) (lf 11216124835161333628944) (lf 1024093) (lf 3359007)) (node (node (lf 26939175854093) (lf 101164465455116) (lf 26939175854093) (lf 26939175854093)) (lf 1116998273120764072) (lf 1908841) (lf 3514795)) (node (node (lf 8191210140627843072142) (lf 93469628776486) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 112163609419908) (lf 62129856946281) (lf 8265006115321614434320)) (node (lf 163831125205002) (lf 8781650092016033906830) (lf 136905641238713) (lf 109964048269376))) (node (node (node (lf 7379454313395251101828) (lf 8265042170506912530496) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132504104607889) (lf 193520556818524) (lf 3162411)) (node (node (lf 97317584773257) (lf 10738630676) (lf 97317584773257) (lf 97317584773257)) (lf 9224218816401005428890) (lf 132506789159081) (lf 3457393)) (node (node (lf 12148088997) (lf 127554758180906) (lf 12148088997) (lf 12148088997)) (lf 57729259970569) (lf 132507124990184) (lf 102265185058846)) (node (lf 15906201741) (lf 62127843418129) (lf 17114816699) (lf 123158993305676)))) (node (node (node (node (lf 1204359) (lf 102265185058846) (lf 1204359) (lf 1204359)) (lf 16040468651) (lf 1777815) (lf 1148555360443547838)) (node (node (lf 1207006482449645572) (lf 9396019212) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 64324987297813) (lf 7047258181) (lf 3227973)) (node (node (lf 10671546515) (lf 11946688562) (lf 10671546515) (lf 10671546515)) (lf 12953575583) (lf 139104396091621) (lf 3408255)) (node (node (lf 57727112241161) (lf 12617973816) (lf 57727112241161) (lf 57727112241161)) (lf 5167996939) (lf 139104664576181) (lf 105565196386356))) (node (node (node (lf 13221568645) (lf 8265042157312772997160) (lf 13221568645) (lf 13221568645)) (lf 1071961176731369638) (lf 12765696389844770045978) (lf 3244301)) (node (node (lf 87420906365063) (lf 8560081958509419560968) (lf 87420906365063) (lf 87420906365063)) (lf 4362543157) (lf 15369543845) (lf 3539285)) (node (node (lf 12550660251) (lf 8560081973902582349860) (lf 12550660251) (lf 12550660251)) (lf 106115557171361) (lf 140203907735783) (lf 138548129792016)) (node (node (lf 128104447402121) (lf 127556503011396) (lf 128104447402121) (lf 128104447402121)) (lf 1062970472097464460) (lf 17114800375) (lf 2031736))) (node (node (node (lf 2751602697) (lf 109963645616186) (lf 2751602697) (lf 2751602697)) (lf 1974449) (lf 16980353229) (lf 3490079)) (node (node (lf 44533509398543) (lf 127552744914956) (lf 44533509398543) (lf 44533509398543)) (lf 1116998273120764072) (lf 108807751488355205487820840) (lf 3309923)) (node (node (lf 123708011454623) (lf 8560118003799113007142) (lf 123708011454623) (lf 123708011454623)) (lf 5302198343) (lf 62129856913457) (lf 8855337954478412857360)) (node (lf 1532075) (lf 44535523155985) (lf 1121531562716496056) (lf 131954281152576))) (node (node (node (lf 1006739467) (lf 8855355995265201438784) (lf 1006739467) (lf 1006739467)) (lf 133602810945683) (lf 1013431976714764448) (lf 3326251)) (node (node (lf 792721505079361672) (lf 97866467393556) (lf 792721505079361672) (lf 792721505079361672)) (lf 12685107381) (lf 7449976939) (lf 3408249)) (node (node (lf 1026919682362613892) (lf 12617908272) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 12101532530700077023240) (lf 132507124957360) (lf 113260301500446)) (node (lf 12685025421) (lf 62128917192721) (lf 14020088513050675347548) (lf 139651667968076)))) (node (node (node (node (lf 1409359877) (lf 139648580960286) (lf 1409359877) (lf 1409359877)) (lf 12819243151) (lf 1630359) (lf 3187075)) (node (node (lf 9731940485) (lf 14161412144) (lf 9731940485) (lf 9731940485)) (lf 134702591025331) (lf 7315693605) (lf 3424585)) (node (node (lf 3825377289) (lf 13154648132) (lf 3825377289) (lf 3825377289)) (lf 17114325179) (lf 16980517101) (lf 3539327)) (node (node (lf 31338833158153) (lf 134152767569976) (lf 31338833158153) (lf 31338833158153)) (lf 1053955576194228362) (lf 139104664461493) (lf 123157382692916))) (node (node (node (lf 11074183301) (lf 112162266251316) (lf 11074183301) (lf 11074183301)) (lf 1450033) (lf 2056395) (lf 3293455)) (node (node (lf 13892722831) (lf 9127460872) (lf 13892722831) (lf 13892722831)) (lf 4362543145) (lf 16040927463) (lf 3359067)) (node (node (lf 1302559) (lf 101166076067876) (lf 1302559) (lf 1302559)) (lf 869299194305052832) (lf 17114734831) (lf 7600770206279531741200)) (node (node (lf 128105521160357) (lf 15570108496) (lf 128105521160357) (lf 128105521160357)) (lf 100948774286038799349235726) (lf 2039929) (lf 109963645616186))) (node (node (node (lf 79791760605864921497911300) (lf 123158187999296) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16174686353) (lf 1040479) (lf 3227941)) (node (node (lf 44533509398537) (lf 10738581518) (lf 44533509398537) (lf 44533509398537)) (lf 105016045559987) (lf 136904835915977) (lf 3178861)) (node (node (lf 123158188531870) (lf 11140726822) (lf 123158188531870) (lf 123158188531870)) (lf 15503843527) (lf 62129722499121) (lf 8265069165716397735952)) (node (lf 12550758539) (lf 62128917192783) (lf 8389615675) (lf 112163608428616))) (node (node (node (lf 10403029131) (lf 7600977402648716738632) (lf 10403029131) (lf 10403029131)) (lf 133052988022930) (lf 843877) (lf 3309873)) (node (node (lf 12013723795) (lf 104463537258516) (lf 12013723795) (lf 12013723795)) (lf 139101174472885) (lf 16846266603) (lf 3506553)) (node (node (lf 1324114368224616454) (lf 1071953475720052784) (lf 1324114368224616454) (lf 1324114368224616454)) (lf 128107668906181) (lf 16577880243) (lf 138549069316126)) (node (lf 15906349221) (lf 7852302357) (lf 139104664395965) (lf 138552290541646))))) (node (node (node (node (node (lf 90117) (lf 136355548954736) (lf 90117) (lf 90117)) (lf 1062946280492531852) (lf 974919) (lf 1139544861982818492)) (node (node (lf 13624500363) (lf 8855446071655795523656) (lf 13624500363) (lf 13624500363)) (lf 31339638579221) (lf 1990885) (lf 3375425)) (node (node (lf 98966046916740) (lf 134150351650836) (lf 98966046916740) (lf 98966046916740)) (lf 35738356244511) (lf 13429788193594314408036) (lf 3391869)) (node (node (lf 31338833174565) (lf 8781713125362212110384) (lf 31338833174565) (lf 31338833174565)) (lf 972888033719779464) (lf 8389599349) (lf 112161460944936))) (node (node (node (lf 4630618117) (lf 8265060166213724373022) (lf 4630618117) (lf 4630618117)) (lf 16040419495) (lf 16711885001) (lf 3547567)) (node (node (lf 43432789811215) (lf 6125057697579801018376) (lf 43432789811215) (lf 43432789811215)) (lf 101716973625493) (lf 15638241477) (lf 3359055)) (node (node (lf 153935386148872) (lf 16375873652) (lf 153935386148872) (lf 153935386148872)) (lf 35738356228145) (lf 16980484301) (lf 105562780467216)) (node (node (lf 57727649128457) (lf 15570796648) (lf 57727649128457) (lf 57727649128457)) (lf 59928551661581) (lf 1135041812513980596) (lf 1523770))) (node (node (node (lf 2617368583) (lf 7600896326860307644468) (lf 2617368583) (lf 2617368583)) (lf 1369155863667154984) (lf 6510321741) (lf 3424537)) (node (node (lf 7600770206283894702214) (lf 93467883945996) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 136901614280873) (lf 16040911047) (lf 3408225)) (node (node (lf 105014166282383) (lf 127554355527716) (lf 105014166282383) (lf 105014166282383)) (lf 6778626117) (lf 17114718415) (lf 7379562399781945344016)) (node (node (lf 6789194545579406164104) (lf 8781713156148537688168) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 999912930287337614) (lf 1693419988264484920) (lf 136351925076026))) (node (node (node (lf 110512261177481) (lf 138555109113976) (lf 110512261177481) (lf 110512261177481)) (lf 16174817457) (lf 1826975) (lf 3227943)) (node (node (lf 88520417976457) (lf 9530114062) (lf 88520417976457) (lf 88520417976457)) (lf 7010609527555859234970) (lf 136904835899561) (lf 3162479)) (node (node (lf 1315106069458231300) (lf 12617859114) (lf 1315106069458231300) (lf 1315106069458231300)) (lf 57729259986953) (lf 132507192107185) (lf 8855446040869469945872)) (node (lf 11476967565) (lf 44535388905489) (lf 16980598971) (lf 138551887888456)))) (node (node (node (node (lf 1138821) (lf 139654620758136) (lf 1138821) (lf 1138821)) (lf 11879669927) (lf 1777875) (lf 14093884494345342271550)) (node (node (lf 9887797105876965343236) (lf 8855446074954330406990) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 31339638464533) (lf 133056612319460) (lf 3522881)) (node (node (lf 12080816260) (lf 828759099197292592) (lf 12080816260) (lf 12080816260)) (lf 12953575611) (lf 16175177963) (lf 3506557)) (node (node (lf 26940786663433) (lf 12617924658) (lf 26940786663433) (lf 26940786663433)) (lf 1044953874296242312) (lf 8389566517) (lf 139649252048936))) (node (node (node (lf 9463472261) (lf 7084360464600666636328) (lf 9463472261) (lf 9463472261)) (lf 16040386703) (lf 1007691) (lf 3326217)) (node (node (lf 87420906365067) (lf 6494001586253917896712) (lf 87420906365067) (lf 87420906365067)) (lf 9002857885867424759972) (lf 15906676901) (lf 3375445)) (node (node (lf 3959644171) (lf 91270471270436) (lf 3959644171) (lf 3959644171)) (lf 106115691421873) (lf 13503521126143666995278) (lf 123154966773776)) (node (node (lf 128104984289447) (lf 12751339582) (lf 128104984289447) (lf 128104984289447)) (lf 1062970472097464516) (lf 8523800691) (lf 1687630))) (node (node (node (lf 13355786375) (lf 9150593965840568942644) (lf 13355786375) (lf 13355786375)) (lf 1450153) (lf 8389369933) (lf 3408159)) (node (node (lf 44531361898509) (lf 12617613324) (lf 44531361898509) (lf 44531361898509)) (lf 136352328261812) (lf 66528037642313) (lf 3539297)) (node (node (lf 8191210140077751713934) (lf 6789194543922755797030) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1026932878649892996) (lf 62129856946257) (lf 8855301925681393827856)) (node (lf 163834346553387) (lf 44535523156041) (lf 1121531563521933528) (lf 112163071557696))) (node (node (node (lf 900812294115631238) (lf 8855337980866691924032) (lf 900812294115631238) (lf 900812294115631238)) (lf 1378164161628233746) (lf 1585320401457348688) (lf 3195179)) (node (node (lf 792713258540826760) (lf 90169885884436) (lf 792713258540826760) (lf 792713258540826760)) (lf 9224227823600260169882) (lf 9150666052579048063176) (lf 3482023)) (node (node (lf 15369314469) (lf 129753781469226) (lf 15369314469) (lf 15369314469)) (lf 57729796874249) (lf 1085498367919587504) (lf 105563719991326)) (node (lf 12685025445) (lf 62128917192777) (lf 16846315707) (lf 131955086458956)))) (node (node (node (node (lf 1204363) (lf 105563719991326) (lf 1204363) (lf 1204363)) (lf 12819243175) (lf 1728711) (lf 1148555359906676926)) (node (node (lf 1207006482650996740) (lf 14161182740) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 103916265447603) (lf 7047258149) (lf 3293509)) (node (node (lf 10671546503) (lf 12349341752) (lf 10671546503) (lf 10671546503)) (lf 17114341567) (lf 132507057823949) (lf 3441023)) (node (node (lf 31339370061861) (lf 107764488110136) (lf 31339370061861) (lf 31339370061861)) (lf 13893214411) (lf 139104933028069) (lf 109963242962996))) (node (node (node (lf 10000375941) (lf 9150666016837537234984) (lf 10000375941) (lf 10000375941)) (lf 1071953479747289230) (lf 1810635) (lf 3293453)) (node (node (lf 9731956871) (lf 96766150443016) (lf 9731956871) (lf 9731956871)) (lf 66524816023605) (lf 7449944167) (lf 3359063)) (node (node (lf 12550627475) (lf 96768029491236) (lf 12550627475) (lf 12550627475)) (lf 106115557105825) (lf 132507192058063) (lf 139647641436176)) (node (node (lf 97318121808009) (lf 129755526299716) (lf 97318121808009) (lf 97318121808009)) (lf 1062970472097415308) (lf 16712130791) (lf 2064508))) (node (node (node (lf 4899086345) (lf 139650460008506) (lf 4899086345) (lf 4899086345)) (lf 16174686377) (lf 138553499295948) (lf 3522847)) (node (node (lf 26939175837705) (lf 129751768203276) (lf 26939175837705) (lf 26939175837705)) (lf 1531963) (lf 108807456308923179341512744) (lf 3211625)) (node (node (lf 123708011454609) (lf 101166210285606) (lf 123708011454609) (lf 123708011454609)) (lf 13893181639) (lf 62129856716849) (lf 7600977371862391160848)) (node (lf 1400971) (lf 53331750412361) (lf 1121530463204868280) (lf 136352327729216))) (node (node (node (lf 2885787659) (lf 8265069192104676802624) (lf 2885787659) (lf 2885787659)) (lf 133603213598867) (lf 1013431976714764448) (lf 3178801)) (node (node (lf 1204243) (lf 9002839851673342902292) (lf 1204243) (lf 1204243)) (lf 139100906021045) (lf 7315742763) (lf 3424633)) (node (node (lf 161630893957126) (lf 107763951239216) (lf 161630893957126) (lf 161630893957126)) (lf 12101532530700077006856) (lf 132506990739632) (lf 123155906297886)) (node (lf 15906349233) (lf 101553901350691461164236816) (lf 1711436586065756252) (lf 123159127523406)))) (node (node (node (node (lf 2483101701) (lf 9371783745845017919518) (lf 2483101701) (lf 2483101701)) (lf 16040583345) (lf 2023575) (lf 3227907)) (node (node (lf 13758505101) (lf 14161477688) (lf 13758505101) (lf 13758505101)) (lf 134702859460787) (lf 7852564517) (lf 3457353)) (node (node (lf 153933104447496) (lf 1310800) (lf 153933104447496) (lf 153933104447496)) (lf 140200551866527) (lf 16175177933) (lf 86871082516496)) (node (node (lf 57728185999397) (lf 12752224318) (lf 57728185999397) (lf 57728185999397)) (lf 1679437) (lf 1135043461982863588) (lf 131953475846196))) (node (node (node (lf 13221666949) (lf 136351522422836) (lf 13221666949) (lf 13221666949)) (lf 62126769446953) (lf 2056347) (lf 3326223)) (node (node (lf 10671480971) (lf 81373255860236) (lf 10671480971) (lf 10671480971)) (lf 8120705081) (lf 16577798375) (lf 3391835)) (node (node (lf 10551960965571011592206) (lf 12617809956) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 869299194036617376) (lf 16175194319) (lf 8264852992934283558928)) (node (node (lf 128104447385737) (lf 1071986461069115472) (lf 128104447385737) (lf 128104447385737)) (lf 100949364644900102929465358) (lf 66528440295481) (lf 112162668904506))) (node (node (node (lf 92918464454791) (lf 136352327729216) (lf 92918464454791) (lf 92918464454791)) (lf 12953460905) (lf 778271) (lf 3309861)) (node (node (lf 10035389073414974177288) (lf 90169483231246) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 105016045559979) (lf 136904835915945) (lf 3195245)) (node (node (lf 1008911880453079184) (lf 127554489745446) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 13893165191) (lf 62129454063665) (lf 8855364976076177129488)) (node (lf 11879669925) (lf 53331750412305) (lf 8523833403) (lf 113263120072776))) (node (node (node (lf 11476770955) (lf 8265060189303468556360) (lf 11476770955) (lf 11476770955)) (lf 1089973376486105234) (lf 876645) (lf 3326257)) (node (node (lf 12013756563) (lf 107762072190996) (lf 12013756563) (lf 12013756563)) (lf 16980123837) (lf 15906726091) (lf 3539321)) (node (node (lf 15503515783) (lf 11811815472) (lf 15503515783) (lf 15503515783)) (lf 119310502109321) (lf 16846315699) (lf 139648580960286)) (node (lf 15906152589) (lf 186924762103876) (lf 1139548161054703836) (lf 139651802185806))))) (node (node (node (node (node (lf 90119) (lf 138554572243056) (lf 90119) (lf 90119)) (lf 1062952877965000844) (lf 581655) (lf 14093884496544902529118)) (node (node (lf 7453250302387237781643) (lf 8265069198701746569292) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 64325255864371) (lf 1925351) (lf 3408193)) (node (node (lf 10000416900) (lf 11007164452) (lf 10000416900) (lf 10000416900)) (lf 69823350956091) (lf 13429734148749317144652) (lf 3416479)) (node (node (lf 22542605918217) (lf 129754184122416) (lf 22542605918217) (lf 22542605918217)) (lf 1044945627757707400) (lf 68727597867061) (lf 123156577386536))) (node (node (node (lf 2483200005) (lf 8855355976573503766558) (lf 2483200005) (lf 2483200005)) (lf 16040583339) (lf 778333) (lf 3211529)) (node (node (lf 9961376916589078724614) (lf 6493992579054663139336) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 134702591025317) (lf 15638241445) (lf 3440975)) (node (node (lf 2080595987) (lf 6494001601647080685604) (lf 2080595987) (lf 2080595987)) (lf 175926223028280) (lf 9298240007368016167116) (lf 109960827043856)) (node (node (lf 92919941079177) (lf 15839232108) (lf 92919941079177) (lf 92919941079177)) (lf 100344827939109294114947140) (lf 1135043461982748852) (lf 1572928))) (node (node (node (lf 9597689991) (lf 9150485879449511854132) (lf 9597689991) (lf 9597689991)) (lf 1369155862660448272) (lf 8389402717) (lf 3490073)) (node (node (lf 1187857) (lf 96766418878476) (lf 1187857) (lf 1187857)) (lf 136902151184553) (lf 16040911015) (lf 3440993)) (node (node (lf 8191210140627843104918) (lf 129753378816036) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11953940561512800755716) (lf 9372026984762366017742) (lf 7527136352371890192400)) (node (node (lf 8560118009301034123428) (lf 129757942218856) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1071978770998050958) (lf 1693419988130267192) (lf 138550948364346))) (node (node (node (lf 756683911430455428) (lf 7527172407557188288576) (lf 756683911430455428) (lf 756683911430455428)) (lf 16174686353) (lf 1843297) (lf 3309863)) (node (node (lf 97316510998665) (lf 129751902421006) (lf 97316510998665) (lf 97316510998665)) (lf 9224227824150620029098) (lf 136905372803273) (lf 3244399)) (node (node (lf 10773348927599102173188) (lf 107763548586026) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 57729796874309) (lf 132507192074417) (lf 98966650126366)) (node (lf 15906201765) (lf 62128917192781) (lf 17114816755) (lf 139651399532616)))) (node (node (node (node (lf 1204357) (lf 139654889193596) (lf 1204357) (lf 1204357)) (lf 12819243179) (lf 1777863) (lf 115457101795695841518534718)) (node (node (lf 9887797105876965343236) (lf 9298276029010826690656) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 64325255864357) (lf 1876069) (lf 3547567)) (node (node (lf 1237015) (lf 96767761317936) (lf 1237015) (lf 1237015)) (lf 106115691405471) (lf 16980484331) (lf 3359103)) (node (node (lf 57727649128487) (lf 11946033202) (lf 57727649128487) (lf 57727649128487)) (lf 1663051) (lf 139104933028083) (lf 1474612))) (node (node (node (lf 10000343173) (lf 105564391079976) (lf 10000343173) (lf 10000343173)) (lf 16040583311) (lf 614427) (lf 3178765)) (node (node (lf 9731956875) (lf 8560036922513145774088) (lf 9731956875) (lf 9731956875)) (lf 9002857885867424645268) (lf 16443547845) (lf 3391829)) (node (node (lf 10671579283) (lf 93469494558756) (lf 10671579283) (lf 10671579283)) (lf 106115691421857) (lf 140203907735787) (lf 131951059927056)) (node (node (lf 101716168335497) (lf 129755123646526) (lf 101716168335497) (lf 101716168335497)) (lf 990904631520952460) (lf 8523800679) (lf 1835104))) (node (node (node (lf 11208351879) (lf 9298167918430513791028) (lf 11208351879) (lf 11208351879)) (lf 1581233) (lf 15101305037) (lf 3440927)) (node (node (lf 26939175854089) (lf 107761535320076) (lf 26939175854089) (lf 26939175854089)) (lf 136351858458792) (lf 66528037642281) (lf 3195235)) (node (node (lf 106113677910161) (lf 8560081975002093977638) (lf 106113677910161) (lf 106113677910161)) (lf 125357748953220) (lf 62129856946225) (lf 7527172381168909221904)) (node (lf 163834346430474) (lf 53331750412365) (lf 1121531563521933496) (lf 113262583201856))) (node (node (node (lf 900812294115631236) (lf 7600977398250670227520) (lf 900812294115631236) (lf 900812294115631236)) (lf 102816485367955) (lf 193520556818512) (lf 3244331)) (node (node (lf 792721505079378060) (lf 93468420816916) (lf 792721505079378060) (lf 792721505079378060)) (lf 106115557187765) (lf 9150666052579048063144) (lf 3252619)) (node (node (lf 12148056197) (lf 8560118009296671146032) (lf 12148056197) (lf 12148056197)) (lf 12101532530700077023300) (lf 1085498367919587504) (lf 109961766567966)) (node (lf 11879620749) (lf 53331750363153) (lf 16846250171) (lf 136353133035596)))) (node (node (node (node (lf 80273610948740) (lf 113260301500446) (lf 80273610948740) (lf 80273610948740)) (lf 11879637135) (lf 1827015) (lf 1148553160883421374)) (node (node (lf 9731940491) (lf 1826976) (lf 9731940491) (lf 9731940491)) (lf 101716973740197) (lf 7852630117) (lf 3342661)) (node (node (lf 86871553228934) (lf 1540256) (lf 86871553228934) (lf 86871553228934)) (lf 140200686117023) (lf 16175177957) (lf 3473791)) (node (node (lf 26940786647049) (lf 127555697705016) (lf 26940786647049) (lf 26940786647049)) (lf 13758980235) (lf 139104933028021) (lf 112162266251316))) (node (node (node (lf 11074117765) (lf 9298239969427482083368) (lf 11074117765) (lf 11074117765)) (lf 1071961176731369614) (lf 2056413) (lf 3326221)) (node (node (lf 10671497359) (lf 101164197019656) (lf 10671497359) (lf 10671497359)) (lf 3825639465) (lf 7047274535) (lf 3424599)) (node (node (lf 12550627467) (lf 97867541135396) (lf 12550627467) (lf 12550627467)) (lf 7121298999747529801888) (lf 16175194343) (lf 7379409277394614468624)) (node (node (lf 128104984289445) (lf 1062977062656868432) (lf 128104984289445) (lf 128104984289445)) (lf 61028331806735) (lf 17114783987) (lf 2080894))) (node (node (node (lf 40134926016521) (lf 112163071557696) (lf 40134926016521) (lf 40134926016521)) (lf 12953460881) (lf 794719) (lf 3178789)) (node (node (lf 44531361882121) (lf 134149814779916) (lf 44531361882121) (lf 44531361882121)) (lf 34638576115755) (lf 136905372803303) (lf 3228009)) (node (node (lf 105563922088080) (lf 12617826342) (lf 105563922088080) (lf 105563922088080)) (lf 15503794375) (lf 62129722695761) (lf 8265060158517142978576)) (node (lf 1925291) (lf 62127843434569) (lf 2056315) (lf 138551351017536))) (node (node (node (lf 2885804043) (lf 8855365002464456196160) (lf 2885804043) (lf 2885804043)) (lf 102266662445202) (lf 123709958095008) (lf 3211569)) (node (node (lf 3422724115) (lf 101165002326036) (lf 3422724115) (lf 3422724115)) (lf 16980091067) (lf 7449960491) (lf 3449251)) (node (node (lf 161635054714919) (lf 1044931877553176624) (lf 161635054714919) (lf 161635054714919)) (lf 128106595147973) (lf 7852679219) (lf 131951999451166)) (node (lf 15906250893) (lf 1990867) (lf 1711436586065690716) (lf 131955220676686)))) (node (node (node (node (lf 4630585349) (lf 7600959365160463040542) (lf 4630585349) (lf 4630585349)) (lf 16040468623) (lf 9076798002143725928598) (lf 3252619)) (node (node (lf 13758472325) (lf 1728700) (lf 13758472325) (lf 13758472325)) (lf 134702322573477) (lf 6778560549) (lf 3539273)) (node (node (lf 153935386165268) (lf 15570567272) (lf 153935386165268) (lf 153935386165268)) (lf 17114325151) (lf 139104127590605) (lf 92368640737296)) (node (node (lf 57727112224777) (lf 107764756643908) (lf 57727112224777) (lf 57727112224777)) (lf 59928820162629) (lf 9298276040563618513076) (lf 136351522422836))) (node (node (node (lf 13221798021) (lf 139650057355316) (lf 13221798021) (lf 13221798021)) (lf 62125695639569) (lf 9224371956932425629850) (lf 3522833)) (node (node (lf 113810124955787) (lf 10738565132) (lf 113810124955787) (lf 113810124955787)) (lf 8120639529) (lf 15638257863) (lf 3490139)) (node (node (lf 10551960982613777399830) (lf 104464611000356) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 869298094524989600) (lf 17114718443) (lf 8855148803294062952464)) (node (node (lf 101716705222793) (lf 15838576720) (lf 101716705222793) (lf 101716705222793)) (lf 100949364644900102929432590) (lf 1693419988264583272) (lf 113262180548666))) (node (node (node (lf 110510650499207) (lf 139650862661696) (lf 110510650499207) (lf 110510650499207)) (lf 11879653521) (lf 1843423) (lf 3326245)) (node (node (lf 79724190736521) (lf 93468018163726) (lf 79724190736521) (lf 79724190736521)) (lf 103916399648939) (lf 136905372803301) (lf 3244397)) (node (node (lf 1008911880453079184) (lf 129753513033766) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 1646665) (lf 13577312605488242360368) (lf 9150512881256066826256)) (node (lf 11879669901) (lf 62127843434513) (lf 17114833147) (lf 123158724870216))) (node (node (node (lf 13624254603) (lf 8855355999663247949896) (lf 13624254603) (lf 13624254603)) (lf 133053390676114) (lf 876647) (lf 3227955)) (node (node (lf 1220629) (lf 9932767252) (lf 1220629) (lf 1220629)) (lf 16980091061) (lf 15906726059) (lf 3187075)) (node (node (lf 126455112851590) (lf 8707908134668730171440) (lf 126455112851590) (lf 126455112851590)) (lf 128106595131529) (lf 9224480056519836713138) (lf 1376296)) (node (lf 15906349197) (lf 186924762103828) (lf 1139548161054703804) (lf 131956428636256))))) (node (node (node (node (node (lf 1161938600137375748) (lf 139654083887216) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 1062952877562298508) (lf 974871) (lf 14093884496544902398014)) (node (node (lf 1155085) (lf 8855365009061525962828) (lf 1155085) (lf 1155085)) (lf 29140480991253) (lf 1990887) (lf 3440961)) (node (node (lf 12080816274) (lf 11141382182) (lf 12080816274) (lf 12080816274)) (lf 69823350956063) (lf 13429788191944845590604) (lf 3441021)) (node (node (lf 57727112241189) (lf 134152230699056) (lf 57727112241189) (lf 57727112241189)) (lf 8560262138234951729288) (lf 8121131061) (lf 131952670539816))) (node (node (node (lf 4630683653) (lf 8265069173412979130398) (lf 4630683653) (lf 4630683653)) (lf 16040419471) (lf 1007709) (lf 3227913)) (node (node (lf 9961593089371192508422) (lf 8560027915313891016712) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 134702322458773) (lf 16443613413) (lf 3457359)) (node (node (lf 2080595979) (lf 6789149506826970382372) (lf 2080595979) (lf 2080595979)) (lf 175926223028272) (lf 1957999) (lf 112159850332176)) (node (node (lf 128104447402149) (lf 15973449838) (lf 128104447402149) (lf 128104447402149)) (lf 112713566560397) (lf 2023543) (lf 1638472))) (node (node (node (lf 10134560903) (lf 9150503893848021368884) (lf 10134560903) (lf 10134560903)) (lf 1369155863667154960) (lf 761933) (lf 3522841)) (node (node (lf 9346855575561) (lf 97865930522636) (lf 9346855575561) (lf 9346855575561)) (lf 105565532881064) (lf 15503777959) (lf 3490145)) (node (node (lf 8191210140627843104910) (lf 134151425392676) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 125358017413317) (lf 1974385) (lf 7600923328666862616592)) (node (node (lf 8560118009301034107016) (lf 134155988795496) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1071978770998018190) (lf 136905775456441) (lf 139650460008506))) (node (node (node (lf 900799099506311300) (lf 7600959383852160712768) (lf 900799099506311300) (lf 900799099506311300)) (lf 132503030800529) (lf 1585320401457348688) (lf 3326247)) (node (node (lf 97317584773261) (lf 1098966279941685268) (lf 97317584773261) (lf 97317584773261)) (lf 9224227824150619963546) (lf 136905372803241) (lf 3342703)) (node (node (lf 1315106070263537668) (lf 11409162282) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 44535120437257) (lf 132507057856689) (lf 1294366)) (node (lf 15906349227) (lf 53331750395921) (lf 17114816747) (lf 113263388508236)))) (node (node (node (node (lf 1138823) (lf 7379508364282998194206) (lf 1138823) (lf 1138823)) (lf 11879669903) (lf 2023641) (lf 1148555360443678942)) (node (node (lf 1207006482650996746) (lf 14161084424) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 64325255864341) (lf 7315726437) (lf 3178821)) (node (node (lf 253975) (lf 11812470832) (lf 253975) (lf 253975)) (lf 140200686117051) (lf 15906726093) (lf 3383707)) (node (node (lf 57728185999399) (lf 134152364916786) (lf 57728185999399) (lf 57728185999399)) (lf 5302231115) (lf 136905641320629) (lf 102266661453876))) (node (node (node (lf 11074084997) (lf 136350717116456) (lf 11074084997) (lf 11074084997)) (lf 855780697633505422) (lf 1007643) (lf 3195149)) (node (node (lf 113809185431691) (lf 91268592222216) (lf 113809185431691) (lf 113809185431691)) (lf 1515577) (lf 16443547813) (lf 3490133)) (node (node (lf 10671579275) (lf 6789194542823244169252) (lf 10671579275) (lf 10671579275)) (lf 106115691389089) (lf 16175194347) (lf 136349106503696)) (node (node (lf 128105521160359) (lf 13153992772) (lf 128105521160359) (lf 128105521160359)) (lf 1062962225558880396) (lf 16712130803) (lf 1966192))) (node (node (node (lf 13356032135) (lf 105565599039546) (lf 13356032135) (lf 13356032135)) (lf 1450129) (lf 16980386013) (lf 3473695)) (node (node (lf 44531361898505) (lf 9395896332) (lf 44531361898505) (lf 44531361898505)) (lf 136352328261800) (lf 66527500509225) (lf 3228003)) (node (node (lf 123705863954577) (lf 96768163708966) (lf 123705863954577) (lf 123705863954577)) (lf 125358017388676) (lf 62129856913489) (lf 8265042144118633463824)) (node (lf 1342130966965346314) (lf 62127843434573) (lf 1121531563521802424) (lf 123158187999296))) (node (node (node (lf 1138699) (lf 8265060184905422045248) (lf 1138699) (lf 1138699)) (lf 133603213615283) (lf 123709958095064) (lf 3309867)) (node (node (lf 792721505079378056) (lf 96766955749396) (lf 792721505079378056) (lf 792721505079378056)) (lf 12953559227) (lf 8855486620552901755048) (lf 3375481)) (node (node (lf 15369412773) (lf 101166881374256) (lf 15369412773) (lf 15369412773)) (lf 12101424440460528091144) (lf 132507124990128) (lf 112160789856286)) (node (lf 15906250917) (lf 62127843385361) (lf 2072701) (lf 138552156323916)))) (node (node (node (node (lf 872488965) (lf 123155906297886) (lf 872488965) (lf 872488965)) (lf 16040468647) (lf 2023623) (lf 9408965512754617893054)) (node (node (lf 112709673787531) (lf 14161313828) (lf 112709673787531) (lf 112709673787531)) (lf 101716973740181) (lf 7315693637) (lf 3408201)) (node (node (lf 3825393673) (lf 12751994942) (lf 3825393673) (lf 3825393673)) (lf 12819325087) (lf 139104396091597) (lf 3506559)) (node (node (lf 57727649128485) (lf 129754720993336) (lf 57727649128485) (lf 57727649128485)) (lf 13893197963) (lf 136905641205941) (lf 113261777895476))) (node (node (node (lf 13221601413) (lf 105565196386356) (lf 13221601413) (lf 13221601413)) (lf 1071961176731336846) (lf 1810587) (lf 3211535)) (node (node (lf 113810124972175) (lf 12617580552) (lf 113810124972175) (lf 113810124972175)) (lf 8120639541) (lf 7449927719) (lf 3490135)) (node (node (lf 837756402512576650) (lf 8560118002699601379364) (lf 837756402512576650) (lf 837756402512576650)) (lf 869299194305118384) (lf 140203907735759) (lf 7526983229984559317008)) (node (node (lf 101716168319113) (lf 1071984262045827152) (lf 101716168319113) (lf 101716168319113)) (lf 100949364644900102929465414) (lf 17114783975) (lf 105565599039546))) (node (node (node (lf 4899282953) (lf 113262583201856) (lf 4899282953) (lf 4899282953)) (lf 16174817457) (lf 778319) (lf 3195173)) (node (node (lf 44533509398541) (lf 81373390077966) (lf 44533509398541) (lf 44533509398541)) (lf 11585104751532957909018) (lf 132506789404841) (lf 3342697)) (node (node (lf 123156108132496) (lf 107763280150566) (lf 123156108132496) (lf 123156108132496)) (lf 13490512007) (lf 62129722695729) (lf 8855355968876922372112)) (node (lf 15772115115) (lf 44535523123217) (lf 8523849851) (lf 139650862661696))) (node (node (node (lf 9597722763) (lf 8855446067257749012544) (lf 9597722763) (lf 9597722763)) (lf 133053390684339) (lf 123709958062240) (lf 3244337)) (node (node (lf 12013707411) (lf 12617678868) (lf 12013707411) (lf 12013707411)) (lf 12953559221) (lf 16040960235) (lf 3473785)) (node (node (lf 1324114368224616454) (lf 1062946276331094064) (lf 1324114368224616454) (lf 1324114368224616454)) (lf 128106595147913) (lf 16443662515) (lf 136350046027806)) (node (lf 12684927117) (lf 1728659) (lf 139105067245757) (lf 136353267253326)))) (node (node (node (node (lf 1409392645) (lf 8265042151815214858270) (lf 1409392645) (lf 1409392645)) (lf 12819194023) (lf 15101272265) (lf 3293443)) (node (node (lf 918813498284261508) (lf 1827004) (lf 918813498284261508) (lf 918813498284261508)) (lf 134702322573461) (lf 15906709733) (lf 3375437)) (node (node (lf 1261038683465875464) (lf 15839002732) (lf 1261038683465875464) (lf 1261038683465875464)) (lf 1144019871287689374) (lf 16980484325) (lf 1179664)) (node (node (lf 31339370061833) (lf 13154877508) (lf 31339370061833) (lf 31339370061833)) (lf 44535388872717) (lf 1135043461982863540) (lf 138550545711156))) (node (node (node (lf 1006706695) (lf 7379535397975390371892) (lf 1006706695) (lf 1006706695)) (lf 62126769446929) (lf 1810525) (lf 3375385)) (node (node (lf 10671480967) (lf 90169349013516) (lf 10671480967) (lf 10671480967)) (lf 106115288703145) (lf 15638257831) (lf 3318163)) (node (node (lf 10551960982613777399822) (lf 107763145932836) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1613893) (lf 140203773452495) (lf 105562780467216)) (node (node (lf 128104984289417) (lf 15972810832) (lf 128104984289417) (lf 128104984289417)) (lf 100949364644899552838074382) (lf 1693419988264583224) (lf 123157785346106))) (node (node (node (lf 92918464454789) (lf 139651399532616) (lf 92918464454789) (lf 92918464454789)) (lf 16174686377) (lf 1827023) (lf 3162407)) (node (node (lf 88520417992845) (lf 101164599672846) (lf 88520417992845) (lf 88520417992845)) (lf 103916399648923) (lf 132506789388489) (lf 3309933)) (node (node (lf 123158188531856) (lf 96768432144426) (lf 123158188531856) (lf 123158188531856)) (lf 57729259987013) (lf 13577312604388730732592) (lf 9298086833846011674640)) (node (lf 15906250923) (lf 53331750395977) (lf 16980599027) (lf 131954818023496))) (node (node (node (lf 13624270987) (lf 8265069196502723313736) (lf 13624270987) (lf 13624270987)) (lf 1482805) (lf 1594336947366314084) (lf 3391803)) (node (node (lf 3556941843) (lf 127553281785876) (lf 3556941843) (lf 3556941843)) (lf 1135012671898730676) (lf 1941613) (lf 3219847)) (node (node (lf 1384489) (lf 8781695110963702595632) (lf 1384489) (lf 1384489)) (lf 128107668906121) (lf 2007157) (lf 105564391079976)) (node (lf 846773498378748044) (lf 186924761907220) (lf 1139548161054572732) (lf 138553498501216))))))
set_option maxRecDepth 524288 in
private def p16791 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3e413c460b88b2182a230c46114892ba60a98474906b12bc41a49dd88c227722bec3f50af911c622e84708787117c1e1447788ba11da1e2c45f07890f0622f83c0878f117c1e343c988be0f2230bc4610c2d183e230860e8c271184309414988c605220a2c4630289051e23181468c231184308461588c21852350c41f0d412b9e2ee8ab494e316d45384ae5883e276a4e9c46313a5052e231814a877304ec21683b895c700440844ac987260ec254bca970b7d29ee0158064948b16dc5224a1d82022b22350c45d14f51a4650e86908d2f1a5c3504ae1894a13ba56fc5b1016129262e785d10b1e1372058c4610bd22922055c0ab01620052234c45508d12b762ec8a429567043c5594a35824228d42e147038b0616fc37887050e0617ca56dc6f10b792b6622d810f02792b5e32181208bc317842ef848a8d331bd434c4ad5889e11ba569c53b13c12b462278a92959f17745334a9f88b2176c54f470d8b861bbc38784590e1a181a565c4610a722b2a533c46114cd19f6376867c959b28fc2e14acb863a184a4f0c46301822782564c587149911be22e846e958f174425e841c958b16c42e7461f800e1afc30f4a7d88b629f2561c10f02392b061838324957f01440904ab785e62452357c6f30dea2ada2aec5c30a52157437b468d8d921aba31ec68d0c791a8e38786a28dd7118429c86128abb1574374c6eb0dd12af6208841b0b9d2aee22885170bf52ae622885fa956f1a1c1944ab588c216c430846c78d8e1b243448328956717642d48aac947b116c51e4ab1946e2a962df8a53954a1c0a51dc303021e0c9451d8a52955f29543424aad8612194622c865095572a742df4a5988b22962554c4cb06e12a9e1c9843c9513115422285d715112a9638286f095471764550c5850be51946328813c952311845484a9f8b520c1452c4a3994720c9a23ac45d08e92a764f686f0953717645284a4388aa1114521467f8e0a19fa54cc53d15292a5e52d86ee8d671c3c3598408952b16d42db848a9527117420f846e8d171a3434547158e2a1a9e37586a6952317743084a8f80a60482546c23f06512a2e2c285be9513181c52e8468950f132c2e14a85851e046a541c4bf09dd2a06202811a94ff02d40af4a7d88d2043c365813d0ca71a343294a7b889a11c253cc43b0bfd29de36286438dea190a324c6830d121c3c36486490d8e04f42148468947b28f409e4a3994721c3253ac461062a051421d861094e7179c2f2848a94e30fd42f2857c88d7111422a86830d821c04193846b0ab217d2537c6c90d8d09d607b827493af275c08e4a6d821e294a036c461063a14e430a406b80d60024036452d88c20c7430844dd89ba14b2511c4b9093e288a535c53d0a82122a534c58f0b2e122a533c5390c1d29962ec85f29497116423486c10e1e19243868a4a948311645204a63939e298619286c70d921a2252fc42309ca174252ec6c114b71c3c3864a598c0e1c343878a578d060c92520c445148228da52ac7050e05294e22d8303025204f2528c6af0d921c2c2f946ad8d5a1a5e3828696949f11642eb8a370c0e1c4638187050e2129361fe811d0c831ab43828640949704f4203860694930c643084a478bd216c4230830f0c21291625c860e948717cc520c46913d327a4381452d8b62118426a848b0bce14b43074a3f8d8e1b2437c4a3d864a28ee3248a398e1e1a0a51bc5d70be5131e0148162809f131c0274a358df21916364864489db127c2764a3389ea28c24fac40d081e27d2518c075039928be14c8a2d8aee09e2349c6bf0d2528ae32f8654820703dc0198102945313cc283435786ae0052513c0730121289603880c90111288e2b084ee809f013c0be49ef807627ba2e9c6730aae090a2e6c5cd081e174a36ac6ed0da9288609a8133002918be37f862e943f19b430e8176943b1bb436e464787520d3a311c6230c8d180e21c83b08bfb17f421a8602943712e42764a17942e1b6a347c4f30dc119a633486fd0d1d28663178a178dfe19d2370c0730746186628286d90c3219a40e646218c421b8232fc6fd0cbd285601e84b102e1198e24a83a30b16141a30ec61d0cc5284e27981ca89f7149427c84fb0879284632f86fd0ce5283e2bb859c8cc31984335c6ff0cd528361d9862c941700f4258834a941300f4258834c87671bf433443af876610cc1d74a078a0e28160488a038dbe18ce35f8632940318c44ffc6ed0d2127f62bb827a8cb31bb432c46cf8c3a1b3c23f49fb8a0a19a437e86d882ef010c0bb49f98e1e192241ac577053a1682419c8350b0620ca041c083087927de2bb84a10b3527d622e860f08720f0234dc6eb0d3527ce22e841f08e1229e0c68181114d11ce22e842108e5279622e89e493e3117c4f045ed85d20e2e2f685eb091504be0978014870b0e2c206838493df12b41a749ed8e0a1ab24f5c12f010927a638286c28803101c200860693cf117c1a989e587260f0a4f1c5e303a20bd417349e186a60f1a4efc35308ba0f0a4eec5e90c25276e22e844d08dd276609089d78c921c3c31f46518c0e0b9632886c90e2d0b8e172843b05c5275625984f50a55274e088812d0295274625084ea8a1b143428f848a884b10941fe49cf88aa1104234483b90b60ac441d49cd88aa0fc4236407980f201f421e49cb81ee09e24e4c033013d) (q (ReplayFast.packedGroup 6 0x28040454ba38036058a162c4b309260b145d0c02102c52e7e27a8245173b2d8c0e64b9b808612d4508c245142205e25ccc47908fa14125cbc0590d2a18aa5c7c07303992e0e188814d17052be601580dd15f12206440887d07a6221a43cc3e510f12dde1e783d510f521e61ec83eb10f122061e683df11012b9e27b852493d723a4482828b122502f605e89ea95230df42518031069922ae24f84a70b950d2e01884a306fa0d2a418c4cd099620c2311c2fb15ce093431188ab0b322e3a455c2fb152216d42db850d0bf91e063ef84cd0f0122963c384cb0f01228e4528197031a068c45148a5914a06740c388aa914b2ddc4524623952217743114b958016004c0824b938012004408244ed8ac213b215fc2bf04b60cda16ac2d512c52e4626589a2971f0cdc5c6c11f05992e2e140890496df2dbc2e14b778322249259ec4cd159a11a2593c40f00d9119e221846695f301dc04f442b80f6027a1dbc42b076d2a662868600825f10d421b82e68227074410040b3872e0052055cb2701562c9c0a48147022604ba02fc0ad0166005202dc05f00b600524f6ca730d631844311ca990c250b1626986bd0cb9047e5bb82c5023e161c220810107fa27b437886b10c462be21ffc06307fd2cc61978914964f04b40888144858b0b143d84ae396620d1208fc11f0f59293628c8600823f2ddc15782c515c61ec40a88b270ece116c3da858702022dfc2d48a4d023e111c3d38ae50f512c9e5bb82bf058a2b8c198832f0f622cf42cf8b270f652a6e0808a9a971307441714b878872184a59ec44f16792e160998278967b2a442ee85b50bfe2cf4300457b8af609e25c1c0b5028d2b8e5718b77170304044744b7f821e1d9a5bec5a90f6929d65be8471081e104453a4b7d886e10d418a8b09062a18425bdc45908ae1d825bcc44d08e92dde15f878c96d70bbc5b54b758a0217642fa4477883e11da571c2bf020d2b762c28adc86c711141b14aa588621c2a54dc44914992946189833893af29441fe45c18cb218c2212c4490b162a6c58243ff89d20e121b1c58515490d7e0048ae2823f0d7c35586b113da1acc31186f1023e0d8c2e043698a3208021b0c10f13ae2b621afc42507fe0d8408f863f0c461acc37d835e86c30d841b486b30dde17025b9c42708d112f625e84bb08392d462508b509557161c2238aaa96e3294c51b4a978bae2a5c3034b6f947e119a5b6c07503912dae1858b6983a20b9a5b3c1d103fd2d9612d8208954b2a945514b638cd619d25b0c3f108cd2d7e22a832496bb16642fe410b8c421412083c10b001a041a5adc0c113cd2d662c185be96af160c2f94b5594aa192a5a9c44f0e1d2d4624f85fc969f14ec2b842d7886611ba08dc11b02420a0c16b4abf857a2afa5a6c031069d2c462c28b10969714e430a435f86be17025a4c30f168f14e44ee433f87f60cfc1d64b4584ae0c2c19b44e389c617324cec34113392d0e18985430c292d063088615158a17442f385e5097212842454b3f94e6183a525c1290612176c5254b3d894e168259dc3130c212ce63228120966f28041a24b3594aa11242f94b0f82522c3a599c19512dd2cc634a865c965f25cc1fc88ee965b139c2e64b2b89520d2a594c7010be12a761fd8a9d0b791ade2ec86b6964f16144d4459d890e1672592ca6f08d12c8e2f4861696430d4c1e04349806e0d2236bc3510dad2c7e1a684a9076102ee0a580bb017e0052524c5b114912c762ee8b1b8b62183a58cc4e309152c5e258834e93ef0aa44fb82ac962b01240e24b13882e0f22588c2b70b7d2aae55583fc961f0c2456c4b0d806e0d2a585c64307712c2620d8144960f0d4405183b915031a641b8464182021904582437386e60dc41fc8a80960b1124080858b07f92c0e20281208a5b17742964b01808a019a57ac5d70b522bd257fc31d15fb17a43084afb8202293257cc2b7023a2bde20385be95eb14a4302470788561812369c1d905cd1b36278848f09a6141436686d28adb16a42eb84090c361c4c38386f90ad92bce2eb8af18b521812577c13102952bb6016806695d712844e884870b351ab635683fa8773193435283b8956716a43034aa98b522a2235cc4d10d721b4a52ec0310691229e21084768adb18142de85f10a4e132427f856c8e1f1084237470581720f1237fc53b07891bf652e84688d2f0db434b83a48deb0d4455446f38b52175c30346ed863a2b9a373ca9d07f516961c983c08b3f1694241859e8dc7124c30fc65902c511fe30f847e8c83190408d46db8bba183a36bc38f076d00ee01d834a8c93196c31980928773115c1dc445588aa1922368c1291565131e24e84c68d93062c453413f88b604fa236c45508d9181e22c86068277116c09d414188b60502304c4590c11181622c86048c1b116430643bf88ae0efa1dec45707790ede22b83b68777115c1dd44318d9210c230dc6c90c35001e37680068c4f1bb431346b98dfe1ae232bc6ff0cad1b3637f86da88131bd420446bf8dea1bca35ac7050d691ade38786b68d031a0437346bd8d021b5a34ac6810d2918e635f86388c531afc31446bb8dfa1b8a23fc6d108fd1ae6366847e88631af421846b78d7210c235ac6bb0861102635a84088c371adc20440078c36001a556c5a9148b176c0948aac827b116c09e446788aa119a07cc2990aee) (ReplayFast.packedGroup 6 0xeee48189990516251a0a0c3bd0776100c383413f828204fc2028407085a10bc1df87150c192d86062874310d20fbc43b46c7847e1b1c5b04beb860e0ac41924a3b971a0b2a3acc2b1147519f640c867c8dd70c4c375456d81ba1d6222cc4590ad92c4e589861496e715dc2d14aa7888a2a9a303c12914b627e42ed86069647108c27285cb0b9a2fc4163431986322c8a305c4e70ba104f64fc8a5b0c12182c217813c88ab18242938c2288030c1c341868908aa296c5378b7308012c661028beb03fd2a162d985d089b313642e8486b83a2093c10245f58bae17d2090ca85024107661fb83f504f102160ec808490cf219c60e886a90cf0fac43348a5963209740e34651821e0502213c427021e16a445286508e8730943a183f110d530961f683eb0e95308e05c83c4954f27a42fa486187e20f6c4304a8b85662a2a1e2c3930789117e22f8aa6967b0af459e4c2187262c8260fc0e70ae50d661ac83c6983b0fac60e486787b2219a089c24f022530761e9887494fb12a41a749d194fa1e92415c2b7057a20aa230c46109d627442fd485386c22b0c214885298371a043334b25964a1a22386c5a90e19217e18187a290a3217c54f8850983322844828185120d305e18387b4982b093c0e8822e96cf093c5b34c1394961ed240cc30710312986530846c9823113c23a4c0b82da07fa55bc18b175929f653e8ab697eb04043d04ab785762fd253ecc03156e29f259ac5d9166905f611a804d809a05f2602c43514cd2fc620b840f09d22fc253ec6e70f4926d622489b48d6f111453e438d8d6e0e341d84b1f8fc60d043f749df963e0eb2379c43313bd1b9e3d986e7180a1bcc38b8a6f18121eb2532c4490b062992602c6e70f5a300c3da82bb18121b1435f80b10b4e2d62601c2bb14761e8a4fac23f064d1b9e37382bb18091b9e5bc87b50f520aec51d86e7168e1e8a4f9c7a707961eaa373c2bb14761e8c37389f50632074409789f293eb0bc460146e785761b9a307c2f117110f064fa8537086610d41e084170c1d1b5e1e586d68ca31b046058650867f1a341c6833e981f18745d34c0d857616fa605c42908d13026222846897eb16e45fa4c0784760ca2373c7a70dce1eba602c5a9060e175c52c4c038f66160c2dc8c018b3e248a5ffc341088e0fea37dc6fb0d160c92426c5870b0621325fec4a9068d2fee2cc859109151bce18386f28d2f0d4434b4b4786322d1a5fcc16f04012fde061822e906f0adc41b4bf58596244a56cc5a915b12fce254849f07011896317862495432a8437849f58a6e27d423749b5820226d2275c49f09d51ab61c786ac914b27e452d88a497e3018c1c4459d890216725f7c2bb147512162408484838b087c0e24b17807a2c5a5f6c5a90bb60c2438642a3854600e601c8170946b014451a470982d207fa2afc55f0e112d960b48b64852f03dc14b827897d712ac0b84485890a14925f4c2630679011602280649653176435b8b288913120c244852497cf093419a46b788b61ada5f2c3cd08cd2f8e05c89f097c312bc0b84bdf8c9a2f763218abe97b717743004bd98b52206a5ebc53b0e09052615b814897ab0744118406780ce071a58ac50b0915019e58a806697a70c4c5a5435386a602ba364c3970d912ace1268336943b0adc50e4a5387be1d42522c44308d1214e53b84688b8b294c2e246e78b061b9a40dc10f1489206618188528cfb19f440c881a954329545504a1d8292101c50e4a57860e295c4fc8a5b15652b661838a3d085e296252bc2bb14ad28762238a1c95670c1c452cab3085e2b622e1c2bb0b8517c652985f08f032f441e687da899f1e0426788a497a30f2c1ef87f2979f264c4cb83a311912066181881887070e241c184a3069d1d66022802b00d11ad61f483e5079e1d62356c4470d6915762d4855c86db1ab41b646e7888e132c1a086e70b891ade09486b697370ab4154857704f9293e2d48307149d2aae2da82788293040455541478292051c208843708e12dde18287b490330c1440c4b75831a2e6a54dc58b15352b162258b74910321e444049b787b22dda15fc2f7057d13b617c89b6872f12e427640bd872e02f253ac42115891ba60a88a7486b7176c1828ab281670f1c1e2835b0165157e374855e956316a4558459b855a0aa42bb859a93af0c4c31149b78b2a17f24dac58b13ad22c617b833c915b26d44ba854d136d228e21d86008d93228c45886c91252065445646078612181c09ec40702792f3617d8261067926761e5899c9797146417e85fc9163228c4588931030a25325e4c2bb023902be0578397078513e6573852509f2183a5e3c2f103a205bc0ff4b1989b62c625a0c4210b622d02213c427085e29f2323c0370952191a508c5350a5e122a44ac043142105760ae8894978b110c525417582ea19b25e1c6270cd92f060948ad8976f06c45db4bbf8c52196a5dec22f098a15125ddc4c502f905ee0bd8014977312fc0be485d90ba0c24427468f892e1a3a5dbc4bf176b01240be4bb389e6073251ac10f14692ec62788504975f0ed44ea48118aa2090a33ec307060a20422e0c5c1011115d6319808882eb18740ba426b8aea19f41354bad80822e9a33ac67504892eae27a81cc9753010c5d3c4b702f1143e287848a973b0164313867684832e741204ba580420582045c023068a))) (q (q (ReplayFast.packedGroup 6 0xa745f04bb18a922ec263dc49700460d12366c5490d9920b641682bb105d31e652f8423058e0a842e54c77892606740b14c758082061402c466180e60614330457d8b1a15f2639c4a5036a13ba4f6c9ed0a892d8e0668c4316c60912638caf9116d31062f285e7152a310216ac99b05aa262a141c939050624d2233c3e508ce2b125a0c32d06622d02637c7b115ba1eb2479c2b70202161c47943f787ee1e32636c21112c5319e0ac891498bb0a0c47b4c53845625521fbc3f70baa26d2620ca6b0c29306e21a846e82d705ac0ff82010a42027a1fbc5dd0f6509ee1fb827a8abf14042af8ac481770c5c05d4b25860a2c941924a199432091253ec47d039909ae135866c902306844084031806229f25ffc493030e12d42694ba98aa609122d0c5c90b4118ee01f80cd00b1032e065863a90fb12dc5d48c1b0a5521ee1f683f110f91d3e43d83e907ca1d3a43dc74d07e221ea467c5831381233646788cd135e0e844d948cf919e26f41cf88d2919f0e741d188ce975b1a940ad466189ea2eb433081cc965f005c06a80588c77010c038863a820b03dc0824aa786ca2492236caa708d92b8e2c18bfe8ea303643a8492580522492526c13918cd0db6223836c92db125c620494d893228a24a5c5b118b91b9e2f786e68f0300bc629446588ca1e02415c2bb105524c62278a4c9253244c487819f12522edc4504929921e244c0c48906924f06e44974925893a2b8c26342df8932058a046c0210742032c04640fb85360b7c07d89fc8e0f2cbc4c3419b833625b43838189031e24c20cdc9251296064c0cd894c924b249c49281a1125125b60c0818712d91d6e1e6875a98d712645d14be582c611e40bb43c98a860f224fbc16913ed1a96227815508e90ede3528713076d04fe1ee813e8daf1b5c3518be49793026c1788bc893b3043c4ec4c6986022f9a56dc58315b505062ec8457071e050261dc09b1875319e232815895b717cc52a8ada89db148c2764951862a25425f2c6c117c931961898ab298c7054c4534c61941a2eca62fc42113b5301e2ed85290c1101b62d8806c966b0ae4603454d8a9a17d2378cb590b062cd43784b6585ee2d92613c1bb184d2bc60a68af0914710dc4514afb856e2bea583c10f160d2c5628a8b148c7713c431d4c5d8842172a629c1b7125d30c62798b8e95e30b045e64acf8326253a552c26709ce15ca37cc2bb0c891bde3458a8c8d3711bc2078ace88c3177423043b786a20f5429483b715e1191602984cb07de2a1c37b86f90d3619141b8496d830625b251cc5db1471182e210860a945728ac5d64141954a2b1209fc5290282028c09f4a3994721822515ca2b17452d360a788a6870310842728a5f0b9a105c1c04b0b81460f5c1a8810f16162a3a583c053160d0e061c08c53095a2d321b6c34107960d441b6429f8aee0a7a26ac5b309aa174260ec25718392546134814d0675252e4a88197129504260168108933b0d745fe899c96430b6414982768ccb010c0bb80a50c721992340c4a31619073e03a83b51862073a31dc54b096e0ed4053852b0d0218ea541c6bb0a55011e0238064835706ac54146a780622caa327ca2d05d50dc61b88a8e827b0c1c09e41418ca61c6432786a7014614a40a042d7883e0b5c5904c5b85f629321dec35107ae0ef254bc5830b522a5a62cc4510a461802239c15308e50cd6130814d06692f260b48b66970f0aec57b8bc89627150c5c38b1297cf0bdc5f34c57801e027a62ac15108e91ade2a1861286c30ac40808360860704a418186b684ab095419c45a382521ada240c4810972168c2e54c5388460e2201cc4af0071245e09885e906360b9a25ec4b709ea245a20ac65f076605dc23e8a30882710542068419082612f40df837709dd314624f852487930c740608617087210ec1e4841902952cb61618b2c8abb0f742ae4c4f8042313627980730122203e50681cc87eb0d04407427b87ea09ea625ca01012128d626682bd14692d764c8893b030625524ecc05113b22f02369ca210da514462888b5c988f06bc5dc49e989322e8217cc4210582113c17c84ed0b2a311c25d446793d2119a19ec24d06791bf659283268bff03041e2435b8dfa0d6a25dc5ff0b9a173c25d85e0989316a415d8a5894c30ac453046018bc60bd430045138a26122a623c597093e173253fc14514fe052a50fca1f146131162d88614869b128c1a64c4389e628c2620c39d06ce0d1214cc4a1053215dc2d04c3f80e630f627981ce9877146c1d7460f8616183a61cc00f001601a261bc00f0016019261ac54d176130ce2a58bb091f7009401488fa82cb126c148802502c92efe00e8bbf00b130c605386390cdd199e3338671122f05e400281cc8657245448b832b121d2cfe21d814a8a6f14dc54a8b3e985f0c5431148f191e20a2c143898891e323d414088f0985b06140ca894e985723a41438910939724ec47b828713150a7e14f89ca8ea3156c1b587509853275c3da4bbf977e131a1c3ca1502e212941c3483d8b5220f2613c02f184b12940b84c1d86220cea153c57704ed00e6153803897e300fc00b80c700b1101624784b506d615542694371880a0dc202ac05507c622e208bc405022e0dc249bc2b1153524be1528be08e2b065c5d04707925e24dc0c68926885f0c8415d883a885b09441dfca110ad5) (ReplayFast.packedGroup 6 0x169c45b860b00d5192e2de87328b2b04ec08d89150f5a054c3b3825712e216542dec47313411656397873317b21c82239c0d701a2036451e413b82361eb437585bd17a5046e09d811b18ce11cc33e8473089e2a4c5a9844f08c2268c2ca864b0f822fbc401464b8c961f0c26587b88c972fbc3d845958eea1ddc265876c88e7113c549876b0282113c23985950f22041c31fc10111ed11ce3e487d1107a1f4a0a0c31f10ba266a08dc13b02821eb454e8767089e2a4c3da87a3021e113c23981290bb6181c58783090e3e1e9c31f864b05f2014c33f811b0f192a760a08a818ece28be08787b50f462ab43d84819842e255227dc81910b9114611f871e8283275c09dc767145e1eb43d987af0f521e8c0878501134a1144225889d113e04a456281410e0227e45e0813b060202845408a9d086a10ec27d84a70b0626a254ec6130a861eaa540cb130fed17162c185c494ff1f0c53ccac516aa29b2228c5b10842114253ac9a517fa267a534c44b0be928be51787b30f52112c3da85f50e021d9c30387a2947b238463888ca945f1ebc3d985010f51288610b8b5c93c70794255896315ce01cc4d38089141a2eaa4eec5a90bae2b6a033c02b00cd24ae0c5892a853b074c14e8234936b26444cecb31133526661778914866b0c4419a498f847a1eba4c4c133145d04b6188815106710446088812d14fd228e45189e2817704c405d483d88c22e4228ec5a90c890e5628e843e815b146c1ca809b01591abe4dc8aeb138116fe35785be88631764218452b89962652208c4b70a5506be20881ae84cf099c41e496d891e2ec2416c321105910162a78bae832306442024935803631da2d7c3a318f515f62d7857c8703317c1c0492f803a25b238ac4930e2917261cd899c8533172414c408d80e20232332c0750cc91b3625986cc922f0f5c58346fb8df6303221fc31d0d610b96172843e8d633104358490d8bc224c20bec1d102f919f618f867d13350b9e1718b8505cd23c65348b2c827b0c5c060813d0785172e0c58954835f106c55e81af0b9522ae2eb89b4914710dc53c483f8b6616bc58a410d821a20fa379c21f03850b5e379822d05ad1bce3798a928e13092c384488d82620c5c5b44849841e258a1b9c05307da0dca277c4a309dd210e31c80a4907f04c418b8a7e907b13a42b945998b162232287c5210a1d14762cc851d157105f60be8bd49073266c1918990906b12a41c24637881e104431b431b86362772415c6150c26106c59f481595fe0c6c20d8aee86db00ac61c809e840b08041b682048cd710842d88c0508dd18de308843b0289073631b866b03991c161ec88148d5b0c7421085b10d591bd6125890c8daf108c2e546b78a462ae220cc2f108311ab660d86108bf71ab43254595889e2c742ee859514ea252c2fd82c3144519462a1870508722c6a2fec3e50f5d16f621a840f08dd162606089e48833093c20c458187de0edc34c85328a8304e40aa86e68a67014c37a440388062a02215c16916ca10ac100452f86261ada26fc51509be15ca289c00918ad051e0a883110182051a27cc44f15d1114645584f887630c4419b43ab962e267a1a6c57307560d341d843bb85822c0a1cac51b18762a442b9413588a20bec2918bda815b0eec10140978306066a042c097072a04d405680848a13142428944af891614845fc409d813a302a23fcabf080e2cf220cc09b178e143c435413d88322bba093c2f103a2245a092c0c10469048608783070bae2fac2c0858905621a0c342868714b228f44fc813d14aa190c2d68125024e19442fa8121158613c401f801908fd117e52c8687080e2b5a21fc309180d10c6218870b15450fd6226845e86b314cc1ac436d806a30920cec8b7127606744d140ef81de00ac0764369905620ea142c285131224d4146898e853b2eec117426986da09a441f82fb0a32081404c85fd11460da42f182e9106a2a9414e436d84d20bec41f83690a32081404c85fd10921b5c2b7836d17c214bc5fd436d84d20bec41f83690a32081442486d70bfa12bc06f85e118b610fc04c8c1f124e15bc264814d02a615fc04d83210a8e03140bf8169154a13a40d382a7020e210c47489d70a4e14ec41c854106da20f42de8a9d0dde0fd430387a091d331744c5484984d20bec41f83690a3217f41028099179a047c497428992460a444744285850a24e41448998908f191c1c2484594420ba2118ca110461210e4b0896f11be254c12484150ce5060e4228843176e060c4b7818112a5060e0c18ace908b24e4499819f031222a45db892a9087210c45a81931165210e0cc8b329083053460e483f907e0bec1348841077f14642fe85c90b1a164c1df4841907e047c17d85190bfa09a416685110b231644508856e907f0bec28c8269066e08942b746d7983e12e42b741cf89ea073a1b6c84110860db441f46ad88ae1ab22a0c849108e212c36b8844877703ac113856e850723c414188ea81ef03dc084427b84f61502147c3bb18fa0a3414788ea98fb23d414889388a8303ec21e434d806e0d3218cc5410b6e0c6259dcbe7160515ee171857b05cd2c0e2d883f70c2129be08f806a8e0716c41fb8b3a8d1311242eb82bb0b521c0a193c3270d12251e5378c08850b0a0414289468557041c08282aa905b0ae4416436f8d32190c581836e853b)) (q (ReplayFast.packedGroup 6 0x2e3c0f289628437008c1d185af1402024a10cc8cb12e2034c011893b032a131c5df865b000a15d2109c21511c107260118057039218c431689ff0766084c4d1849106ca0d12109c561040b07944d3896300e62eaa082c93b098e1c54082414180e6008c06b81c900c218b44d183b302822eac4d341c981ae015c0494141897206ec570411b800a2cba054c4f312c50256183899a8097012c1f28a5280c30d94030408b843a2382038c093140630ca030c39f0922022a02ec07300e20862025c75707d61d3200cc14100321fa404a821312e20174025806100c61e1405481fb1276065c082c181134602ce5db8954815326844d28573073a0d2c4cf406180ba0504025821312e2025400c88b700c202a432383fe81531e140fd81951275018645b805d0282012c4d0821312e2025400c87e90152269413385730ade0e743c2899f032a062c0cf803706f20dd449d895513220e1c0f18229052a0b8a025c05d0426025400c87e9028202a43ee810501ba00ac4d08bd106b20184595899f06ca268c24f856107160f1c059804b03d22c54139884480c326844d28573073a0182082c8b7012a00643ee89a101330dac1b389a300c31a044cf405d842625c400c87e9028202a43fe8099134215642ad83cf0aa604144d289a30fe6269c031805d00c2127c25c835315ce286c00a838b0a1a09cc2be4105916e02641ae80190ffa084c4b88095028202a41698559134a07a40fd89631276065400d821b01cf238406f8914813300643fe87e90fba0f844d0409580321fa40a080a911960254082806300ba01843c2809912e2039c3fe89a1073e267c1a589a30ae206345dd895481cf1e1411d87cf03a22d9c58c830b0c1e0a5419b4099820a05040748914812b232c08280190fd2268402bc3a1073e2694353899e8063159c4d1401980ae050423b80310032038c45b80e712e202a45498437083e137c04c8095069e0e0c4cf83ff070a0d541ab82cf023617b413682048063050402b847706ba00644d08547018a232c08280e1006223841f980710d5218bc04741058496232a02bc14100ae22dc0e7814100ae22dc52e899f1196008c0e44057820a25c40a08019134202a402b88cb0692267c1b387d9073a269408dc9a106ce00742a380c505a607a40fd89631276065410d8bbf11c2001402080df173e255423a89a7045204ba02bc0191342015c08d87d906d60d9c4d1899f09c20d1a082c14104b200660a0821312e20064082847700c6054c07189a1119600c43f587cb03af08ec3c141058032050408288cb039f038c48a4105842625c44d0811b05aa1fac4d2855b0aa6268c12b89a68033084c4b88141018a02a416988b705320d7420f8a9308ee2b5421a84371342075c06f809911c200fc0e88963025e0ba45b681cf020a19b44d388f70c4e08a400c85cb0c75075e4d088b712e2050406280a91196005c16a89a508a2278c0eb81fe88a31494628883485ab0e842ac87ea853322dc12588cb042625c44d08349133e0d9c3ef855b0aa615644d189a7134a095e24f84b909d613dc5a98524849722dc00b8141039303140e480a88427093c0a0405782361f6402b87828063084c1cf89a50062267a0a0c14104ad086e31d8bc316d9072616981d112c601cc0e48a0d0111086642488e0828309440a04213874226820a0c1410ffa1fa439583e91341081e470821512a9050e14c8990828302a4169814303be07d40f78963119624ec0398021040e22dc0a08435086e113c09782e9091200c41098219133e2554470849d0392010c33680070cb203cc0b3827f04f1081e0a181ef127607d446581df12c602a40a0812f0436084c16a41419526050c0fa88cb03de092c03588b7040e1e1c0a089a085ab269c3308954840f22dc49d819d030a127c0d589548287092c05482d3134a0b3c4b1814306ba0b5445b820703da24ec228812f0436084c50989a712aa19b40208185181d11465498142840f258c4d282d3040d0b561ae80a905a60b540158c37013d0b564b189a5040f232c1038073187a19b44ff85af0755050e1678963134a092c05482d3049a284c336866f0cb218cc0a142cf83a202a208dc11b134109f611388e0836726944b184f302fe06fc0d981a91346081c4aa8af9096a287c470419980e2031c044414182820354393414380d622dc0a1893b093231ac00d819902ce264413f82c6828707b450588cb133e01cc00b83a3012104860908a37155e2faa08dc3a1073e29d2054c11b01521eb40a1825104af25c44d084730e3d083601580448153046c3d680a90287053c48a40a9815225c448a81510f5e11443d240a98f5e24540a880a90286085410e899b039a184c62286b107ee092c0b782570efe0b3c5ae40a9922a0544470813904fa02a44cd81cd8f4a2ddc3d140a98436083410989a712c6255403a8043039a02a429487b4839b13d40e6427d863a274c41582110d62120c13e82d50f4510ce21b8435063a2c24308414187d20f84392413b936e21fc1f088848237046c09d876702821eb2129cbd7017214ec1e38433081a11ba0a0c1410cd605041e085390f4a095c12985710ade13a460187ed0fee17243f041418cfa05044094257905a0b3c4c8413b823604ec2ca87ad18c61d9c12b89710c9619fc2de87208cff318c184899d07021c7c3d3881b00a6) (ReplayFast.packedGroup 6 0x268432c861d076619e45d1847908f600d44d38299044e088c470817712a900d60698ba8806325c449d819507360ea44d0899f06ce249200cc005073625c44d2893b093222dc00d819505be19743108c35134e19541d9865f0062238401f8c430032258a018c93b12e222dc0ca801b05be195432f822b12aa007602081728033088c0b98954800b007401a81ef134200c41ae893b003a001401a81f51196008402e801903be0ba44b186310c5a196435d8037133e0d2c4d184931742061c4aa8217134e10141094037893a0e7c1334031803a001401a81f5119600643538057133e1f641f5836500621faa01ac037006a007401d835d059e0eaa01dc0351196268401d89a3006e00145058057133e0d943ec4035806a00da01dc03712e2001400e81e50696258c0fd899f11962684167835d0392050201bc971000a007449d89a1006e232c010803b133e0d2c35389a306ba156c38a8197058a196c32e89a70c661af45128bff049500ee49d802108e600141cf80930c621964082403792e22684239893b000a007457c88e1006e268c249855b032e00ec1ae81e912c601d412286770ce61b541d98a7d09a500ee4b889a11346156c002801d00321a9c4cf83650fb21f7c5a78464806f00144d0893b12e2007400c81cf00d1001600e800503de001445b801d003224ec4d0803b119600dc4d182d500dd00de45b89a10076232c06a800500ba00dc49d406f8ace127c0d581df009625544b18661134e0974511403b800a07d400e40378036170449a4005916e001401b88cb134200ec4b8821b075500ee505899f073e0d9c3ec4037800a00d60fd801c800b25c445b801d1276065400280c5006a0d744d080371196086408d899f0cb612a438a8ba1174a268c24d827f135227bc47b89cb051615dc2d08990806f22dc002803506ba24ec4b880371346065400d803b126900de4b8835d1276065400d8037133e00ec5d18161093626a44f788f713960a2c0a1403b8cb618a403d4037818a0d2201ac005018a22dc4b8893b032a268401a88cb01d600dc4d1836b0e2a046c32d4037919603144b8893b032a006401b87d902360f9433c8244806f007424f80c5032a006c00c83df07a60fac1b3878301261f9c3f5899f0c6218cc2858519016e135c273803b0cb219e429b87ef0ede1fb447b816504921fc42228a4e806b268445b80990f4d001645b89711276065400c80051196034c393871d006a0d744d0811b07ca196c396871509d2268a01ac0190e4e1c941ef89a0800b24ec4b888b7003a006401a89a108e61c9c1f2872d000a211a01ac971116e268423980990e4900764d0801d119626941d087a8803b269400c801d006e039401a4037803a269400c81dd03da258c49d803515f200ac0d9809f06da01f44d0803700de268c0c38819016501be4d0801906960ddc4cf83c3073a1f9c1ed8726806f1c741f38782806b07b405489a0803b00740e7801d15f200ac4b889a50032027c03e89a108e61564393872d079a1bfc394401d92e2269445b803703c600d44b1806f1342156400e89a303462d8c073401d934a25c445b803703c6258c01a806f094a00740bf818b033e30944aa899104fe0a9414a82a31352262c47b80f5014e23841358c42814f08ac053401d934a25c445b803703c6258c01a806f134215640628b6311c2029c115895500820074122835d0cee19cc31383b300b2000c5d940a7934a25c44d08559003215bc3f583cd01721fd2037c019013e01bc03b88e1019a00fc62187270cde18e405383cd134100de45b8971134a24ec00d819518d6196c3498629006e25c40c8835d00f718ec0734037916e26944b8893b032a31ac32d8693040201ec04f8037133e24bc4d040b38926268447089a70a9e0ed427a89d50dca1b54059817f186d02ce259887d09a625541ae81a9187101a60f489630056227444f834b133e01a44d3856100960ddc1bf80b302fe064c1cb89910b8e0d52059c04b06ba0d2c4cf892507ca0d4a034c55300d20d741a9818101650d56023841c86a7131c492865707ce19d2034c02b069e05fc0c08069009225521a7c4c70caa197c1d984bd1466255447081b10ad90d260ca8bbf007e039a002c35d032a006c2a38561134e07a44b18b9f048a00145ce404b80960d1e1f3887a803b282c04c899f003a2e5c49742078eb61d5a0cec4b509a61af4333419192e226944d08099125e18ec4cf88e10d0224544d1857301be1d42054c93b0692267c01b80a9033a1a041bc8375070502a624c88b7003631ac32d865d0c52188435e80a9040e128c4d1836b0aaa0644269895509660d1a103c8b7161a0d7402c803f0082081a054c3e707e207740548504869324ec24c88b706ce0e7449789250d26061436f895518660d1e10b89a685d302241f380908237005c3198629023602220ccc0170332189431d42d5919622dc1ae82d501aa268216ac8cb00ba24ec00b80890c6218b431383b305aa238410a8c7512a90b560ef89631276232c5f88a33030a0b5200fc07309e623dc282801f14090b5640c89a6859f25c446589a104770e7c06b802304e6024c23d862d076608ea14ccb8f12c509ce01180d7073e2cdc04942678046312c1a242578082092e62988e084370d7445b80d30436269401189a1073e024c318862d13fe0ecc1a2847b0477)))) (q (q (q (ReplayFast.packedGroup 6 0x267c4d181bf06fa288a00bc93b006200640038005073600d44aa89a1008a258c00b88cb006e18c430e801c802f010400d839b0752267c24e8367068a1a543158059019e022a003c031003200141cd89a5000e268c247803b119600e400b817f042e25540c7899113420ebc2aa84b103b60a8c00f8962802f006401889a5000e005c4d14039800e268c0188019127600e40c388188073001400c8031134a001c4d1803b0072232a01dc03b03da24ea01dc21712aa061c00bc21712aa12d4108896309e6287c0454007934a00c400c80050aca12e401a8955000e232c0248c7300860064018821112c601cc002839b002e00ea024c005003200c401a8955000e232c4d2839b127601146278962808b00641088030808722dc1be83ae80730e6c4f4865b0c6600dc6364007897215944d281ed127608444b184f3008a05fc0c288b7043a23840218075146219b40038039133d001e0148006808b07b449d821112c612e42b2821d11c2105432a8c6b098e22dc4cf81bf00730df427740358062085c00c4031803200c40f780351275001e32c849d000e059c07980ff04fe042447b40358062269c00c8005073607d40ef88cb12c6017427a880f006d00c64d389a5003200141cd8035134625b436c83b30062076c4b18bab00e607b44654031934e00141cd896d0db20ecc32f8019127600c44b18a3311c208544aa8187097900de0108a26806300141cd896d0dba196449d8019006225540c389e903ba232a01ac9a5134e0064002839b006a07b40da88cb006e22dc0ed896300e62eac33786330122023c01180c5133e0df40354037803207b446580050736005c0ed8044806b26944d38019000a0e6c49d8035116e00dc4658021007201166268962807731840484039800a00644d389a5006a22dc01b88cb0416255410788e10196268201bc1bf127612641cd803712c600e424c856d06ba0df44d0899f186600a43488344806f24ec24c84f10736083c10588e112aa12dc4d0854b18660ed454186d8806b24ec24c89a70032001401b8963006a12641cd82150073238451986710c4230cc4d04037893200c401ac955030a28aa018c20b003325c44d080391346156c01b8031006a0064002839b03f6232c06b81e512c601cc04786330cf209140bf818d12aa01245dd4039806e00c44d08035003225c40dd81fb1446232c1ae837d0476267a01bc93b12e200e44d18197134200d4002839b006d00e649d8971000a006401a8031007225540c089a1073600ec4b180451196008406b80930c6218b432c83b302c611ec5c7404592e200e44aa818107360ea4015899f098e249432a835d082a238406e8b008073158425c849f09ee06c4511822b007100ee01889a1006a25c4002839b03d2232c01080d7012618c432c861d044e2384111895503022f92018c9a112e2269c01a8005073600c401d803103ca00d201dc96303f613d44658b8f01ae01cc01d866e8063268401a8971000a0e6c49d80311346065c01bc07b11960ea4553899e806324ec4d08971134e154c01a8019000a0e6c0188955030200dc46583a903d2267c4b1892506ba0d3a01bc02101ae2864049403592e200141cd89a500fa268c2ab848f134200d446580d7008a269c01b8955031a12d45ba806e808b123c4b680710dbe000c01dc633011d00d64d089a500fa268c24789710aae00141cd8035006e25540c684b500ae01ba01bc03b134900d64d289a709e201f42b989a112e2268c2ab8019006e00141cd803512da037436c86210d7619ec0228955031a104436683d70489011601781a5008902560648b7480fb01f400c800515220eba03ec019006e06ec2528971176e255403e818913221e0415189a911ee2a441fc899e80fb26944b88019006e268401781bb000a026c5db89550736015c02288e080f7035c01086490e2901be470822712c601a6279803d8216199a01bc9a512e226842ac8005127612641cd803712aa060401e89a700ae2384113896309e6141436c86dd076619645d9800305bd015e2ac80d1112a091450b8b98807b060424c8c330db21b7432f8659174e000416f4037934a25c44d0855912761264002839b006e00ee115822311c2258c27989fb188500de4d28971134215642b780350442080201ac9a71342001447083c5076a1fd2018cbb7003300c400c88b712e200141cd89a101b207ec4658017012618c43168627076600d401b89a303460dac597819904ad00de0028019006225c445b81fb1196005c1cd89a101b2024c318861d0c5a0ecc01a803712c62e3c23e803b12aa01040c581788077158425c84f7095608ac0d38a230073279c11489ec806f00c40f28018806b08144654031803222dc4b880050736269401888cb002e034c04986310c6a187431083af007a00d44658017000a0e6c06980930c6a188431686310c3a0ecc6188963134215645cc822312aa062c0bb827c806b26844d28971134e30cc55b896d092a25544d189a9034e249c01c8991023223da018c971116e268406c89a50ab20064002809b03c61cb44b1856f0ae600c4470803f188601d45b1866f0766062c31c86730a72255405282470e6608a404a4031803222dc4b8822b12aa062c38e81b9045a25c441c83370e45006645b8971000a0e6c49d801b032a006401888cb01a6024c318862d0c66) (ReplayFast.packedGroup 6 0x11e17b801a806316a4010801b0642111c17b859f0062175c02385830be62774380870b14b61a345798ae307f612cc1a18c010666261c2a881a109a61af433d8810806305243cf4021802e1ea200dc7a50f62023c00d885b0036005c01082f100de1f5a010c01b05ea1f5200dc2f50215005e02e8049003601644ed840f16f2053c57280650a46026c1d7803114121adc2568021002e024403340218136148c36d824f0042080a033c7c70ef61d643d0406598b2006a024c2fd0035005e5bc814f02a61dac087845b15ca1f243db84fb0fae2f042d485db0c9a194c204871906a2183400b87cc803701644ed842116f2053c0a9804900ca20243ce87d300361dda032c05916f2054c02482ff13b61084207814f00ce02c4224858300ca043c57d87a10d121e42033c59f020e0b2c0654049809201764ed84210f61005e2938016809301644ed840d08162de40a7844d15ca019c056805d0b060164057809b15ca022c4ed8421089a036402487af0f7a1ee41ea84cb0d5d036602c8b7901a3053c3b340af80ce03444ed406780ba01645bc814f02a6019403387a480cb1dac032877a80bb276c210805d101102b600b8393015e14fc4f280df15920eb44ef84a9001a0bc4539813707e9017602c8b7902a6053c4ed805d0ef2103c05880a38faa2fbc3e2408b84ca30ec50480ac80bb01743d2407d8b6210844a582a10ba101ee1828a3880b3317c2268ae500f601f44ed8475081e054417d8b4305ee01643bb88090f3a1f84397810f00a6190202cc07d00f6113423a80170a4e0bdc17d859f020e0cc4479879f0f42175c02c8af280fb1ec403d82fb00fa01ec04580d90e3e1eac374876706a20f5c22b810f01462c2c48b83b90b76102206cc07b00fa022c2268ae502320364396872916f61ccc265835107aa16a41db8af50d7e1a6438b8a87022e186a06ccc5501ce1fd43b887fb0da216a43de864505da0362073c11b01ce1dd41768b0b056e1e6a08dc4cb0b02245c3bd408b95ca1f7c3f187db02361f94374876d021e11242c18afb0115046e2d48af50e261afc588808b85ee1e4a03ec07b089a2b945bc89db02a20ccc196840f00fa022c30886150872179429885090699022e17d833301161c6c39887290e66043c224858306a21162045c2fb01161fe43b887fb11561b443cb82ed0f79022e17d833107ae022c2cf8107119e032a045c2ed0f6a2df43b3881b0f4501f617d81510fc61db42248583021e2bec3c982ed0f721b445e987e480f7113403e807b13b611d45d6840d0b1101ee3d2807b0d4a01f203dc71f024201f4572807b02761ec404585a70df21eba03dcae50fbe1f8415d8a8d0d0e1afc321807b0f260bcc42885dd0729022e29682bb0116048c1f78581023504ee62c807c82470aec3fa851d0ff5048603e844d15ca145c0908393159207c41a641218f4a1ec438f807d16f22eb44ed840f0a5a048457282bb10a2048c0e683248247014c15d85170d061a1c52d86bf0c862a3c091840715ee170c2bf83f909922aec1b785690baa0f5c29386050ff5048628b844d0c01034620780b080fb1e94090807d0a86005a03ec7b100fa04ec57287b302821cb4390872509960aec2ec80d082830aec0a080530f5e0fbc54686450996100c343414195ca1e9a03ec7b1024204ec3d985410e3e1ecc0a0807d0ee90506572881506362bfc05085270b4e0aec2c18b590b7e1bbc11f86a30fea0ef43ef413b82422de44ed8b2702a9048608587a482371f9440587330ff6201c29982bb0dee1a7208cc805101220343f187310b021fe2085c7b30f6a1a243d84109977a08d2082c2bb14ca1bc43858407167103fe22f832481eb1e8c53c87a8814f029c3dd4015853a0052024c5d90892012407a84ff071a1c0207ac5d90892160c0248b29067e1c2a079c8371075039e403877517b21f0206cc2b70f2d03462e28048819f01cc63040cb91e61e7a064c3090f4502de1728b0e81530bc415d87670152217c192407d8642150438d823f06420aec0aa854106521a84343876d0d32190c03e40b381521ec415d8a8d0e3d02a63d1868514aa2b143d440998f1a02643b340a58642073438f89f50d0a02943d44099860e0262053c50114d102962808a5514d10266090842906c1024e4e887b081230aec54f8a570ed1023e3da82bb153e1e8a045c807153e1f0203ec2bb00f901ee2c3807a80fb132c02983ef06e101ee0808b8680df16a43c8806f0f9501c62eb85a915422a2a037c5851622112c5b840678576160c5be8c170df501962eb80571891017615d880d0ef2043c56c40598e22012202bc3070ecd01262248b56808f11242c18ab0808b0f943a24043840e1d8a020c881110622241e5888a807716c436b403990f204ea003c02d000d00de33485ae806b0d745804031886a180a014c3ef0e9d008611286b0803f12d4268401d890e120200dc10f126d006603381c6802f169420689da8007023c0018092800f0d7c03240058032001c0f780310032001c2b180050736227444f893b002e05fc510801b116e085c4aa81871346127c2098a23072e0d741bf837d0b8e267c20e8045005212741a289630d2a18d400e80371195007601580e5008d006e49d81851031005e49d800700620064002839b002e22dc022896303ea232c01080370c6219640b184c70926)) (q (ReplayFast.packedGroup 6 0xbbc18581d1025e00c457482ef06160744171824d0062047c08b8123024e09b4137829503fe08040278077015a04a404e80b3018504a611586c8813b07440be8bd5090a02740bd4127971a048e177830b03a204bc3878030818701dc28d85150a2608c40618bb9169d013e11a804f0a2a2842027c235045e131427b804f177615144f28512822f0c2c17781d1049a00c408f86e90bd2291c18c852f15fa184c09482cd0b6a14f4535811702462f1a089c0db1152060445740db916630b4499403180621eb2050c24d03a20bbc15782950402112427f81128063049c1868131023e0bbc01882c103a209345c1857b001a274c58c80a10182021c3d98c090d9618f438f87ab07b6036c028877c824f049c3d641138b52175c08941278f6600c416082af0ece1e340878a9a80631ecc01880df855e037a089c5830be22d6206fc4450f6211a45be80de80630bbc2f4888d061e2bf42da85b70b4e105c20785e90c260bbc0948127148e047c0e8824d0a8614f453582e7178e05bc08b8123022613fc5f9877700621fb2094c00f00161b4a093c2ef0bd22234177830f148e17a408f82af16920744126831916d60b8c099861315fa14bc19c811b0a7a169c2da8aab13da0a5c14a8117178e055c10080e30c8e0e5c22880391172049c38389b9138220c40d18832824f11042678b6e8247144c5dd8bf682430f641f8872882370bbc0e88b6b13120b8a08cc3f1104903ce18580f2822f0174257404587e20112085c3db10e904165c5891081ff085460c40f58a9225e2079c2ef156503be05a83170469036617d80d881cf02ac28c85911795037e51f8b5881b30c440a6825481a30eec59d40cb80ba2e6a020c42f01e500e601c80408053031401440b3802e04b2058c05d0e11027602e809c815f005c5f440ad81ba0832055c05d0a2102a600b8930814b017415440a380ba0bfa04cc05d0855024e02e89f68123005c486408f853609ea045c5b3158d014e029859a80fb005c4b8403380ba05b4156803303fd01be07780aa80cf0ce402ec2fd00a71ecc00b87ad05e21e8c02e80530f690176222806700ba0d6c3d840678bb2111403385470b7201f402e8305164a290403782af0bea125415c8c0915121b0436285a70b5616b452d86990c86297c30484f10e3e1e9c35c837280fb176422280670a8e031402e8305164a2904193806f0bea125415c8c0915121b042d585ad14b6182427882450d9e19da010c33b06020082037c9470e15019e00c80670f6501b6060875e80cf019c17887a280cf1ebc02e80530f6a1764182844518121bf423586c314b629542a6860880cb0b0c2cb84e280a7006402e80530f660bc43d183030ecd014e02e806500a61ecc03680170642057c2d883c9088a1c7c43087af0d8e08fc15c86f50ef9019617887a300ba014c3d980b5063a16c41e489d300da093c2ec85b10f5e1eac23383d9181211b43d486cb09fe026c3458b350efa0b0c0b4820303a6075402d81c3114a088c2f2861680a7014c3d8405d85ee1e92029c05d00a61eca02ec0190f6630243618a5514ca049c3d1405385ee014c00c876700b32934373405385ee014c178884f18121b0c52a8a6480af0fb41f3886480a70bdc023c01710b10086489832b1252068448e40198f5a005e00c801713ae005c01080190e06167c0838a3b0f1a23cc3d84017802e2d4c3d28021002e113c54980470032118416580490f5e1e9c29587b0808f005c227869b0031005e00c8021002e0bfc56f87b0802f008400b87a9143a1e32010c021114e0bdc010809300a5008617e80208063116c3fb87e1088e043c1a080308043014c0108019002e011c02c815300ae01943d987a50ca203d43e087f50bb20172032c01915be015e023805902a60bc43d2805300ae04e4010801700ca02a43d7406594fe200a02bc0a31011011e00c805900ae1084023807c80af019400c8021002e0f045a3853904b215c42b784c909fe019c3d887a700ae1c2c3468ae280cf1fe43f18b1f088e0e3c1e5869680cb2a4c21a80190a720964533856f09be142c54a405985ee014c09c815480a7014c3b38019063a10cc31b847080a7034417e801900a601640328b410ed5016600c805300fa132421082f1004201943bc87690e36011c3ba83e900b10196356801880b308fc2af405380a6016417b876a80b3006437487a480a71ecc17887670f62005c02984350166006456587ae80af29943d140538e3e2a4c3d187a700a60412023ca4909ba0a841498a7080371bac21a8a9280331ed400c82fb00b20bdc00cc01b16a61ed400c87a480630e3c1a883cb0d661a7c1d240198032019c03280170f661ebc07a8766803301940338019002e1ea417f831f00ae00c402389ab04a627ca033c06505e202643d9406580362d3400cc01b16a6006202eca6d025217ea00cc7b50f4a006402cc78d11561eca024c2b10f19006617880310092006438f404985e2005c3d980a50f5d006600d8421008e07343d3805301fe0abc15c84d50efa05a4273860b04be23c40ea8019107e080a023c01b0702139415782c3039a31e42d38a588063175c2ed87c4803701242f780310036202c023879d020e167c2c58101160a1aac4fc82ef0f86239c0a88b0f0eed012600d803105f6218a018c01b05f600c4023859f101a160c0838bf51205) (ReplayFast.packedGroup 6 0x30bc3b2406780a601bc019806700ca01dc18087c7178227e43608a45101613b43f8407785f601da033c06f00aa00cc03383010f1e2f044fc86c1148a1e8409a879480cf188c3d0405380ce01bc01982fb0012006c19a87b500a61d9a033c06f0066188c1808c2f139e1b044fc876717821e8a032c9d70065017e3c6805584fe00cc08382fb0c7d014e064842680671ecc019805d0f1a1094019805305de22ac3e3405380660174381803305de005c0278033009b01743c640338012006c19a803280971f041f287ba8067012c004803302a61eb2025c04b00de013402987c50ef220345e287ee80a7014c60486c314aa1b0402a8607014e1f0202acc090d8629543f88807158a1f1a029c76900a61dd2025c04b001200cc0a980550ffa1ffc3b9805f0f7e17640268801161e0c2405b86530fe61c6422a4055809a0154025805f8012098404d8bc9061602144358b67171205b4137826d013a017c60a84c50831012e004803302a601bc025804d00de0152014c0ab00520194064876880cb02ac3e3405388ce1dba028c3010041012e3ff87bf084a1e62014c7b300431d9c2d187a2801b00a402540098042014c00482f900c90026010805305f6006c126833706220c0403780510b1a164c153806508ba113c210810700ce024c2d9807d0142174403584bf1052025c5f08009001a0454045888f1132067c44d40518042014c17d801b049a0cdc18880510b9a2d440ab844f084212ea049c5e11531014e028805300ca05443b3406580420bec00d8065049a0ec2032c15700a1014e010806f13ae28ba028c01b00420bec19e4029868e00a444183e3111100ce00d833c805b21342cc884a80431ecc01080a900de014400b825b00360cdc029842100ca02840498b93172a00cc0528aed005a0e0457280991392149427e80b0814b163c0b4801704b6006c0e1821f0162080428789c88127006c21080a100ca096c00b8169014a032c1388013001a122c0ea80b10402143c04f40538042096c028801700360cdc18080a911620544037805301fa00cc2bf84490f460ff435589f917821d9a019c169055600cc01686f280a705a406580530126004c00681c502d502a600d806f0152014421080ad0042096c00b81070f1a0cdc1808066815b09dc15385790b9d02a63c680510036005c4c882b70f61028626d8a8480cf23a44da405180a2008418882bf00de1e3421287a280a3014403787ad00ab019c3b3405180de0084189805102ae02cc0504051857e2c0a010c77d00aa005c010833305de017400d80a90e3e01443d187b30f5a1764521878d0afe0ad42e688b5184e060a054c055002e0bbc02e80a18f461ecc3d6878d15ba1ec203ec5b30846136203bc01b156501be00d80f280ab0134010801b00de054412687b50e3e1d9c03b8b450f4601f43d88c5f07021ea403580550f4d01de38f80510f5e028419b88b3060201ac09f82d70f5501be126801b00420ec40ab40678f6a02b422287b2809b006c6324021803601dc3be804d0f5a006c01087b30f6a111400d80a113321e8c525876706220934033890b056a1e32026c0a9133201343d6801b0f461ec43d987b516fa0af41b18aa918d21e32026c01b00de0c540268263067501363d887ad0f5e1c7c15e804c80df006c037802184c60082059c01b06262f9a037c71f0f5e1ec43d68b7f00dd02b652587a281530c4c0684077802e0cf2026c9cd009a1b142038bdc80df2afc53b89cc80630f9c08c401b823e006c0188153114e1ec400d803102a60abc6088153002e098419c830100de1ecc54b87b480df054c00b8a508063006c03b8269015202b4160826100620abc3be87a30f6a1ebc3d885db099a2fb43868767060202d40a6806e815b1eb4054801b00ee1ed406c878d00621e8c15787670186040442940a993ae01da048c14d04c202a203bc07700ba001203bc077012102ae3b38445182502a61888066812300c43d1401b8036047c3be404f8f4631bc3d9401b8036037c05680b304c614640548ad101562f2c2ef8a6f054a024421684bf009d02ce00d80df015a0b0401889d701ce1c7c05987b1055e036c3d780a10ece13342ae81470f5502ce05f824d0165039e614801a81bf02b400d80df04c6039a06fc2c1055e275c38f87b10f5a1ebc5be804c815b037c00d80ad05f6098c1df40df849a041c3c681010e3e1ebc11e88ee809b133456689cc803709340268031003602cc00b82af01be0cbc3d187b50186266a06fc01706720c0438f87a313b21d9a00dc01b05821c0a00dc24d0035036e587810f17bd006e0268031003602cc540407d8ece2f643da401b809a01f4056801700361bac29c8bd314de179c2f2840f0b6e2a5458a89db02de15ac104804f0a26311a03ec04d014201f2061c3090ecd02fe3e187210f8e1f043b485a9146902b60bf82cc8143263c38f404d849a1eb43d9803101420b0406f8031014201343d980a105821ec4222871f0f5e273453b847e809b0c4c02e817f0dd60ce45a5843b0bca055c20d85b7029610fc05f804d162a05bc0278a7b041102863d180778f6610943c64031861600c403b85e3023501de185803105de228a027c11301b630b4495404b80961d02018c2ef00620c2c0e8812f15d2047c0278789024620bc08f8117009e049c0e882ef06160b8c050878a809f))) (q (q (ReplayFast.packedGroup 6 0x57a007c019001200b428a800b0032079c0f98009002e028c09882eb0bd62844077815e8017006402e80170012028c18b800b091200a2005c00903e6079c00c803b01460b84098805d03b2118c00b800b08a610f2005c3170082142c0048399001e002c009807f145a02ec1178015035e0b2a020c53b024900ee00c8067009900c600480a28033147c21f82f5003200740268009039a29843d24029822209e200ec017008a00c43f48041006200ec0288029003a005c004851b0f5e0fbc1ee8047010a308440f4047802e17fc3f94041806200a402c4031808a00c402083f107b6011c28d87f4808f0f6c3f34041808a00a4393803100520484014851b0e5900c6014801d03ce07cc00b8009006227840608235078a0c5c0068519014500c6022803b00a200a400e804101323084018873680830104022c03b00a200a400e8045008e0f9c02589e10e35012e02383cd07ce00a4394404780520164022803b00a2005c1f483d10f5e1fcc5698772808b00a400b8045008e0f8c3ee40478052005c395804587ce0f7c392403b80760024014804700120f9c39f403b8012005c00e80290072146c437874500ae0f6c4368ad3008100e601d803900bd00ee01d874907d21eba01dc3e707ca1d2a01cc03900763084022887080770244085874a80731ebc4378c21012100a600b800900521f3c014803900a600740f381f30012014402540398052007400b8009073600e402880550f5e0f3c1f0803b016a1fcc4f887dc8077005c01d8be3103d015601c8051005200740f381f300121464025c017014603bc3b94039805200240234029807200a43d7403983e6079c00e80090072028c07781fd002e01041e6804b017201c2025c7cd00a21dc2020c51b00121dbc02888548053002401c801d03fa07cc026805d002e019c0208c230052012c05a801700aa03844908553121d012e00480968083013401c854700ce0024051801d03fa07cc0368485017203ac03b81ad176900e600e852300de0f941f5806d017227c43ec401d83fa07cc00485270072007429d80410126016c17a852300de0fc439380b901d60fac02587d90f961fc403d806303ad016e0498041003a14ec0f381fd03e6017402680170012028c3d7806707e20fac04d80b901da03ac0ac8317017a274c02d82c681370024392809b0e360144391409b96b61c9a04cc09907e20fb441040998e6a0fac39e40938082002400e8053002e028c3f487cf0726014409e877280a7005c29187e88083006400e853b0bf9007601c801d008201bc00b87af0a6a1eb428a800901460e2c0f387ab079a0f4c1ed87cb01460174026801700a21fbc3f887d90e4e1dbc029831702621fb4088864f164501be28c87ae80830104036c3e507b21f9a020c0170fd20f3c3f9401d8a361ebc01c84f70a361514291800903fa07cc026805d003a08b402080eb00da024c04d406d802e00a2020c06f005b0c5c051401d807213dc28d801703ce07cc0848041005213dc28d85450982148c02e801d001201bc00b80910a4607f40f9804d00ba1674036802d11aa261c06b872a80db0fc41ec806d0eba014c3b0406f802e0244028808507e20f6439c40418a36079c01c84f703e604242a284c5098612e400b852300120e6c0fc81fd00ba02d403780930132010402ac15901e101061ae800900c60dec16880410336015204cc05d009a026c1c4409389820076211801c8123024443983dd0e9102461f883d90e8d021604883dd010900ee04583cf012100e629c854309ee013402e801700120264290851f094e127c0498039008600ec04dc06305a2019a04cc5390a86002404c87af002e21641ec88568133150c29c843f002e01443d78705102d025e0758063058d01be00b806f00a21ebc00b809701220f5440f409787d60f6440e40938a42147c22880388123005c413805110e5022e00b882300a221ba042c0170e7601443a4407d809e0132028c0510eb2013202cc0170e5501463d1801900b2013415880510f690166042832100b201f418085e9156a1ec2042c2f50f6501f6026810f05622d7a03bc23305b608da024c0490f4900ce24b8a28805300a43f983d50fb900a61f583d90fb5008601980210aae00a2038c15901d901be433886910e60f5443b406780ca07e402e828f0506129c5b9406580ba041a02fc74316c21d2202ac939124a264a00dc91300362412016c05d002e00b2021c05f00aa010c1e883db1111010e021805f8d6a017c1ec83dd0ea9017e35a875307e2221202ac88b040e0f9c4434053888a01c2028c4011581013e6158904804308e40108028803f063c00f4033806625d44be854b12fd00ce01985550a9e260a019c0f512ed00a645685530ab2270a010c5510ab626ea00dc28d1245002601480210012024400d8009006609a43d9401b801201bc010805d04c2006c028833680430084014c0530f5900863c68009006609a43d9802100360024019826900de21040144021801200cc00d804f16060c044a8806f0041013e004803304d201bc02780538066002400d8153015d00ce02980330f5a13e4004405380be00cc004805500a62bc43b3405380aa014c01982fb0012006c19a877680ab015402f805300de00cc3d884ed0f46292c22187a880ab014c02a80330012019c03b80650ef62bc440540778f42) (ReplayFast.packedGroup 6 0xc141828f00160004025805d0042258444d8939132e23d42798025003a27f401880110bee007c0bf8a7a803b002c0018997000207c44b780151272012c4b0800905a60b64038801d1426265433681970dc500860058015009a00844a2828b12010086026801500060a0c00081f10012012c010892d1266008c05182d305b224f40388323003a284c4a183b30342174a011c01511d600040f88897009624b40268003051e0a0c005802b0bde0bd42fc85f7011e014c04f839b074e24fc013849700661b6436e83b313fe310c1a2803511b5008600a804d00060a3c00081f100960a2c47788ed1126064c2798021006217dc00f4021800207c4026828b11de064c02588ed002a000c141800905a60b6447c80710646007450988ff0766174a00fc499009a00540018283051e002c00081f1005617bc17a85f9011e014c04f839b074e141c47d803a8033118c02a401583ee000600480030002012c026805d1122230c464801503d600bc61388c511a2002c469805f003223040d28be10b9a0da200cc48f09e6068425a81750cce01a45d981cb0c421af41c8812b0a06007c2258430802b000400188c9009a017445f828b050222ec07b88c6800700240268003003201940fb801501c6013a00ac0150aee2c84001801901c6039406e80c500ba01c448d88d9121e0b440d681c1120e24742ad8b748033005402e8019003715dc590807105950066001804503ee019403e4015802a01140268065000607dc0074015800607dc03280e30029000e00480028027012c009400d80ba28ea003c0e30089000e02e82c7009606f40db80128003012c04380010006002c101801b037a01b4003804b010e002c0008203003606f400680090006013402e801702b6013c2bb8b2100e20b22003c04b010e002c0008203003606f4001805d000e006c00680170012000c0af8019000201f200dc00900060004026801b008a00b200dc0090006005c0af800d0002013414f89ea801b012c043800b0002080c004800d00ba006c0de806305a1006e004800300020134022801a801b000c0008087009601740058203037e0034035821d06ba0df4010800700450086005804b0041008e005804b009a040447588ed1202235c067808c801b012c043800b0002080c128800d0096021c0058001040606fc004800300d60d741be83af119a008c010c02112cd008e00b80390086014406088250e6e0fc4045402180e626f44d780371765003602580870016000410181bf0006005c128806b06ba0df400689bd137e26bc2d789ff12ce19b451988e28007002c00180010096010448f40138016080a001c0010096021c27f824f04050006043805d03d600bc613800b000205c45f08a15091a004c0398021018a00a42798023119a000a014c0c500e627144d980611379008e026898712e6162c01140218012011400981eb00ba309c017800b000228540b8848d0051000e279800b000618d431085050042016a014c90f123e247448c84f30aae1b82010c04d09e6155c33189c6802701740008a1503d6309c025895f12d225940148966800307ac005805d184e012c0d2800112d225ac4af89490aae025446e890901c2004a000c1eb010e06dc02c81a502fe002c02e8c27000200844c0894f130a12d4279806f091e011c01e402183d6000402e8c271302002c4c2855512f500060f58087036e01640bf805d184e002c03b80790042000403d85570ab626f203dc00b001201cc4e284f304820314022891c8003002c0398051064608fc03d89c5186219b4337861d0c6605cc000808880f7155c25a89ad0cca08b447240798016017461381eb0ae61eba03bc00b00e607ac04381b700b2069402e8c2712b625742ab848f09e601bc30c804789e60e6c1d08a0b06ba26e44ac804712f501be02e8c27009a05fc0d2868f12e626c44ab848f186219b41d986d50ce6007c159824280b3012c02e896f12c2002c1018997184e26542ab8059142a1a3c4c94059932e123c2ab84f302fe06944a984b5008e01a41ae839b14162f3a025c05900de017403b804b03c2002402686ed0596041c141407780120122037c05d020e01dc025c05905ea0784004805d054e012c165806e80ef002400b815903c201f2038c05d16060122037c04d00ba0a1414782dd04e9012e004805d00922c0c1fb804a80c70174031406d80ba001a024c06700da1e9402482af002e1eb400b89cf14c61b140e68643021a0472024c05d020e01b402488f480db04040264067809a017400b8159020e2e02031c2c70b99017e469855711a1016e4d98557136101660e880308077187c36e400d875e003200ec065009a0a3c00e84a100ba00ec507405380f2014c101405785621e92011c023092e0e8c503405588ba0572029c0810105012e1128b1a807f310c066803f108619ba006c04313e20032023c18d0339011600b815e808303a4071820280770bd4153402d820a244a014c365092209ca00ec2830099006607c857701f62c840a2400b80ba041c00585210a4600740fc805d009a250447e8291050e27045b9898c8017002c00e80091236005c0ac4015809a003e14489048017007448d801903ce07cc004800b001e121400a802900ba01340518067062e0bac577822f07160b1c16584a7035d00a609880a2802b02d4009c0170012)) (q (ReplayFast.packedGroup 3 0x1e00480668007002402280030002012c45e89091142001c169871f018e034c46c890f001e2414005891f187e19b432c80ff13d1003e00188bd0002003c45040078062000c45e80011142001c46c80c70e3d001e2f780011142000c45e8007001f07ac48780d30e3d001e005891f000222840258909000622f40098905000e2484007839b129a1b7432c89e904563062007c0011142000c45e891b01aa0e8439340078cc2085448340038012005c0af806503ee013402e800f13d6006c0274001809a01740018009000200540088007020600b2008c0150002000c026801101c627aa008c01100120062008c04d002a) (ReplayFast.packedGroup 1 0x2800700120004038831d00910006004804d00ae001c09c800b00060004025800d132e22d44b0824f016a25bc46f8075007d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16791 : (runProg 6 (evenMask 217) (s16791,get4 s16791 0) p16791).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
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
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h22 h27 h30 h64 h76 h78 h87 h91 h104 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4141 u14 14) u27 27) u78 78) u91 91)
  have u81 := (R (R (R (R Z4142 u14 14) u27 27) u78 78) u91 91)
  have u33 := (R (R (R (R Z4143 u14 14) u27 27) u78 78) u91 91)
  have u97 := (R (R (R (R Z4144 u14 14) u27 27) u78 78) u91 91)
  have u86 := (R (R (R (R (R Z5090 u14 14) u22 22) u27 27) u78 78) u91 91)
  have u42 := (R (R (R (R (R Z5132 u14 14) u27 27) u78 78) u91 91) u106 106)
  have u41 := (R u45 (R u43 (R u42 Z2103 42) 43) 45)
  have u44 := (R u43 (R u42 (R u12 Z2246 12) 42) 43)
  have good : Claims4 f s16791 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5186 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u86 Z1143 86),(R u43 Z2221 43),(R Z3208 u128 128)⟩,⟨⟨(R u65 Z237 65),Z5798,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1309,(R u113 Z2506 113),Z3613⟩,⟨⟨(R u42 (R u12 Z475 12) 42),(R (R Z7289 u64 64) u128 128),(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,Z1572,Z2748,Z3873⟩,⟨⟨Z990,(R (R Z7681 u64 64) u128 128),Z990,Z990⟩,(R Z1884 u104 104),Z2953,(R (R Z5079 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5281,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u87 Z1186 87),(R u107 Z2274 107),Z3328⟩,⟨⟨Z300,(R (R (R Z6778 u16 16) u64 64) u128 128),Z300,Z300⟩,Z1346,(R u113 Z2550 113),Z3672⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R Z7396 u16 16) u64 64) u128 128),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,Z1625,(R u86 Z2779 86),(R (R Z4757 u14 14) u78 78)⟩,⟨⟨Z1007,(R (R (R (R Z7786 u30 30) u64 64) u104 104) u128 128),Z1007,Z1007⟩,Z1959,(R Z2996 u106 106),(R (R Z5126 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5600,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1222 u22 22) u23 23),(R u45 (R u42 Z2330 42) 45),Z3433⟩,⟨⟨(R u87 Z346 87),(R (R Z6958 u64 64) u128 128),(R u87 Z346 87),(R u87 Z346 87)⟩,Z1452,(R u113 Z2612 113),Z3758⟩,⟨⟨(R Z749 u16 16),(R (R (R Z7478 u64 64) u104 104) u128 128),(R Z749 u16 16),(R Z749 u16 16)⟩,(R u42 Z1742 42),(R u87 Z2831 87),(R (R Z4844 u27 27) u91 91)⟩,⟨⟨Z1035,(R (R (R Z7842 u64 64) u104 104) u128 128),Z1035,Z1035⟩,(R Z2043 u104 104),(R Z3076 u44 44),(R (R Z5144 u14 14) u78 78)⟩⟩,⟨⟨⟨Z180,(R (R Z5689 u27 27) u91 91),Z180,Z180⟩,(R u86 Z1241 86),(R u109 (R u107 Z2420 107) 109),Z3500⟩,⟨⟨Z384,(R (R (R Z7144 u30 30) u64 64) u128 128),Z384,Z384⟩,Z1499,Z2667,Z3817⟩,⟨⟨(R (R Z904 u17 17) u22 22),(R (R Z7596 u64 64) u128 128),(R (R Z904 u17 17) u22 22),(R (R Z904 u17 17) u22 22)⟩,Z1841,Z2867,Z4888⟩,⟨(R u86 Z1126 86),Z2061,(R u109 Z3139 109),(R (R Z5162 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5190 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u86 Z1147 86),(R (R u43 (R Z2225 u41 41) 43) u44 44),(R Z3235 u64 64)⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z5828,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,Z1316,(R u113 Z2515 113),Z3618⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z7331 u16 16) u64 64) u128 128),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,Z1588,Z2763,Z3877⟩,⟨⟨Z994,(R (R Z7696 u64 64) u128 128),Z994,Z994⟩,(R Z1888 u104 104),Z2964,(R (R Z5086 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5340 u27 27) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u87 Z1192 87),(R u45 Z2301 45),Z3357⟩,⟨⟨(R Z326 u23 23),(R (R Z6792 u64 64) u128 128),(R Z326 u23 23),(R Z326 u23 23)⟩,Z1354,(R u113 Z2554 113),Z3690⟩,⟨⟨(R u45 Z634 45),Z7406,(R u45 Z634 45),(R u45 Z634 45)⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),Z2795,(R (R Z4761 u14 14) u78 78)⟩,⟨⟨Z1021,(R (R (R Z7796 u30 30) u64 64) u128 128),Z1021,Z1021⟩,Z1988,(R u43 Z3005 43),(R (R (R (R Z5130 u14 14) u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5635,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1227 u22 22),(R u45 (R u42 Z2335 42) 45),Z3460⟩,⟨⟨Z356,(R (R Z7000 u64 64) u128 128),Z356,Z356⟩,(R Z1461 u91 91),Z2628,Z3763⟩,⟨⟨Z775,(R (R Z7500 u64 64) u128 128),Z775,Z775⟩,(R (R Z1779 u97 97) u106 106),Z2841,Z4863⟩,⟨(R (R (R Z1063 u17 17) u22 22) u23 23),Z2048,Z3093,(R (R Z5148 u14 14) u78 78)⟩⟩,⟨⟨⟨Z190,Z5756,Z190,Z190⟩,Z1247,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3517⟩,⟨⟨Z396,(R (R (R Z7187 u16 16) u64 64) u128 128),Z396,Z396⟩,Z1517,Z2673,Z3829⟩,⟨⟨(R u86 Z920 86),(R (R Z7626 u64 64) u128 128),(R u86 Z920 86),(R u86 Z920 86)⟩,Z1853,(R (R Z2887 u104 104) u128 128),(R (R Z5062 u14 14) u78 78)⟩,⟨(R u86 Z1131 86),Z2065,(R u109 Z3147 109),(R (R Z5167 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5247 u27 27) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u87 Z1178 87),(R u107 Z2230 107),(R Z3260 u128 128)⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R (R Z6099 u64 64) u128 128),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,Z1327,(R u49 Z2525 49),Z3635⟩,⟨⟨(R u107 Z551 107),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u107 Z551 107),(R u107 Z551 107)⟩,(R u87 Z1606 87),Z2771,Z3882⟩,⟨⟨Z999,(R (R (R Z7740 u30 30) u64 64) u128 128),Z999,Z999⟩,(R u45 Z1899 45),Z2979,(R (R Z5117 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5385,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u87 Z1196 87),(R u45 (R Z2312 u41 41) 45),Z3375⟩,⟨⟨Z331,Z6824,Z331,Z331⟩,(R u12 Z1425 12),(R u113 Z2558 113),Z3715⟩,⟨⟨(R u109 Z660 109),Z7429,(R u109 Z660 109),(R u109 Z660 109)⟩,Z1663,Z2818,(R (R Z4766 u14 14) u78 78)⟩,⟨⟨Z1025,(R (R Z7826 u64 64) u128 128),Z1025,Z1025⟩,(R Z1993 u104 104),(R u107 Z3031 107),(R (R (R (R Z5135 u14 14) u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z5654 u27 27) u91 91),(R u12 Z158 12),(R u12 Z158 12)⟩,(R u87 (R u86 Z1231 86) 87),(R u109 Z2363 109),Z3465⟩,⟨⟨Z363,(R (R Z7030 u64 64) u128 128),Z363,Z363⟩,(R Z1465 u76 76),Z2650,Z3773⟩,⟨⟨Z813,Z7526,Z813,Z813⟩,(R u43 Z1789 43),Z2847,Z4872⟩,⟨(R u87 (R u86 Z1070 86) 87),Z2053,(R Z3103 u128 128),(R (R Z5153 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5764,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1290,(R Z2483 u104 104),Z3525⟩,⟨⟨(R Z405 u104 104),(R (R Z7247 u64 64) u128 128),(R Z405 u104 104),(R Z405 u104 104)⟩,(R u86 Z1550 86),(R u49 Z2682 49),Z3859⟩,⟨⟨(R Z933 u81 81),(R (R (R Z7659 u30 30) u64 64) u128 128),(R Z933 u81 81),(R Z933 u81 81)⟩,(R Z1862 u44 44),(R (R Z2891 u104 104) u128 128),(R (R Z5066 u14 14) u78 78)⟩,⟨(R u86 Z1135 86),Z2069,(R Z3179 u64 64),(R (R Z5171 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5257 u27 27) u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u87 Z1182 87),(R u107 Z2239 107),Z3318⟩,⟨⟨(R u86 Z285 86),(R (R Z6490 u64 64) u128 128),(R u86 Z285 86),(R u86 Z285 86)⟩,Z1337,(R u49 Z2529 49),Z3654⟩,⟨⟨(R u12 Z579 12),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u12 Z579 12),(R u12 Z579 12)⟩,(R u87 Z1613 87),(R u86 Z2775 86),Z3886⟩,⟨⟨Z1003,(R (R Z7768 u64 64) u128 128),Z1003,Z1003⟩,(R Z1939 u97 97),Z2990,(R (R Z5122 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5590 u27 27) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1201,(R u109 Z2325 109),Z3388⟩,⟨⟨(R u87 Z336 87),(R (R (R Z6873 u64 64) u104 104) u128 128),(R u87 Z336 87),(R u87 Z336 87)⟩,(R u12 Z1430 12),(R u113 Z2602 113),Z3733⟩,⟨⟨Z724,(R (R Z7452 u64 64) u128 128),Z724,Z724⟩,(R Z1675 u128 128),(R u87 Z2822 87),Z4777⟩,⟨⟨Z1030,(R (R (R Z7836 u64 64) u104 104) u128 128),Z1030,Z1030⟩,Z2018,Z3052,(R (R Z5139 u14 14) u78 78)⟩⟩,⟨⟨⟨Z164,(R (R Z5667 u27 27) u91 91),Z164,Z164⟩,(R u87 Z1237 87),(R u45 (R u43 Z2394 43) 45),Z3491⟩,⟨⟨Z372,(R (R (R Z7067 u16 16) u64 64) u128 128),Z372,Z372⟩,Z1493,Z2662,Z3810⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R (R Z7556 u64 64) u104 104) u128 128),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,(R u107 Z1827 107),Z2856,Z4884⟩,⟨(R u87 Z1082 87),Z2057,(R u45 Z3115 45),(R (R Z5157 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5789,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1304 u81 81) u91 91),(R u49 Z2490 49),Z3550⟩,⟨⟨(R u65 Z446 65),(R (R Z7271 u64 64) u128 128),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1558,(R u113 Z2712 113),Z3863⟩,⟨⟨(R (R Z960 u17 17) u27 27),(R Z7675 u104 104),(R (R Z960 u17 17) u27 27),(R (R Z960 u17 17) u27 27)⟩,Z1877,(R u113 Z2934 113),(R (R Z5071 u14 14) u78 78)⟩,⟨(R u86 Z1139 86),(R u42 Z2175 42),Z3203,(R (R Z5176 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5187 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u86 Z1144 86),(R u43 Z2222 43),(R Z3210 u128 128)⟩,⟨⟨(R u65 Z239 65),Z5807,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1310,(R u113 Z2508 113),Z3614⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z7292 u64 64) u128 128),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,Z1575,(R Z2756 u22 22),Z3874⟩,⟨⟨Z991,Z7682,Z991,Z991⟩,(R Z1885 u104 104),(R u42 Z2958 42),(R (R Z5080 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5287,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u87 Z1187 87),(R u107 Z2276 107),Z3339⟩,⟨⟨Z309,Z6779,Z309,Z309⟩,Z1347,(R u113 Z2551 113),Z3680⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R Z7397 u16 16) u64 64) u128 128),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,Z1630,(R u86 Z2780 86),(R (R Z4758 u14 14) u78 78)⟩,⟨⟨Z1008,(R (R (R Z7790 u30 30) u64 64) u128 128),Z1008,Z1008⟩,Z1962,(R Z2997 u106 106),(R (R (R (R Z5127 u14 14) u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5601,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1223 u22 22) u23 23),(R u45 Z2331 45),Z3434⟩,⟨⟨Z348,(R (R Z6970 u64 64) u128 128),Z348,Z348⟩,Z1454,(R u113 Z2613 113),Z3759⟩,⟨⟨Z758,(R (R Z7482 u64 64) u128 128),Z758,Z758⟩,(R u42 Z1748 42),(R u87 Z2833 87),Z4859⟩,⟨⟨Z1036,Z7843,Z1036,Z1036⟩,(R Z2044 u104 104),(R (R Z3077 u44 44) u64 64),(R (R Z5145 u14 14) u78 78)⟩⟩,⟨⟨⟨Z186,(R (R Z5705 u27 27) u91 91),Z186,Z186⟩,(R u86 Z1242 86),(R u109 (R u107 Z2421 107) 109),Z3501⟩,⟨⟨Z390,(R (R (R Z7162 u64 64) u104 104) u128 128),Z390,Z390⟩,Z1513,Z2669,Z3818⟩,⟨⟨(R (R Z906 u17 17) u22 22),(R (R (R Z7604 u30 30) u64 64) u128 128),(R (R Z906 u17 17) u22 22),(R (R Z906 u17 17) u22 22)⟩,Z1847,Z2870,Z4894⟩,⟨(R u86 Z1127 86),Z2062,(R u109 Z3141 109),(R (R Z5163 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5191 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u87 Z1175 87),(R u107 Z2226 107),(R Z3236 u64 64)⟩,⟨⟨(R Z269 u14 14),Z5843,(R Z269 u14 14),(R Z269 u14 14)⟩,Z1321,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3619⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z7333 u16 16),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,(R u87 Z1600 87),(R u86 Z2764 86),Z3878⟩,⟨⟨Z995,(R (R (R Z7704 u30 30) u64 64) u128 128),Z995,Z995⟩,(R Z1889 u104 104),(R u42 Z2965 42),(R (R Z5087 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5342,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u87 Z1193 87),(R u45 Z2309 45),Z3359⟩,⟨⟨Z328,Z6794,Z328,Z328⟩,Z1355,(R u113 Z2555 113),Z3707⟩,⟨⟨(R u45 Z638 45),(R (R Z7410 u64 64) u128 128),(R u45 Z638 45),(R u45 Z638 45)⟩,Z1653,(R Z2810 u23 23),(R (R Z4763 u14 14) u78 78)⟩,⟨⟨Z1022,(R (R (R Z7807 u64 64) u104 104) u128 128),Z1022,Z1022⟩,(R Z1990 u104 104),(R u43 Z3011 43),(R (R (R (R Z5131 u14 14) u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5644,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u87 (R u86 Z1228 86) 87),(R u45 Z2337 45),Z3462⟩,⟨⟨Z357,(R (R (R Z7008 u30 30) u64 64) u128 128),Z357,Z357⟩,(R (R Z1462 u76 76) u91 91),Z2645,Z3764⟩,⟨⟨Z776,Z7502,Z776,Z776⟩,(R Z1780 u97 97),Z2843,Z4864⟩,⟨(R (R (R Z1064 u17 17) u22 22) u23 23),Z2050,(R Z3099 u128 128),(R (R Z5149 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z192 u76 76),Z5757,(R Z192 u76 76),(R Z192 u76 76)⟩,(R (R Z1278 u17 17) u27 27),(R (R Z2459 u16 16) u64 64),Z3519⟩,⟨⟨(R Z402 u104 104),(R (R Z7201 u64 64) u128 128),(R Z402 u104 104),(R Z402 u104 104)⟩,Z1518,Z2675,Z3830⟩,⟨⟨(R u86 Z922 86),(R (R Z7629 u64 64) u128 128),(R u86 Z922 86),(R u86 Z922 86)⟩,Z1856,(R Z2888 u128 128),(R (R Z5063 u14 14) u78 78)⟩,⟨(R u86 Z1132 86),Z2066,(R u109 Z3150 109),(R (R Z5168 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5248 u27 27) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u87 Z1179 87),(R u107 Z2232 107),(R Z3261 u128 128)⟩,⟨⟨(R (R Z273 u14 14) u22 22),(R (R Z6230 u64 64) u128 128),(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,Z1334,(R u49 Z2526 49),Z3639⟩,⟨⟨(R u107 Z556 107),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u107 Z556 107),(R u107 Z556 107)⟩,(R u87 Z1607 87),Z2772,Z3883⟩,⟨⟨Z1000,(R (R Z7753 u64 64) u128 128),Z1000,Z1000⟩,(R u109 Z1918 109),Z2983,(R (R Z5118 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5412,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u87 Z1197 87),(R u109 Z2315 109),Z3378⟩,⟨⟨(R u87 Z332 87),(R (R Z6828 u64 64) u128 128),(R u87 Z332 87),(R u87 Z332 87)⟩,Z1426,(R u49 Z2576 49),Z3716⟩,⟨⟨(R u109 Z663 109),(R (R Z7433 u64 64) u128 128),(R u109 Z663 109),(R u109 Z663 109)⟩,Z1665,Z2819,(R (R Z4767 u14 14) u78 78)⟩,⟨⟨Z1027,(R (R Z7829 u64 64) u128 128),Z1027,Z1027⟩,(R Z1995 u104 104),(R u107 Z3033 107),(R (R (R (R Z5136 u14 14) u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z5662 u27 27) u91 91),(R u12 Z159 12),(R u12 Z159 12)⟩,(R u87 Z1234 87),(R (R Z2381 u78 78) u106 106),Z3467⟩,⟨⟨Z365,(R (R Z7033 u64 64) u128 128),Z365,Z365⟩,Z1466,Z2651,Z3794⟩,⟨⟨Z823,(R (R Z7530 u64 64) u128 128),Z823,Z823⟩,(R u107 Z1815 107),Z2850,Z4876⟩,⟨(R u87 (R u86 Z1071 86) 87),Z2054,(R Z3104 u128 128),(R (R Z5154 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5769,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1299,(R Z2484 u128 128),Z3545⟩,⟨⟨Z406,Z7255,Z406,Z406⟩,Z1552,(R u49 Z2688 49),Z3860⟩,⟨⟨(R (R (R Z957 u17 17) u23 23) u27 27),(R (R Z7672 u64 64) u128 128),(R (R (R Z957 u17 17) u23 23) u27 27),(R (R (R Z957 u17 17) u23 23) u27 27)⟩,(R Z1863 u44 44),(R (R Z2892 u104 104) u128 128),(R (R Z5068 u14 14) u78 78)⟩,⟨(R u86 Z1136 86),Z2075,(R (R Z3181 u30 30) u64 64),(R (R Z5173 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5267,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u87 Z1183 87),(R u107 Z2240 107),Z3321⟩,⟨⟨(R u86 Z289 86),(R (R Z6566 u64 64) u128 128),(R u86 Z289 86),(R u86 Z289 86)⟩,Z1340,(R u49 Z2531 49),Z3656⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,Z1614,(R u86 Z2776 86),(R (R Z4751 u14 14) u78 78)⟩,⟨⟨Z1004,(R (R (R Z7775 u30 30) u64 64) u128 128),Z1004,Z1004⟩,Z1943,(R Z2993 u106 106),(R (R Z5123 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5595 u27 27) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1219,(R u109 Z2327 109),Z3390⟩,⟨⟨(R u87 Z340 87),(R (R Z6916 u64 64) u128 128),(R u87 Z340 87),(R u87 Z340 87)⟩,(R u12 Z1432 12),(R u113 Z2603 113),Z3735⟩,⟨⟨(R Z746 u16 16),(R (R (R Z7460 u30 30) u64 64) u128 128),(R Z746 u16 16),(R Z746 u16 16)⟩,(R Z1676 u128 128),(R u87 Z2823 87),Z4779⟩,⟨⟨Z1031,(R Z7837 u104 104),Z1031,Z1031⟩,Z2020,Z3061,(R (R Z5140 u14 14) u78 78)⟩⟩,⟨⟨⟨Z173,(R (R Z5669 u27 27) u91 91),Z173,Z173⟩,(R u86 Z1238 86),(R u45 (R u43 Z2395 43) 45),Z3495⟩,⟨⟨(R Z375 u16 16),(R (R Z7081 u64 64) u128 128),(R Z375 u16 16),(R Z375 u16 16)⟩,Z1494,Z2663,Z3811⟩,⟨⟨(R Z827 u78 78),(R (R Z7560 u64 64) u128 128),(R Z827 u78 78),(R Z827 u78 78)⟩,(R u107 Z1828 107),Z2859,Z4885⟩,⟨(R u86 Z1122 86),Z2058,(R u45 Z3121 45),(R (R Z5158 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5791,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1305 u81 81),(R u49 Z2491 49),Z3551⟩,⟨⟨(R u65 Z449 65),(R (R Z7277 u64 64) u128 128),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u86 Z1560 86),(R u113 Z2713 113),Z3864⟩,⟨⟨(R u87 Z981 87),(R (R (R Z7677 u64 64) u104 104) u128 128),(R u87 Z981 87),(R u87 Z981 87)⟩,Z1878,(R u113 Z2937 113),(R (R Z5072 u14 14) u78 78)⟩,⟨(R u86 Z1140 86),(R (R u42 (R Z2176 u41 41) 42) u44 44),(R Z3205 u128 128),(R (R Z5177 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5188 u14 14) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u86 Z1145 86),(R u43 Z2223 43),(R Z3232 u64 64)⟩,⟨⟨Z244,Z5818,Z244,Z244⟩,Z1311,(R u113 Z2511 113),Z3615⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z7306 u16 16) u64 64) u128 128),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,Z1576,(R Z2757 u22 22),Z3875⟩,⟨⟨Z992,(R (R Z7684 u64 64) u128 128),Z992,Z992⟩,(R Z1886 u104 104),Z2959,(R (R Z5083 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5288,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u87 Z1189 87),(R u45 Z2297 45),Z3352⟩,⟨⟨(R Z321 u23 23),Z6781,(R Z321 u23 23),(R Z321 u23 23)⟩,Z1348,(R u113 Z2552 113),Z3683⟩,⟨⟨(R u45 Z631 45),Z7399,(R u45 Z631 45),(R u45 Z631 45)⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),Z2781,(R (R Z4759 u14 14) u78 78)⟩,⟨⟨Z1018,(R (R (R Z7793 u30 30) u64 64) u128 128),Z1018,Z1018⟩,Z1964,(R Z2998 u106 106),(R (R (R (R Z5128 u14 14) u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5622,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1224 u22 22) u23 23),(R u45 Z2332 45),Z3437⟩,⟨⟨Z353,(R (R Z6981 u64 64) u128 128),Z353,Z353⟩,Z1457,(R u113 Z2614 113),Z3760⟩,⟨⟨Z773,(R (R Z7485 u64 64) u128 128),Z773,Z773⟩,(R Z1754 u33 33),Z2834,Z4860⟩,⟨⟨Z1037,(R (R Z7845 u64 64) u128 128),Z1037,Z1037⟩,(R Z2046 u104 104),(R (R Z3078 u44 44) u64 64),(R (R Z5146 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z5753,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u86 Z1243 86),Z2435,Z3505⟩,⟨⟨Z391,(R (R Z7169 u64 64) u128 128),Z391,Z391⟩,Z1514,Z2671,Z3821⟩,⟨⟨(R Z907 u17 17),(R (R Z7617 u64 64) u128 128),(R Z907 u17 17),(R Z907 u17 17)⟩,Z1849,Z2873,(R (R Z5060 u14 14) u78 78)⟩,⟨(R u86 Z1128 86),Z2063,(R u109 Z3143 109),(R (R Z5164 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5192 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u87 Z1176 87),(R u107 Z2228 107),Z3237⟩,⟨⟨(R Z270 u22 22),Z5866,(R Z270 u22 22),(R Z270 u22 22)⟩,Z1322,Z2522,Z3620⟩,⟨⟨Z512,(R (R Z7337 u16 16) u104 104),Z512,Z512⟩,Z1601,(R u86 Z2769 86),Z3880⟩,⟨⟨Z996,(R (R (R Z7722 u64 64) u104 104) u128 128),Z996,Z996⟩,Z1890,Z2973,(R (R (R (R Z5115 u14 14) u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5353 u27 27) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u87 Z1194 87),(R u45 Z2310 45),Z3372⟩,⟨⟨(R u87 Z329 87),Z6801,(R u87 Z329 87),(R u87 Z329 87)⟩,Z1359,(R u113 Z2556 113),Z3708⟩,⟨⟨(R u109 Z657 109),(R (R Z7422 u64 64) u128 128),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1654,Z2815,(R (R Z4764 u14 14) u78 78)⟩,⟨⟨Z1023,(R (R Z7814 u64 64) u128 128),Z1023,Z1023⟩,(R Z1991 u104 104),(R u43 Z3016 43),(R (R (R (R Z5133 u14 14) u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5645,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u87 (R u86 Z1229 86) 87),(R u109 Z2357 109),Z3463⟩,⟨⟨Z359,(R (R Z7021 u64 64) u128 128),Z359,Z359⟩,(R (R Z1463 u76 76) u91 91),Z2646,Z3767⟩,⟨⟨Z811,Z7507,Z811,Z811⟩,(R (R Z1781 u97 97) u106 106),Z2844,Z4868⟩,⟨(R (R (R Z1065 u17 17) u22 22) u23 23),Z2051,(R Z3100 u128 128),(R (R Z5150 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z193 u76 76),Z5761,(R Z193 u76 76),(R Z193 u76 76)⟩,Z1286,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3521⟩,⟨⟨(R Z403 u104 104),(R (R Z7226 u64 64) u128 128),(R Z403 u104 104),(R Z403 u104 104)⟩,Z1546,Z2676,Z3854⟩,⟨⟨(R u86 Z926 86),Z7647,(R u86 Z926 86),(R u86 Z926 86)⟩,(R Z1858 u44 44),(R Z2889 u104 104),(R (R Z5064 u14 14) u78 78)⟩,⟨(R u86 Z1133 86),Z2067,(R u109 Z3151 109),(R (R Z5169 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5251 u27 27) u91 91),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,(R u87 Z1180 87),(R u107 Z2235 107),(R Z3262 u128 128)⟩,⟨⟨(R u86 Z276 86),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u86 Z276 86),(R u86 Z276 86)⟩,Z1335,(R u49 Z2527 49),Z3641⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,Z1608,(R u86 Z2773 86),Z3884⟩,⟨⟨Z1001,(R (R Z7762 u64 64) u128 128),Z1001,Z1001⟩,(R u109 Z1925 109),Z2985,(R (R Z5119 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5413,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u87 Z1198 87),(R u109 Z2316 109),Z3380⟩,⟨⟨(R u87 Z334 87),(R (R Z6847 u64 64) u128 128),(R u87 Z334 87),(R u87 Z334 87)⟩,(R u12 Z1427 12),(R u49 Z2579 49),Z3719⟩,⟨⟨(R u109 Z664 109),(R (R Z7443 u64 64) u128 128),(R u109 Z664 109),(R u109 Z664 109)⟩,Z1672,(R u87 Z2820 87),Z4775⟩,⟨⟨Z1028,(R Z7833 u104 104),Z1028,Z1028⟩,Z2006,(R u107 Z3037 107),(R (R (R (R Z5137 u14 14) u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨Z160,(R (R Z5664 u27 27) u91 91),Z160,Z160⟩,(R u87 Z1235 87),(R u45 (R u43 Z2383 43) 45),Z3488⟩,⟨⟨Z366,(R (R Z7036 u64 64) u128 128),Z366,Z366⟩,Z1477,Z2659,Z3795⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R (R (R Z7538 u30 30) u64 64) u128 128),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,(R u107 Z1818 107),Z2852,Z4878⟩,⟨(R u87 (R u86 Z1072 86) 87),Z2055,Z3105,(R (R Z5155 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5770,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1301 u81 81) u91 91),(R (R Z2485 u104 104) u128 128),Z3546⟩,⟨⟨(R u1 Z414 1),(R (R Z7256 u64 64) u128 128),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u86 Z1554 86),(R u49 Z2694 49),Z3861⟩,⟨⟨(R (R (R Z958 u17 17) u23 23) u27 27),(R Z7673 u104 104),(R (R (R Z958 u17 17) u23 23) u27 27),(R (R (R Z958 u17 17) u23 23) u27 27)⟩,Z1866,(R u49 Z2902 49),(R (R Z5069 u14 14) u78 78)⟩,⟨(R u86 Z1137 86),(R u109 (R u107 Z2140 107) 109),(R (R Z3182 u30 30) u64 64),(R (R Z5174 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5278,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u87 Z1184 87),(R u107 Z2241 107),Z3322⟩,⟨⟨(R u86 Z292 86),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u86 Z292 86),(R u86 Z292 86)⟩,Z1342,(R u49 Z2532 49),Z3660⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R Z7391 u16 16) u64 64) u128 128),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,(R u87 Z1618 87),Z2777,(R (R Z4752 u14 14) u78 78)⟩,⟨⟨Z1005,(R (R Z7776 u30 30) u104 104),Z1005,Z1005⟩,Z1955,Z2994,(R (R Z5124 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5597 u27 27) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1220,(R u109 Z2328 109),Z3399⟩,⟨⟨Z341,(R (R (R Z6931 u16 16) u64 64) u128 128),Z341,Z341⟩,(R u12 Z1433 12),(R u113 Z2604 113),Z3739⟩,⟨⟨(R Z747 u16 16),(R (R Z7467 u64 64) u128 128),(R Z747 u16 16),(R Z747 u16 16)⟩,(R Z1677 u128 128),(R u87 Z2828 87),Z4780⟩,⟨⟨Z1032,(R (R (R Z7839 u64 64) u104 104) u128 128),Z1032,Z1032⟩,Z2021,(R (R Z3073 u44 44) u64 64),(R (R Z5141 u14 14) u78 78)⟩⟩,⟨⟨⟨Z174,(R (R Z5671 u27 27) u91 91),Z174,Z174⟩,(R u86 Z1239 86),(R u109 (R u107 Z2409 107) 109),Z3496⟩,⟨⟨Z380,(R (R Z7106 u64 64) u128 128),Z380,Z380⟩,Z1497,Z2665,Z3813⟩,⟨⟨(R Z828 u76 76),(R (R Z7563 u64 64) u128 128),(R Z828 u76 76),(R Z828 u76 76)⟩,Z1837,(R Z2865 u64 64),Z4886⟩,⟨(R u86 Z1124 86),Z2059,(R u109 Z3134 109),(R (R Z5160 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5792,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1306 u81 81) u91 91),(R u49 Z2495 49),Z3557⟩,⟨⟨Z459,(R (R (R Z7282 u64 64) u104 104) u128 128),Z459,Z459⟩,(R u86 Z1563 86),(R u113 Z2714 113),Z3866⟩,⟨⟨(R (R Z986 u81 81) u91 91),Z7678,(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,Z1879,Z2942,(R (R (R (R Z5076 u14 14) u27 27) u78 78) u91 91)⟩,⟨(R u86 Z1141 86),(R (R u42 (R Z2178 u41 41) 42) u44 44),(R Z3206 u128 128),(R (R Z5183 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5189 u14 14) u78 78),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,(R u86 Z1146 86),(R u43 Z2224 43),(R Z3234 u64 64)⟩,⟨⟨Z247,Z5819,Z247,Z247⟩,Z1315,(R u113 Z2512 113),Z3616⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z7319 u16 16) u64 64) u128 128),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,Z1582,(R Z2759 u22 22),Z3876⟩,⟨⟨Z993,(R (R Z7687 u64 64) u128 128),Z993,Z993⟩,Z1887,(R u42 Z2962 42),(R (R Z5084 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5293,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u87 Z1190 87),(R u45 Z2300 45),Z3353⟩,⟨⟨(R Z323 u23 23),Z6788,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1353,(R u113 Z2553 113),Z3684⟩,⟨⟨(R u45 Z633 45),Z7401,(R u45 Z633 45),(R u45 Z633 45)⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),Z2787,(R (R Z4760 u14 14) u78 78)⟩,⟨⟨Z1019,(R (R (R Z7795 u30 30) u64 64) u128 128),Z1019,Z1019⟩,Z1976,Z2999,(R (R (R (R Z5129 u14 14) u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5629,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1225 u22 22) u23 23),(R u45 (R u42 Z2334 42) 45),Z3439⟩,⟨⟨Z354,(R (R Z6991 u64 64) u128 128),Z354,Z354⟩,(R (R Z1460 u76 76) u91 91),(R u113 Z2617 113),Z3762⟩,⟨⟨Z774,(R (R Z7488 u64 64) u128 128),Z774,Z774⟩,(R (R Z1778 u97 97) u106 106),Z2840,Z4861⟩,⟨⟨Z1041,(R (R Z7848 u64 64) u128 128),Z1041,Z1041⟩,(R Z2047 u104 104),Z3087,(R (R Z5147 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z5754,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1246,(R (R Z2457 u16 16) u44 44),Z3506⟩,⟨⟨Z393,(R Z7186 u16 16),Z393,Z393⟩,Z1516,Z2672,Z3825⟩,⟨⟨(R (R Z908 u17 17) u22 22),(R (R (R Z7622 u64 64) u104 104) u128 128),(R (R Z908 u17 17) u22 22),(R (R Z908 u17 17) u22 22)⟩,Z1850,Z2879,(R (R (R (R Z5061 u14 14) u27 27) u78 78) u91 91)⟩,⟨(R u86 Z1130 86),Z2064,(R u109 Z3145 109),(R (R Z5165 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5238,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u87 Z1177 87),(R u107 Z2229 107),(R Z3258 u128 128)⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R (R Z6026 u64 64) u128 128),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,Z1323,(R u49 Z2523 49),Z3632⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,Z1602,(R u86 Z2770 86),Z3881⟩,⟨⟨Z998,(R (R Z7732 u64 64) u128 128),Z998,Z998⟩,(R u45 Z1892 45),Z2976,(R (R Z5116 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5360 u27 27) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u87 Z1195 87),(R u45 Z2311 45),Z3373⟩,⟨⟨Z330,(R (R Z6805 u64 64) u128 128),Z330,Z330⟩,Z1413,(R u113 Z2557 113),Z3713⟩,⟨⟨(R u109 Z659 109),Z7424,(R u109 Z659 109),(R u109 Z659 109)⟩,Z1657,(R u87 Z2817 87),(R (R Z4765 u14 14) u78 78)⟩,⟨⟨Z1024,(R (R (R Z7822 u64 64) u104 104) u128 128),Z1024,Z1024⟩,(R Z1992 u104 104),(R u107 Z3028 107),(R (R (R (R Z5134 u14 14) u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5653 u27 27) u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u87 (R u86 Z1230 86) 87),(R u109 Z2358 109),Z3464⟩,⟨⟨Z360,(R (R (R Z7026 u64 64) u104 104) u128 128),Z360,Z360⟩,(R (R Z1464 u76 76) u91 91),Z2648,Z3769⟩,⟨⟨Z812,(R (R Z7511 u64 64) u128 128),Z812,Z812⟩,(R (R Z1782 u97 97) u106 106),Z2846,Z4871⟩,⟨(R (R Z1068 u17 17) u23 23),Z2052,(R Z3101 u128 128),(R (R Z5152 u14 14) u78 78)⟩⟩,⟨⟨⟨Z194,Z5763,Z194,Z194⟩,Z1287,(R (R Z2482 u104 104) u128 128),Z3524⟩,⟨⟨(R Z404 u104 104),(R (R Z7237 u64 64) u128 128),(R Z404 u104 104),(R Z404 u104 104)⟩,(R u86 Z1547 86),Z2677,Z3858⟩,⟨⟨(R u86 Z927 86),(R (R Z7651 u64 64) u128 128),(R u86 Z927 86),(R u86 Z927 86)⟩,(R Z1859 u44 44),(R (R Z2890 u104 104) u128 128),(R (R Z5065 u14 14) u78 78)⟩,⟨(R u86 Z1134 86),Z2068,Z3158,(R (R Z5170 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5253 u27 27) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u87 Z1181 87),(R u107 Z2238 107),Z3263⟩,⟨⟨Z277,(R (R Z6346 u64 64) u128 128),Z277,Z277⟩,Z1336,(R u49 Z2528 49),Z3653⟩,⟨⟨(R u12 Z573 12),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u12 Z573 12),(R u12 Z573 12)⟩,(R u87 Z1612 87),Z2774,Z3885⟩,⟨⟨Z1002,(R (R Z7765 u64 64) u128 128),Z1002,Z1002⟩,(R u109 Z1931 109),Z2987,(R (R Z5120 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5588 u27 27) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u87 Z1199 87),(R u109 Z2317 109),Z3384⟩,⟨⟨Z335,(R (R (R Z6855 u30 30) u64 64) u128 128),Z335,Z335⟩,(R u12 Z1429 12),(R u49 Z2588 49),Z3722⟩,⟨⟨(R Z665 u78 78),Z7448,(R Z665 u78 78),(R Z665 u78 78)⟩,(R Z1673 u128 128),Z2821,Z4776⟩,⟨⟨Z1029,(R Z7834 u104 104),Z1029,Z1029⟩,Z2017,(R u107 Z3042 107),(R (R Z5138 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z5665 u27 27) u91 91),(R u12 Z161 12),(R u12 Z161 12)⟩,(R u87 Z1236 87),(R u45 (R u43 Z2393 43) 45),Z3489⟩,⟨⟨Z369,(R (R Z7052 u64 64) u128 128),Z369,Z369⟩,(R Z1489 u30 30),Z2661,Z3800⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R Z7551 u64 64) u128 128),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,(R u107 Z1819 107),Z2853,Z4879⟩,⟨(R u86 Z1077 86),Z2056,(R u45 Z3108 45),(R (R Z5156 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5779,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1302 u81 81) u91 91),(R (R Z2486 u104 104) u128 128),Z3547⟩,⟨⟨(R u65 Z440 65),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u86 Z1556 86),(R u113 Z2708 113),Z3862⟩,⟨⟨(R (R Z959 u17 17) u23 23),(R Z7674 u104 104),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,Z1873,(R u113 Z2928 113),(R (R Z5070 u14 14) u78 78)⟩,⟨(R u86 Z1138 86),(R u109 (R u107 Z2141 107) 109),Z3191,(R (R Z5175 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5280,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u87 Z1185 87),(R u107 Z2273 107),Z3325⟩,⟨⟨(R Z295 u78 78),(R (R (R Z6600 u30 30) u64 64) u128 128),(R Z295 u78 78),(R Z295 u78 78)⟩,Z1343,(R u113 Z2549 113),Z3671⟩,⟨⟨(R (R u12 Z589 12) u44 44),(R (R (R Z7394 u16 16) u64 64) u128 128),(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,(R Z1621 u91 91),(R u86 Z2778 86),(R (R (R (R Z4756 u14 14) u27 27) u78 78) u91 91)⟩,⟨⟨Z1006,(R (R (R Z7781 u30 30) u64 64) u128 128),Z1006,Z1006⟩,Z1956,(R Z2995 u106 106),(R (R Z5125 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5599,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1221,Z2329,Z3432⟩,⟨⟨(R u87 Z343 87),(R (R Z6945 u64 64) u128 128),(R u87 Z343 87),(R u87 Z343 87)⟩,Z1450,(R u113 Z2605 113),Z3756⟩,⟨⟨(R Z748 u16 16),(R (R Z7473 u64 64) u128 128),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1731,Z2830,(R (R Z4839 u27 27) u91 91)⟩,⟨⟨Z1034,(R (R (R Z7841 u64 64) u104 104) u128 128),Z1034,Z1034⟩,Z2022,(R (R Z3075 u44 44) u64 64),(R (R Z5143 u14 14) u78 78)⟩⟩,⟨⟨⟨Z179,(R (R Z5679 u27 27) u91 91),Z179,Z179⟩,(R u86 Z1240 86),(R u109 (R u107 Z2419 107) 109),Z3498⟩,⟨⟨Z381,(R (R Z7136 u64 64) u128 128),Z381,Z381⟩,Z1498,Z2666,Z3816⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R Z7577 u64 64) u128 128),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,Z1840,(R Z2866 u64 64),Z4887⟩,⟨(R u86 Z1125 86),Z2060,(R u109 Z3137 109),(R (R Z5161 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5797,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1307,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3591⟩,⟨⟨(R u42 Z469 42),(R (R Z7286 u64 64) u128 128),(R u42 Z469 42),(R u42 Z469 42)⟩,(R Z1568 u78 78),Z2734,Z3868⟩,⟨⟨Z989,Z7679,Z989,Z989⟩,Z1883,Z2946,(R (R Z5078 u14 14) u78 78)⟩,⟨(R u86 Z1142 86),(R (R u42 (R Z2179 u41 41) 42) u44 44),(R Z3207 u128 128),(R (R Z5185 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16791 ok16791)
