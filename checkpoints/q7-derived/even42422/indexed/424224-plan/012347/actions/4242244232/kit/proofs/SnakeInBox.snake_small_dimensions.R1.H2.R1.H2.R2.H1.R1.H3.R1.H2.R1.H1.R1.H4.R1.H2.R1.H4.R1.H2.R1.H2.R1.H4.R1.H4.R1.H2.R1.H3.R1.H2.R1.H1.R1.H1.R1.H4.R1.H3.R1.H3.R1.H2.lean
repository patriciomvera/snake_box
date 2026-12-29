import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s27950 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 58820124) (lf 3589) (lf 3589)) (node (lf 21650813585) (lf 7261744967225368) (lf 21650813585) (lf 21650813585)) (node (lf 25818655902) (lf 30120388654) (lf 25818655902) (lf 25818655902)) (node (lf 33346406600) (lf 12942920671244) (lf 33346406600) (lf 33346406600))) (node (node (lf 4758337233298133510) (lf 28505374804) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 10418428882209800) (lf 33333734428) (lf 10418428882209800) (lf 10418428882209800)) (node (lf 62241489) (lf 14596228294734) (lf 62241489) (lf 62241489)) (node (lf 17075377129652) (lf 12251945788436) (lf 17075377129652) (lf 17075377129652))) (node (node (lf 6581132813) (lf 17065016578064) (lf 6581132813) (lf 6581132813)) (node (lf 6589009423) (lf 17479216163870) (lf 6589009423) (lf 6589009423)) (node (lf 45591) (lf 29975199786) (lf 45591) (lf 45591)) (node (lf 211229) (lf 12943195399204) (lf 211229) (lf 211229))) (node (node (lf 14592728181380) (lf 6344065068055576) (lf 14592728181380) (lf 14592728181380)) (node (lf 32932981397) (lf 25814916140) (lf 32932981397) (lf 32932981397)) (node (lf 114383) (lf 8313700577454088) (lf 114383) (lf 114383)) (node (lf 213327) (lf 16380515114034) (lf 213327) (lf 213327)))) (node (node (node (lf 99979) (lf 26216520744) (lf 99979) (lf 99979)) (node (lf 20003) (lf 21218475036) (lf 20003) (lf 20003)) (node (lf 5840189336398889988) (lf 13769712373812) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 8812479994762410) (lf 11015017736206) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 7048439728771716) (lf 66699459) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 5372023466279846922) (lf 14596199980060) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 6020685853485732878) (lf 34156417096) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 33484826840) (lf 12116681580580) (lf 33484826840) (lf 33484826840))) (node (node (lf 21647138441) (lf 30102543376) (lf 21647138441) (lf 21647138441)) (node (lf 12868137) (lf 17483242711070) (lf 12868137) (lf 12868137)) (node (lf 126663) (lf 16247770109988) (lf 126663) (lf 126663)) (node (lf 207141) (lf 12942927487014) (lf 207141) (lf 207141))) (node (node (lf 7656974857) (lf 7259545943953432) (lf 7656974857) (lf 7656974857)) (node (lf 48064151) (lf 13219149149228) (lf 48064151) (lf 48064151)) (node (lf 120549) (lf 12942919622664) (lf 120549) (lf 120549)) (lf 207763))) (node (node (node (lf 43324037) (lf 58820142) (lf 43324037) (lf 43324037)) (node (lf 30781297317) (lf 30108831772) (lf 30781297317) (lf 30781297317)) (node (lf 10890807817) (lf 15418175026230) (lf 10890807817) (lf 10890807817)) (node (lf 34154075366) (lf 14318921359374) (lf 34154075366) (lf 34154075366))) (node (node (lf 3896777227) (lf 10877012555792) (lf 3896777227) (lf 3896777227)) (node (lf 6588484109) (lf 7470652983365662) (lf 6588484109) (lf 6588484109)) (node (lf 59089615) (lf 28369293320) (lf 59089615) (lf 59089615)) (node (lf 197891) (lf 16240655521834) (lf 197891) (lf 197891))) (node (node (lf 6203464102779016) (lf 7471888054907920) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 15450533427) (lf 14178781256744) (lf 15450533427) (lf 15450533427)) (node (lf 56988313) (lf 14527771484202) (lf 56988313) (lf 56988313)) (node (lf 201009) (lf 12943196972074) (lf 201009) (lf 201009))) (node (node (lf 14863981684872) (lf 12389920562200) (lf 14863981684872) (lf 14863981684872)) (node (lf 21594305745946) (lf 15420856769580) (lf 21594305745946) (lf 21594305745946)) (node (lf 30726757) (lf 8599298724896776) (lf 30726757) (lf 30726757)) (lf 213919))) (node (node (node (lf 52236935) (lf 14182432414774) (lf 52236935) (lf 52236935)) (node (lf 12529537205382) (lf 27669322780) (lf 12529537205382) (lf 12529537205382)) (node (lf 7614145052117128) (lf 30115198010) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 64875251) (lf 8314801699702804) (lf 64875251) (lf 64875251))) (node (node (lf 10615537167) (lf 6344063994313744) (lf 10615537167) (lf 10615537167)) (node (lf 25413638797) (lf 25811246110) (lf 25413638797) (lf 25413638797)) (node (lf 109141) (lf 16385202773004) (lf 109141) (lf 109141)) (node (lf 206093) (lf 31993184366) (lf 206093) (lf 206093))) (node (node (lf 11416121877) (lf 34150096912) (lf 11416121877) (lf 11416121877)) (node (lf 7126927893) (lf 7471891276133416) (lf 7126927893) (lf 7126927893)) (node (lf 114331) (lf 31999228014) (lf 114331) (lf 114331)) (node (lf 217403) (lf 25279098928) (lf 217403) (lf 217403))) (node (node (lf 9998687764228108) (lf 15417630288920) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 25416264365) (lf 30112508974) (lf 25416264365) (lf 25416264365)) (node (lf 118375) (lf 5992632050796556) (lf 118375) (lf 118375)) (lf 25812611096)))) (node (node (node (node (lf 4650039322884967428) (lf 21918931998) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 30241275537) (lf 17481630519320) (lf 30241275537) (lf 30241275537)) (node (lf 50690737) (lf 66711598) (lf 50690737) (lf 50690737)) (node (lf 33345867944) (lf 12943189107724) (lf 33345867944) (lf 33345867944))) (node (node (lf 27017941639) (lf 66683043) (lf 27017941639) (lf 27017941639)) (node (lf 46486183) (lf 33334785052) (lf 46486183) (lf 46486183)) (node (lf 58034829) (lf 30120443988) (lf 58034829) (lf 58034829)) (node (lf 17075373451444) (lf 8597238751192084) (lf 17075373451444) (lf 17075373451444))) (node (node (lf 10884489743) (lf 6415394811697168) (lf 10884489743) (lf 10884489743)) (node (lf 14910510631) (lf 17479753036830) (lf 14910510631) (lf 14910510631)) (node (lf 6165082517612825622) (lf 55408800) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 218397) (lf 25275953188) (lf 218397) (lf 218397))) (node (node (lf 14433815) (lf 7047752515075096) (lf 14433815) (lf 14433815)) (node (lf 16792832795796) (lf 33331108908) (lf 16792832795796) (lf 16792832795796)) (node (lf 7931769028452512) (lf 25274945544) (lf 7931769028452512) (lf 7931769028452512)) (node (lf 211285) (lf 31724722232) (lf 211285) (lf 211285)))) (node (node (node (lf 68101) (lf 34135426600) (lf 68101) (lf 68101)) (node (lf 85667) (lf 25811237916) (lf 85667) (lf 85667)) (node (lf 60140229) (lf 33336420404) (lf 60140229) (lf 60140229)) (node (lf 55853) (lf 21512089614) (lf 55853) (lf 55853))) (node (node (lf 11278859) (lf 5921439209238544) (lf 11278859) (lf 11278859)) (node (lf 12804953031818) (lf 30120388636) (lf 12804953031818) (lf 12804953031818)) (node (lf 32132931215) (lf 34156420174) (lf 32132931215) (lf 32132931215)) (node (lf 66975467) (lf 14315704852516) (lf 66975467) (lf 66975467))) (node (node (lf 28093784719) (lf 6556682056919056) (lf 28093784719) (lf 28093784719)) (node (lf 25950509737) (lf 11842310658088) (lf 25950509737) (lf 25950509737)) (node (lf 111193) (lf 14523475451942) (lf 111193) (lf 111193)) (node (lf 202023) (lf 25276477478) (lf 202023) (lf 202023))) (node (node (lf 9857679021583380) (lf 17477335535640) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 64843431) (lf 17067439846444) (lf 64843431) (lf 64843431)) (node (lf 120551) (lf 12943188059144) (lf 120551) (lf 120551)) (lf 205711))) (node (node (node (lf 51714693) (lf 25817073204) (lf 51714693) (lf 51714693)) (node (lf 8034429471640226) (lf 25814915100) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 11546532115680264) (lf 30115195958) (lf 11546532115680264) (lf 11546532115680264)) (node (lf 17486886587598) (lf 12116141563924) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 9432437527680004) (lf 12388846811152) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 10562739784406028) (lf 11840968480798) (lf 10562739784406028) (lf 10562739784406028)) (node (lf 30253883025) (lf 16247762769928) (lf 30253883025) (lf 30253883025)) (node (lf 201987) (lf 25279152176) (lf 201987) (lf 201987))) (node (node (lf 7330465535302792) (lf 14182019800080) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 25146780339) (lf 6556685278144552) (lf 25146780339) (lf 25146780339)) (node (lf 47643) (lf 16385210637354) (lf 47643) (lf 47643)) (node (lf 202035) (lf 16240641863722) (lf 202035) (lf 202035))) (node (node (lf 8141339) (lf 30104640536) (lf 8141339) (lf 8141339)) (node (lf 49641115) (lf 17070929520684) (lf 49641115) (lf 49641115)) (node (lf 30722597) (lf 6202638773266444) (lf 30722597) (lf 30722597)) (lf 26210220048))) (node (node (node (lf 43855495) (lf 25818646074) (lf 43855495) (lf 43855495)) (node (lf 15829951136902) (lf 12531118139420) (lf 15829951136902) (lf 15829951136902)) (node (lf 120523) (lf 17069322571834) (lf 120523) (lf 120523)) (node (lf 8813030826419378) (lf 6204151675507732) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 27821153931) (lf 15414406954000) (lf 27821153931) (lf 27821153931)) (node (lf 31859235493) (lf 34132745246) (lf 31859235493) (lf 31859235493)) (node (lf 6128983214411523140) (lf 14522663851022) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 213265) (lf 6204153822991396) (lf 213265) (lf 213265))) (node (node (lf 4974933052512019460) (lf 20413167640) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 15718443557) (lf 30115188776) (lf 15718443557) (lf 15718443557)) (node (lf 104091) (lf 16386969361516) (lf 104091) (lf 104091)) (node (lf 198981) (lf 14318930272304) (lf 198981) (lf 198981))) (node (node (lf 19528687036428) (lf 7049676660438040) (lf 19528687036428) (lf 19528687036428)) (node (lf 25416001708) (lf 30113559598) (lf 25416001708) (lf 25416001708)) (node (lf 126695) (lf 12941310052364) (lf 126695) (lf 126695)) (lf 30107578392)))) (node (node (node (node (lf 83589) (lf 13425303909406) (lf 83589) (lf 83589)) (node (lf 30249665177) (lf 15421656836120) (lf 30249665177) (lf 30249665177)) (node (lf 25953394848) (lf 17066905070644) (lf 25953394848) (lf 25953394848)) (node (lf 65919723) (lf 16236615331852) (lf 65919723) (lf 65919723))) (node (node (lf 22722978441) (lf 33340098126) (lf 22722978441) (lf 22722978441)) (node (lf 44386953) (lf 28504533020) (lf 44386953) (lf 44386953)) (node (lf 15146255222924) (lf 66699456) (lf 15146255222924) (lf 15146255222924)) (node (lf 65400551) (lf 16787446984724) (lf 65400551) (lf 65400551))) (node (node (lf 10884489737) (lf 15416286009360) (lf 10884489737) (lf 10884489737)) (node (lf 10633245968059406) (lf 33336409118) (lf 10633245968059406) (lf 10633245968059406)) (node (lf 126681) (lf 14522669618212) (lf 126681) (lf 126681)) (node (lf 215327) (lf 13494293399588) (lf 215327) (lf 215327))) (node (node (lf 48050839) (lf 17475993353240) (lf 48050839) (lf 48050839)) (node (lf 15986880051) (lf 15417367095340) (lf 15986880051) (lf 15986880051)) (node (lf 52837) (lf 12941309003784) (lf 52837) (lf 52837)) (node (lf 218453) (lf 14320007159876) (lf 218453) (lf 218453)))) (node (node (node (lf 5511685) (lf 30109943340) (lf 5511685) (lf 5511685)) (node (lf 7125357093) (lf 34132737052) (lf 7125357093) (lf 7125357093)) (node (lf 20746823) (lf 17069320998964) (lf 20746823) (lf 20746823)) (node (lf 122479) (lf 6203875992292366) (lf 122479) (lf 122479))) (node (node (lf 44898955) (lf 6554757911556112) (lf 44898955) (lf 44898955)) (node (lf 16105366963338) (lf 66711580) (lf 16105366963338) (lf 16105366963338)) (node (lf 8389164252632206) (lf 66711776) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 17488499299514) (lf 12254388970534) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 28089588361) (lf 17066627196944) (lf 28089588361) (lf 28089588361)) (node (lf 13217941246096) (lf 13217269045288) (lf 13217941246096) (lf 13217941246096)) (node (lf 59093717) (lf 29979921446) (lf 59093717) (lf 59093717)) (node (lf 197931) (lf 16380511968294) (lf 197931) (lf 197931))) (node (node (lf 21649239701) (lf 6556133374842904) (lf 21649239701) (lf 21649239701)) (node (lf 7664849433) (lf 30115190828) (lf 7664849433) (lf 7664849433)) (node (lf 124651) (lf 13494286059528) (lf 124651) (lf 124651)) (lf 199029))) (node (node (node (lf 6907426824589445) (lf 14182431890484) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 85543) (lf 30109882396) (lf 85543) (lf 85543)) (node (lf 52792969) (lf 15420859391030) (lf 52792969) (lf 52792969)) (node (lf 56881) (lf 16239310198804) (lf 56881) (lf 56881))) (node (node (lf 23257750149) (lf 14175560022032) (lf 23257750149) (lf 23257750149)) (node (lf 31856089771) (lf 7048715393062942) (lf 31856089771) (lf 31856089771)) (node (lf 30253879953) (lf 15346491738124) (lf 30253879953) (lf 30253879953)) (node (lf 222127) (lf 25279676466) (lf 222127) (lf 222127))) (node (node (lf 39660179) (lf 34141708304) (lf 39660179) (lf 39660179)) (node (lf 8527424343074466) (lf 17066633488424) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 38427) (lf 28369313840) (lf 38427) (lf 38427)) (node (lf 213303) (lf 16243074062378) (lf 213303) (lf 213303))) (node (node (lf 15480339) (lf 13218338596888) (lf 15480339) (lf 15480339)) (node (lf 33738290859) (lf 34156402732) (lf 33738290859) (lf 33738290859)) (node (lf 117445) (lf 8313701114325004) (lf 117445) (lf 117445)) (lf 26222862352))) (node (node (node (lf 9802355207) (lf 30115984442) (lf 9802355207) (lf 9802355207)) (node (lf 5513169417) (lf 30111983644) (lf 5513169417) (lf 5513169417)) (node (lf 54892229) (lf 33344812090) (lf 54892229) (lf 54892229)) (node (lf 13096641922902068) (lf 8315214016566292) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 10877042234502) (lf 11564211523600) (lf 10877042234502) (lf 10877042234502)) (node (lf 8316454742348964) (lf 15417363425310) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 32939281045) (lf 28369296398) (lf 32939281045) (lf 32939281045)) (node (lf 198933) (lf 8315216164049956) (lf 198933) (lf 198933))) (node (node (lf 28628560517) (lf 25809664024) (lf 28628560517) (lf 28628560517)) (node (lf 25414690469) (lf 15421661030440) (lf 25414690469) (lf 25414690469)) (node (lf 24422941) (lf 12938087766024) (lf 24422941) (lf 24422941)) (node (lf 209221) (lf 8601228238968880) (lf 209221) (lf 209221))) (node (node (lf 19666394952718) (lf 17067434603544) (lf 19666394952718) (lf 19666394952718)) (node (lf 66945723) (lf 58818606) (lf 66945723) (lf 66945723)) (node (lf 62770855) (lf 6204150601765900) (lf 62770855) (lf 62770855)) (lf 24201947164)))) (node (node (node (node (lf 83591) (lf 30107581470) (lf 83591) (lf 83591)) (node (lf 15418974878872) (lf 34150101016) (lf 15418974878872) (lf 15418974878872)) (node (lf 102083) (lf 7260786652640308) (lf 102083) (lf 102083)) (node (lf 62772939) (lf 16243066198028) (lf 62772939) (lf 62772939))) (node (node (lf 7047339141565572) (lf 33341670996) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 7931189803) (lf 14595394670620) (lf 7931189803) (lf 7931189803)) (node (lf 16247379036300) (lf 15421669419080) (lf 16247379036300) (lf 16247379036300)) (node (lf 66973415) (lf 16792824113172) (lf 66973415) (lf 66973415))) (node (node (lf 9575653213214728) (lf 12526286298128) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 6589010449) (lf 17070120541214) (lf 6589010449) (lf 6589010449)) (node (lf 108183) (lf 29973573668) (lf 108183) (lf 108183)) (node (lf 198949) (lf 16792828307492) (lf 198949) (lf 198949))) (node (node (lf 48049799) (lf 6415121007530008) (lf 48049799) (lf 48049799)) (node (lf 10915271776429094) (lf 7471616935095340) (lf 10915271776429094) (lf 10915271776429094)) (node (lf 58983) (lf 7329775102217224) (lf 58983) (lf 58983)) (node (lf 217431) (lf 16383202090064) (lf 217431) (lf 217431)))) (node (node (node (lf 18098693) (lf 24470383662) (lf 18098693) (lf 18098693)) (node (lf 5263726380768838660) (lf 12529507520540) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 54365831) (lf 33344809012) (lf 54365831) (lf 54365831)) (node (lf 12885122300288046) (lf 12113701527566) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 44906123) (lf 7469551592681488) (lf 44906123) (lf 44906123)) (node (lf 14642600491) (lf 6415121812836382) (lf 14642600491) (lf 14642600491)) (node (lf 10892382737) (lf 15346490689544) (lf 10892382737) (lf 10892382737)) (node (lf 66975479) (lf 12117486886954) (lf 66975479) (lf 66975479))) (node (node (lf 23798817417) (lf 15417628191760) (lf 23798817417) (lf 23798817417)) (node (lf 25816289424) (lf 17477876602920) (lf 25816289424) (lf 25816289424)) (node (lf 59093705) (lf 14523744937002) (lf 59093705) (lf 59093705)) (node (lf 216365) (lf 12942928535594) (lf 216365) (lf 216365))) (node (node (lf 29165431433) (lf 7470927055968280) (lf 29165431433) (lf 29165431433)) (node (lf 10981448363298840) (lf 15420051460140) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 124579) (lf 16792820967432) (lf 124579) (lf 124579)) (lf 199555))) (node (node (node (lf 10231303) (lf 33333265972) (lf 10231303) (lf 10231303)) (node (lf 5299825134215644166) (lf 24441805852) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 52791945) (lf 34156407862) (lf 52791945) (lf 52791945)) (node (lf 41521) (lf 6274108103346196) (lf 41521) (lf 41521))) (node (node (lf 73231) (lf 34129066000) (lf 73231) (lf 73231)) (node (lf 31855040141) (lf 17065557121054) (lf 31855040141) (lf 31855040141)) (node (lf 109267) (lf 28369295372) (lf 109267) (lf 109267)) (node (lf 206089) (lf 31717382200) (lf 206089) (lf 206089))) (node (node (lf 47003283) (lf 15421654738960) (lf 47003283) (lf 47003283)) (node (lf 92725) (lf 7471616398224424) (lf 92725) (lf 92725)) (node (lf 113355) (lf 58554424) (lf 113355) (lf 113355)) (node (lf 205113) (lf 12255703884848) (lf 205113) (lf 205113))) (node (node (lf 49100435) (lf 17478946154520) (lf 49100435) (lf 49100435)) (node (lf 65894059) (lf 30111983662) (lf 65894059) (lf 65894059)) (node (lf 62245541) (lf 12116139466764) (lf 62245541) (lf 62245541)) (lf 34142494736))) (node (node (node (lf 9808654857) (lf 26894762056) (lf 9808654857) (lf 9808654857)) (node (lf 7663276581) (lf 25817541660) (lf 7663276581) (lf 7663276581)) (node (lf 53316237) (lf 14595422988360) (lf 53316237) (lf 53316237)) (node (lf 33484556981) (lf 12942922768404) (lf 33484556981) (lf 33484556981))) (node (node (lf 14177456430726) (lf 7048438636105744) (lf 14177456430726) (lf 14177456430726)) (node (lf 8316454742345868) (lf 13218608606238) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 8599858840176788) (lf 16247765915668) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 214297) (lf 12942926962724) (lf 214297) (lf 214297))) (node (node (lf 14588969297028) (lf 34131163160) (lf 14588969297028) (lf 14588969297028)) (node (lf 32930883237) (lf 34156400680) (lf 32930883237) (lf 32930883237)) (node (lf 113365) (lf 12938356202504) (lf 113365) (lf 113365)) (node (lf 216393) (lf 16379155083314) (lf 216393) (lf 216393))) (node (node (lf 42286735) (lf 14594338760728) (lf 42286735) (lf 42286735)) (node (lf 49114783) (lf 30117236782) (lf 49114783) (lf 49114783)) (node (lf 65392297) (lf 8315212942824460) (lf 65392297) (lf 65392297)) (lf 50415132))))) (node (node (node (node (node (lf 5639) (lf 65111580) (lf 5639) (lf 5639)) (node (lf 25946308249) (lf 7472851201331224) (lf 25946308249) (lf 25946308249)) (node (lf 34141729950) (lf 33341614126) (lf 34141729950) (lf 34141729950)) (node (lf 33346406568) (lf 8315625259687948) (lf 33346406568) (lf 33346406568))) (node (node (lf 4758337233298133508) (lf 58818723) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 23800925861) (lf 25818592284) (lf 23800925861) (lf 23800925861)) (node (lf 58040973) (lf 30118871118) (lf 58040973) (lf 58040973)) (node (lf 17075377121460) (lf 12943191204884) (lf 17075377121460) (lf 17075377121460))) (node (node (lf 10876100109) (lf 17477333438480) (lf 10876100109) (lf 10876100109)) (node (lf 14911036967) (lf 13219145479198) (lf 14911036967) (lf 14911036967)) (node (lf 60999) (lf 29977296946) (lf 60999) (lf 60999)) (node (lf 212253) (lf 7330603494040612) (lf 212253) (lf 212253))) (node (node (lf 77335) (lf 6414433812757528) (lf 77335) (lf 77335)) (node (lf 32930876053) (lf 13766999694380) (lf 32930876053) (lf 32930876053)) (node (lf 130783) (lf 8384069322156040) (lf 130783) (lf 130783)) (node (lf 215375) (lf 16792831977522) (lf 215375) (lf 215375)))) (node (node (node (lf 83603) (lf 12804414010408) (lf 83603) (lf 83603)) (node (lf 22051) (lf 12390725860380) (lf 22051) (lf 22051)) (node (lf 11406619796866052) (lf 14182029237300) (lf 11406619796866052) (lf 11406619796866052)) (node (lf 121453) (lf 12939163084814) (lf 121453) (lf 121453))) (node (node (lf 71179) (lf 66711747) (lf 71179) (lf 71179)) (node (lf 5372024291182003210) (lf 30118812700) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 6020685853485730830) (lf 15421670991950) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 128635) (lf 12254120535076) (lf 128635) (lf 128635))) (node (node (lf 23794622089) (lf 33323768848) (lf 23794622089) (lf 23794622089)) (node (lf 12868113) (lf 33344797726) (lf 12868113) (lf 12868113)) (node (lf 102039) (lf 16385209064484) (lf 102039) (lf 102039)) (node (lf 208165) (lf 8315628749348902) (lf 208165) (lf 208165))) (node (node (lf 11960332821) (lf 7470652178059288) (lf 11960332821) (lf 11960332821)) (node (lf 64843443) (lf 7049679344792620) (lf 64843443) (lf 64843443)) (node (lf 124645) (lf 7330462296989704) (lf 124645) (lf 124645)) (lf 220075))) (node (node (node (lf 51712645) (lf 66684462) (lf 51712645) (lf 51712645)) (node (lf 24337795717) (lf 34135363612) (lf 24337795717) (lf 24337795717)) (node (lf 11964549641) (lf 17067442467894) (lf 11964549641) (lf 11964549641)) (node (lf 32139496654) (lf 16243066722318) (lf 32139496654) (lf 32139496654))) (node (node (lf 3896777221) (lf 11564209944592) (lf 3896777221) (lf 3896777221)) (node (lf 14642600485) (lf 15415752806430) (lf 14642600485) (lf 14642600485)) (node (lf 54894225) (lf 29979906056) (lf 54894225) (lf 54894225)) (node (lf 199555) (lf 16378094476330) (lf 199555) (lf 199555))) (node (node (lf 7329364009621640) (lf 15418165064720) (lf 7329364009621640) (lf 7329364009621640)) (node (lf 5514450355327091730) (lf 30108834856) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 65385113) (lf 16246161070122) (lf 65385113) (lf 65385113)) (node (lf 203057) (lf 8315766725174314) (lf 203057) (lf 203057))) (node (node (lf 14864921996424) (lf 12527360039960) (lf 14864921996424) (lf 14864921996424)) (node (lf 11056284544029722) (lf 17070124211244) (lf 11056284544029722) (lf 11056284544029722)) (node (lf 28625477) (lf 11014211902476) (lf 28625477) (lf 28625477)) (lf 221565))) (node (node (node (lf 39657095) (lf 14592999467062) (lf 39657095) (lf 39657095)) (node (lf 15829951401634) (lf 58743836) (lf 15829951401634) (lf 15829951401634)) (node (lf 104011) (lf 33336423482) (lf 104011) (lf 104011)) (node (lf 65923827) (lf 8596276678510612) (lf 65923827) (lf 65923827))) (node (node (lf 4866634042318787590) (lf 6414432739015696) (lf 4866634042318787590) (lf 4866634042318787590)) (node (lf 31859237549) (lf 14589757512734) (lf 31859237549) (lf 31859237549)) (node (lf 15727897157) (lf 16797519636492) (lf 15727897157) (lf 15727897157)) (node (lf 197903) (lf 32798490740) (lf 197903) (lf 197903))) (node (node (lf 11422413333) (lf 34156388368) (lf 11422413333) (lf 11422413333)) (node (lf 15717393957) (lf 15418171356200) (lf 15717393957) (lf 15717393957)) (node (lf 108235) (lf 32002373742) (lf 108235) (lf 108235)) (node (lf 219451) (lf 16241447170096) (lf 219451) (lf 219451))) (node (node (lf 19528687039508) (lf 17066897730584) (lf 19528687039508) (lf 19528687039508)) (node (lf 25953659565) (lf 33333734446) (lf 25953659565) (lf 25953659565)) (node (lf 29150759) (lf 6203738284902412) (lf 29150759) (lf 29150759)) (lf 26222866456)))) (node (node (node (node (lf 69253) (lf 12391424747550) (lf 69253) (lf 69253)) (node (lf 30249665183) (lf 7473263518194712) (lf 30249665183) (lf 30249665183)) (node (lf 50690721) (lf 6556824327711796) (lf 50690721) (lf 50690721)) (node (lf 28628523) (lf 8315762698642444) (lf 28628523) (lf 28628523))) (node (node (lf 20573393541) (lf 66684608) (lf 20573393541) (lf 20573393541)) (node (lf 44387977) (lf 34140091420) (lf 44387977) (lf 44387977)) (node (lf 62229133) (lf 33341669460) (lf 62229133) (lf 62229133)) (node (lf 126583) (lf 25271758868) (lf 126583) (lf 126583))) (node (node (lf 6581131785) (lf 6556132301101072) (lf 6581131785) (lf 6581131785)) (node (lf 14910510607) (lf 13769706606622) (lf 14910510607) (lf 14910510607)) (node (lf 111315) (lf 58554528) (lf 111315) (lf 111315)) (node (lf 220445) (lf 14315683868708) (lf 220445) (lf 220445))) (node (node (lf 40185491) (lf 7469964983286808) (lf 40185491) (lf 40185491)) (node (lf 16792832788628) (lf 13218343839788) (lf 16792832788628) (lf 16792832788628)) (node (lf 15491736383648) (lf 14315161690120) (lf 15491736383648) (lf 15491736383648)) (node (lf 212309) (lf 31993158712) (lf 212309) (lf 212309)))) (node (node (node (lf 3412485) (lf 25814976044) (lf 3412485) (lf 3412485)) (node (lf 87715) (lf 14589757504540) (lf 87715) (lf 87715)) (node (lf 55937669) (lf 34141726772) (lf 55937669) (lf 55937669)) (node (lf 62248621) (lf 25274948622) (lf 62248621) (lf 62248621))) (node (node (lf 11279883) (lf 6062176698642448) (lf 11279883) (lf 11279883)) (node (lf 16105367230114) (lf 33341614108) (lf 16105367230114) (lf 16105367230114)) (node (lf 32132402831) (lf 33344825428) (lf 32132402831) (lf 32132402831)) (node (lf 66975419) (lf 16239850215460) (lf 66975419) (lf 66975419))) (node (node (lf 28097979023) (lf 13218336499728) (lf 28097979023) (lf 28097979023)) (node (lf 23801975441) (lf 6345029288220712) (lf 23801975441) (lf 23801975441)) (node (lf 23374409) (lf 15348109172774) (lf 23374409) (lf 23374409)) (node (lf 208167) (lf 13494293923878) (lf 208167) (lf 208167))) (node (node (lf 5047131659050690568) (lf 11840163174424) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 16929599868054) (lf 13769710276652) (lf 16929599868054) (lf 16929599868054)) (node (lf 124647) (lf 7330599735944200) (lf 124647) (lf 124647)) (lf 209263))) (node (node (node (lf 43330181) (lf 25817024052) (lf 43330181) (lf 43330181)) (node (lf 8033879178167428) (lf 13766999693340) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 28104298181) (lf 33336421430) (lf 28104298181) (lf 28104298181)) (node (lf 56941) (lf 12253580518420) (lf 56941) (lf 56941))) (node (node (lf 9432439139080708) (lf 12526286288912) (lf 9432439139080708) (lf 9432439139080708)) (node (lf 23801976485) (lf 6345027946043422) (lf 23801976485) (lf 23801976485)) (node (lf 59089609) (lf 16385201724424) (lf 59089609) (lf 59089609)) (node (lf 203659) (lf 16241460828208) (lf 203659) (lf 203659))) (node (node (lf 7330465535301768) (lf 14594336663568) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 32662973107) (lf 7049266491058216) (lf 32662973107) (lf 32662973107)) (node (lf 42571) (lf 16795916888106) (lf 42571) (lf 42571)) (node (lf 214325) (lf 16790399774762) (lf 214325) (lf 214325))) (node (node (lf 7616019) (lf 33325866008) (lf 7616019) (lf 7616019)) (node (lf 65895099) (lf 17483246381100) (lf 65895099) (lf 65895099)) (node (lf 26511909) (lf 6273007517968396) (lf 26511909) (lf 26511909)) (lf 12391421077520))) (node (node (node (lf 52252295) (lf 26222883898) (lf 52252295) (lf 52252295)) (node (lf 86569) (lf 12805997094940) (lf 86569) (lf 86569)) (node (lf 104075) (lf 17070127881274) (lf 104075) (lf 104075)) (node (lf 125557) (lf 6274520420209684) (lf 125557) (lf 125557))) (node (node (lf 27821153927) (lf 17063674395664) (lf 27821153927) (lf 27821153927)) (node (lf 31855037069) (lf 6415946446563358) (lf 31855037069) (lf 31855037069)) (node (lf 6128983214411523092) (lf 15347297571854) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 215313) (lf 6274522567693348) (lf 215313) (lf 215313))) (node (node (lf 24333593235) (lf 12389920552984) (lf 24333593235) (lf 24333593235)) (node (lf 15718443541) (lf 34141720616) (lf 15718443541) (lf 15718443541)) (node (lf 128667) (lf 16799286225004) (lf 128667) (lf 128667)) (node (lf 202053) (lf 16243075635248) (lf 202053) (lf 202053))) (node (node (lf 81439) (lf 7260782894543896) (lf 81439) (lf 81439)) (node (lf 25819441324) (lf 26893914158) (lf 25819441324) (lf 25819441324)) (node (lf 118471) (lf 8314800625960972) (lf 118471) (lf 118471)) (lf 30115967000)))) (node (node (node (node (lf 99973) (lf 25812614174) (lf 99973) (lf 99973)) (node (lf 30249665169) (lf 17070924277784) (lf 30249665169) (lf 30249665169)) (node (lf 35395) (lf 17479221931060) (lf 35395) (lf 35395)) (node (lf 62248651) (lf 16786373242892) (lf 62248651) (lf 62248651))) (node (node (lf 27017945737) (lf 34145404494) (lf 27017945737) (lf 27017945737)) (node (lf 46486153) (lf 58818588) (lf 46486153) (lf 46486153)) (node (lf 16245766850700) (lf 66711744) (lf 16245766850700) (lf 16245766850700)) (node (lf 65400503) (lf 14318922932244) (lf 65400503) (lf 65400503))) (node (node (lf 9575649051678728) (lf 17065553451024) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 90673) (lf 34141715486) (lf 90673) (lf 90673)) (node (lf 111255) (lf 15347303339044) (lf 111255) (lf 111255)) (node (lf 217375) (lf 14318927126564) (lf 217375) (lf 217375))) (node (node (lf 41758355) (lf 6063277284020248) (lf 41758355) (lf 41758355)) (node (lf 7395364375) (lf 17478951397420) (lf 7395364375) (lf 7395364375)) (node (lf 54885) (lf 7329637663262728) (lf 54885) (lf 54885)) (node (lf 221525) (lf 16244152522820) (lf 221525) (lf 221525)))) (node (node (node (lf 9705989) (lf 30115977260) (lf 9705989) (lf 9705989)) (node (lf 5262036981152760836) (lf 11842310131740) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 54366919) (lf 15420858866740) (lf 54366919) (lf 54366919)) (node (lf 29152847) (lf 11426506755086) (lf 29152847) (lf 29152847))) (node (node (lf 53287563) (lf 13214578389008) (lf 53287563) (lf 53287563)) (node (lf 88621) (lf 6063278089326622) (lf 88621) (lf 88621)) (node (lf 8389164117101710) (lf 28364553770) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 60013) (lf 22322114598) (lf 60013) (lf 60013))) (node (node (lf 23798817421) (lf 17478944057360) (lf 23798817421) (lf 23798817421)) (node (lf 25816291496) (lf 7470929203451944) (lf 25816291496) (lf 25816291496)) (node (lf 56994505) (lf 16385209588774) (lf 56994505) (lf 56994505)) (node (lf 199979) (lf 16792828831782) (lf 199979) (lf 199979))) (node (node (lf 20574972553) (lf 13217264850968) (lf 20574972553) (lf 20574972553)) (node (lf 7664325145) (lf 33336416300) (lf 7664325145) (lf 7664325145)) (node (lf 120515) (lf 14318919786504) (lf 120515) (lf 120515)) (lf 205173))) (node (node (node (lf 69127) (lf 14592731031604) (lf 69127) (lf 69127)) (node (lf 7394316839) (lf 33331107868) (lf 7394316839) (lf 7394316839)) (node (lf 54891205) (lf 15421664700470) (lf 54891205) (lf 54891205)) (node (lf 55889) (lf 16789066016788) (lf 55889) (lf 55889))) (node (node (lf 45425293) (lf 14587878455312) (lf 45425293) (lf 45425293)) (node (lf 25412589221) (lf 7259821627168798) (lf 25412589221) (lf 25412589221)) (node (lf 15421268398224) (lf 15346760174604) (lf 15421268398224) (lf 15421268398224)) (node (lf 198921) (lf 14317583900722) (lf 198921) (lf 198921))) (node (node (lf 40708755) (lf 17481628422160) (lf 40708755) (lf 40708755)) (node (lf 8527149196461202) (lf 17478950348840) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 63003) (lf 29979926576) (lf 63003) (lf 63003)) (node (lf 214327) (lf 16380513016874) (lf 214327) (lf 214327))) (node (node (lf 41760403) (lf 7471476811786264) (lf 41760403) (lf 41760403)) (node (lf 49112747) (lf 12531118139438) (lf 49112747) (lf 49112747)) (node (lf 117413) (lf 8595176093132812) (lf 117413) (lf 117413)) (lf 14182422453264))) (node (node (node (lf 5509489161) (lf 33337209914) (lf 5509489161) (lf 5509489161)) (node (lf 7663276583) (lf 33333209116) (lf 7663276583) (lf 7663276583)) (node (lf 62235339) (lf 34150118458) (lf 62235339) (lf 62235339)) (node (lf 33484564181) (lf 8596688995374100) (lf 33484564181) (lf 33484564181))) (node (node (lf 7258857692533894) (lf 6344751189086224) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 8315629705185420) (lf 17066630866974) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 8600134121530564) (lf 16247764342798) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 202005) (lf 8596691142857764) (lf 202005) (lf 202005))) (node (node (lf 28635902613) (lf 14588952197144) (lf 28635902613) (lf 28635902613)) (node (lf 25414690453) (lf 17070928472104) (lf 25414690453) (lf 25414690453)) (node (lf 47645) (lf 7327988395808776) (lf 47645) (lf 47645)) (node (lf 211273) (lf 25279623218) (lf 211273) (lf 211273))) (node (node (lf 19666394950670) (lf 17479751463960) (lf 19666394950670) (lf 19666394950670)) (node (lf 50687647) (lf 65110062) (lf 50687647) (lf 50687647)) (node (lf 64868007) (lf 6274519346467852) (lf 64868007) (lf 64868007)) (lf 26219669532)))) (node (node (node (node (lf 99975) (lf 30115970078) (lf 99975) (lf 99975)) (node (lf 15418974878864) (lf 34156392472) (lf 15418974878864) (lf 15418974878864)) (node (lf 104131) (lf 15418174501940) (lf 104131) (lf 104131)) (node (lf 62772907) (lf 16380505152524) (lf 62772907) (lf 62772907))) (node (node (lf 7048438653193348) (lf 34146977364) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 14376785419) (lf 30117236764) (lf 14376785419) (lf 14376785419)) (node (lf 106063) (lf 17070936860744) (lf 106063) (lf 106063)) (node (lf 66973367) (lf 8601224480872468) (lf 66973367) (lf 66973367))) (node (node (lf 19499129481) (lf 12801165253648) (lf 19499129481) (lf 19499129481)) (node (lf 12869161) (lf 17482437401630) (lf 12869161) (lf 12869161)) (node (lf 114375) (lf 28369307684) (lf 114375) (lf 114375)) (node (lf 199973) (lf 11704605889574) (lf 199973) (lf 199973))) (node (node (lf 6414433838244998) (lf 6555858496933912) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 10915271776429078) (lf 15417635531820) (lf 10915271776429078) (lf 10915271776429078)) (node (lf 58987) (lf 12942114313224) (lf 58987) (lf 58987)) (node (lf 218455) (lf 16386960186476) (lf 218455) (lf 218455)))) (node (node (node (lf 18106885) (lf 25007256622) (lf 18106885) (lf 18106885)) (node (lf 5263726381305709572) (lf 12804386476060) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 8106588688450694) (lf 34150115380) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 34288293583) (lf 12942921195534) (lf 34288293583) (lf 34288293583))) (node (node (lf 53302923) (lf 15413601644560) (lf 53302923) (lf 53302923)) (node (lf 6051088909) (lf 6555859302240286) (lf 6051088909) (lf 6051088909)) (node (lf 21274129) (lf 14522662278152) (lf 21274129) (lf 21274129)) (node (lf 66975471) (lf 12254925841450) (lf 66975471) (lf 66975471))) (node (node (lf 28093784713) (lf 17066895633424) (lf 28093784713) (lf 28093784713)) (node (lf 13217941246096) (lf 12392068045864) (lf 13217941246096) (lf 13217941246096)) (node (lf 65389273) (lf 28364533802) (lf 65389273) (lf 65389273)) (node (lf 216367) (lf 8315629286219818) (lf 216367) (lf 216367))) (node (node (lf 29167530633) (lf 15416288106520) (lf 29167530633) (lf 29167530633)) (node (lf 21448140804120) (lf 17069318901804) (lf 21448140804120) (lf 21448140804120)) (node (lf 100003) (lf 7331836686534664) (lf 100003) (lf 100003)) (lf 201607))) (node (node (node (lf 37556871) (lf 34142513204) (lf 37556871) (lf 37556871)) (node (lf 5299825683971458054) (lf 24979725340) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 56992457) (lf 13769713946682) (lf 56992457) (lf 56992457)) (node (lf 25303559741488) (lf 11289873106964) (lf 25303559741488) (lf 25303559741488))) (node (node (lf 6316368399) (lf 5921851526102032) (lf 6316368399) (lf 6316368399)) (node (lf 25413638821) (lf 17477873981470) (lf 25413638821) (lf 25413638821)) (node (lf 108227) (lf 29979908108) (lf 108227) (lf 108227)) (node (lf 198925) (lf 26356039748) (lf 198925) (lf 198925))) (node (node (lf 7400970914441363) (lf 17070922180624) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 7664330277) (lf 15417634483240) (lf 7664330277) (lf 7664330277)) (node (lf 128733) (lf 28371417156) (lf 128733) (lf 128733)) (node (lf 210235) (lf 12943198544944) (lf 210235) (lf 210235))) (node (node (lf 49100427) (lf 6556820569615384) (lf 49100427) (lf 49100427)) (node (lf 8809037429298330) (lf 33333209134) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 64342725) (lf 25274947596) (lf 64342725) (lf 64342725)) (lf 11222520970264))) (node (node (node (lf 4757210232804084740) (lf 27699267150) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 6587435529) (lf 13768341875740) (lf 6587435529) (lf 6587435529)) (node (lf 62232205) (lf 30117298248) (lf 62232205) (lf 62232205)) (node (lf 33484548789) (lf 8315626333429780) (lf 33484548789) (lf 33484548789))) (node (node (lf 14177456166022) (lf 7259544870211600) (lf 14177456166022) (lf 14177456166022)) (node (lf 6589011495) (lf 7471615056047134) (lf 6589011495) (lf 6589011495)) (node (lf 8600133718083732) (lf 29973626916) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 217369) (lf 8315628480913444) (lf 217369) (lf 217369))) (node (node (lf 14592728181394) (lf 5921852599843864) (lf 14592728181394) (lf 14592728181394)) (node (lf 32930883221) (lf 12392604916780) (lf 32930883221) (lf 32930883221)) (node (lf 48719) (lf 7328125834763272) (lf 48719) (lf 48719)) (node (lf 218441) (lf 16791473516594) (lf 218441) (lf 218441))) (node (node (lf 41760399) (lf 30115180568) (lf 41760399) (lf 41760399)) (node (lf 66942647) (lf 14596199980078) (lf 66942647) (lf 66942647)) (node (lf 65391305) (lf 8596687921632268) (lf 65391305) (lf 65391305)) (lf 51216412))))) (node (node (node (node (node (lf 9735) (lf 66684444) (lf 9735) (lf 9735)) (node (lf 30241275545) (lf 15420046217240) (lf 30241275545) (lf 30241275545)) (node (lf 34141727902) (lf 65126446) (lf 34141727902) (lf 34141727902)) (node (lf 30929948840) (lf 8597100238495756) (lf 30929948840) (lf 30929948840))) (node (node (lf 20573393543) (lf 58820288) (lf 20573393543) (lf 20573393543)) (node (lf 44388005) (lf 13768878748700) (lf 44388005) (lf 44388005)) (node (lf 62235277) (lf 33340096590) (lf 62235277) (lf 62235277)) (node (lf 8742593090398388) (lf 7330601346556948) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 6581132809) (lf 11839089432592) (lf 6581132809) (lf 6581132809)) (node (lf 14911036943) (lf 15418168734750) (lf 14911036943) (lf 14911036943)) (node (lf 36375) (lf 55394360) (lf 36375) (lf 36375)) (node (lf 215325) (lf 8315765919867940) (lf 215325) (lf 215325))) (node (node (lf 8139287) (lf 6555171302161432) (lf 8139287) (lf 8139287)) (node (lf 12943601780884) (lf 14179318127660) (lf 12943601780884) (lf 12943601780884)) (node (lf 114335) (lf 12116138418184) (lf 114335) (lf 114335)) (node (lf 216399) (lf 8601228507404338) (lf 216399) (lf 216399)))) (node (node (node (lf 99987) (lf 26222874664) (lf 99987) (lf 99987)) (node (lf 26147) (lf 12528165338140) (lf 26147) (lf 26147)) (node (lf 55939781) (lf 14594346100788) (lf 55939781) (lf 55939781)) (node (lf 55909) (lf 12116139991054) (lf 55909) (lf 55909))) (node (node (lf 3938827) (lf 10464695169040) (lf 3938827) (lf 3938827)) (node (lf 31590275755) (lf 33340038172) (lf 31590275755) (lf 31590275755)) (node (lf 32132931275) (lf 17483255294030) (lf 32132931275) (lf 32132931275)) (node (lf 63035) (lf 22053679140) (lf 63035) (lf 63035))) (node (node (lf 28089589385) (lf 34129075216) (lf 28089589385) (lf 28089589385)) (node (lf 12866065) (lf 34150104094) (lf 12866065) (lf 12866065)) (node (lf 126615) (lf 14522670142502) (lf 126615) (lf 126615)) (node (lf 197927) (lf 12254361707558) (lf 197927) (lf 197927))) (node (node (lf 9855475836790792) (lf 15415751233560) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 33199842983) (lf 7471891813004332) (lf 33199842983) (lf 33199842983)) (node (lf 117443) (lf 8315624722817032) (lf 117443) (lf 117443)) (lf 200035))) (node (node (node (lf 39131781) (lf 12806024623156) (lf 39131781) (lf 39131781)) (node (lf 30783394469) (lf 12530044393500) (lf 30783394469) (lf 30783394469)) (node (lf 5911824443228325896) (lf 17479759328310) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 34154075342) (lf 16380505676814) (lf 34154075342) (lf 34154075342))) (node (node (lf 6047408653) (lf 11839088900112) (lf 6047408653) (lf 6047408653)) (node (lf 14642600461) (lf 17065020248094) (lf 14642600461) (lf 14642600461)) (node (lf 30253883081) (lf 14527762571272) (lf 30253883081) (lf 30253883081)) (node (lf 199939) (lf 12255731147824) (lf 199939) (lf 199939))) (node (node (lf 7330463521249416) (lf 17067432506384) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 5516420955310679586) (lf 33330060328) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 47691) (lf 16247771682858) (lf 47691) (lf 47691)) (node (lf 197939) (lf 8597241703982122) (lf 197939) (lf 197939))) (node (node (lf 14864921995400) (lf 12802238995480) (lf 14864921995400) (lf 14864921995400)) (node (lf 49641139) (lf 17482441071660) (lf 49641139) (lf 49641139)) (node (lf 28625445) (lf 12938357251084) (lf 28625445) (lf 28625445)) (lf 211867))) (node (node (node (lf 43851399) (lf 30112564790) (lf 43851399) (lf 43851399)) (node (lf 15828072088710) (lf 65035292) (lf 15828072088710) (lf 15828072088710)) (node (lf 20747787) (lf 34141729850) (lf 20747787) (lf 20747787)) (node (lf 64349875) (lf 6203876797598740) (lf 64349875) (lf 64349875))) (node (node (lf 4866635141830415366) (lf 13215383698448) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 31856089741) (lf 30106213406) (lf 31856089741) (lf 31856089741)) (node (lf 12504566293) (lf 15346492262414) (lf 12504566293) (lf 12504566293)) (node (lf 206095) (lf 5992772710976548) (lf 206095) (lf 206095))) (node (node (lf 11422415381) (lf 10878086297624) (lf 11422415381) (lf 11422415381)) (node (lf 15717393941) (lf 17067438797864) (lf 15717393941) (lf 15717393941)) (node (lf 128723) (lf 16247778498628) (lf 128723) (lf 128723)) (node (lf 209815) (lf 16791205081136) (lf 209815) (lf 209815))) (node (node (lf 19528687039500) (lf 17479214591000) (lf 19528687039500) (lf 19528687039500)) (node (lf 25819444404) (lf 34139040814) (lf 25819444404) (lf 25819444404)) (node (lf 31247911) (lf 6274107029604364) (lf 31247911) (lf 31247911)) (lf 14182424550424)))) (node (node (node (node (lf 71301) (lf 13424498599966) (lf 71301) (lf 71301)) (node (lf 25946305169) (lf 15420851526680) (lf 25946305169) (lf 25946305169)) (node (lf 50684577) (lf 13218614373428) (lf 50684577) (lf 50684577)) (node (lf 29152811) (lf 8597237677450252) (lf 29152811) (lf 29152811))) (node (node (lf 22720877189) (lf 14596229081166) (lf 22720877189) (lf 22720877189)) (node (lf 23800924809) (lf 26893914140) (lf 23800924809) (lf 23800924809)) (node (lf 62241421) (lf 34146975828) (lf 62241421) (lf 62241421)) (node (lf 65400563) (lf 14313536385044) (lf 65400563) (lf 65400563))) (node (node (lf 10876099081) (lf 13217262753808) (lf 10876099081) (lf 10876099081)) (node (lf 14910508559) (lf 14182023470110) (lf 14910508559) (lf 14910508559)) (node (lf 114393) (lf 32002359406) (lf 114393) (lf 114393)) (node (lf 210207) (lf 16239836557348) (lf 210207) (lf 210207))) (node (node (lf 41759383) (lf 15414409051160) (lf 41759383) (lf 41759383)) (node (lf 93751) (lf 7049267027929132) (lf 93751) (lf 93751)) (node (lf 15491736379552) (lf 16239307053064) (lf 15491736379552) (lf 15491736379552)) (node (lf 214357) (lf 32798468152) (lf 214357) (lf 214357)))) (node (node (node (lf 9703941) (lf 26222876716) (lf 9703941) (lf 9703941)) (node (lf 91811) (lf 30106205212) (lf 91811) (lf 91811)) (node (lf 8036632260609156) (lf 7472854959427636) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62245549) (lf 16376747580430) (lf 62245549) (lf 62245549))) (node (node (lf 37558923) (lf 10464699887632) (lf 37558923) (lf 37558923)) (node (lf 16103487915146) (lf 65126428) (lf 16103487915146) (lf 16103487915146)) (node (lf 8389164252632262) (lf 34150131796) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 65922747) (lf 11704633152550) (lf 65922747) (lf 65922747))) (node (node (lf 21647137417) (lf 7471475738044432) (lf 21647137417) (lf 21647137417)) (node (lf 25950509713) (lf 6415398032922664) (lf 25950509713) (lf 25950509713)) (node (lf 23374361) (lf 29974097958) (lf 23374361) (lf 23374361)) (node (lf 211241) (lf 14318927650854) (lf 211241) (lf 211241))) (node (node (lf 9857679021583368) (lf 6345027140737048) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 7664855593) (lf 14182027140140) (lf 7664855593) (lf 7664855593)) (node (lf 118467) (lf 25268613128) (lf 118467) (lf 118467)) (lf 216433))) (node (node (node (lf 51718789) (lf 26222880820) (lf 51718789) (lf 51718789)) (node (lf 8034428933981316) (lf 14179318126620) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 52793029) (lf 34141727798) (lf 52793029) (lf 52793029)) (node (lf 29153841) (lf 21513662484) (lf 29153841) (lf 29153841))) (node (node (lf 23257750155) (lf 12801165244432) (lf 23257750155) (lf 23257750155)) (node (lf 25413638827) (lf 6556134180149278) (lf 25413638827) (lf 25413638827)) (node (lf 54891153) (lf 15343538936844) (lf 54891153) (lf 54891153)) (node (lf 205711) (lf 16378899782704) (lf 205711) (lf 205711))) (node (node (lf 75283) (lf 30115176464) (lf 75283) (lf 75283)) (node (lf 32664021683) (lf 7471478959269928) (lf 32664021683) (lf 32664021683)) (node (lf 42523) (lf 28366106672) (lf 42523) (lf 42523)) (node (lf 219445) (lf 13494294972458) (lf 219445) (lf 219445))) (node (node (lf 15481371) (lf 34131172376) (lf 15481371) (lf 15481371)) (node (lf 25416263339) (lf 33344804908) (lf 25416263339) (lf 25416263339)) (node (lf 121573) (lf 10189287729164) (lf 121573) (lf 121573)) (lf 12528860032016))) (node (node (node (lf 6977933276680327) (lf 14182433463354) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 6587436581) (lf 25817016348) (lf 6587436581) (lf 6587436581)) (node (lf 61710027) (lf 15421665749050) (lf 61710027) (lf 61710027)) (node (lf 30722645) (lf 11702189970452) (lf 30722645) (lf 30722645))) (node (node (lf 27824824975) (lf 17475991256080) (lf 27824824975) (lf 27824824975)) (node (lf 31859235469) (lf 6556683935967262) (lf 31859235469) (lf 31859235469)) (node (lf 32940337813) (lf 14523469160462) (lf 32940337813) (lf 32940337813)) (node (lf 216337) (lf 11704337454116) (lf 216337) (lf 216337))) (node (node (lf 28628560531) (lf 12527360030744) (lf 28628560531) (lf 28628560531)) (node (lf 15717386773) (lf 17069317853224) (lf 15717386773) (lf 15717386773)) (node (lf 8811378329097370) (lf 11013942417416) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 204101) (lf 16380514589744) (lf 204101) (lf 204101))) (node (node (lf 10069194215795726) (lf 7471889128649752) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 50689719) (lf 27699223598) (lf 50689719) (lf 50689719)) (node (lf 118439) (lf 8596275604768780) (lf 118439) (lf 118439)) (lf 33337192472)))) (node (node (node (node (lf 71303) (lf 26222869534) (lf 71303) (lf 71303)) (node (lf 13215790084240) (lf 17483241138200) (lf 13215790084240) (lf 13215790084240)) (node (lf 38467) (lf 13219151246388) (lf 38467) (lf 38467)) (node (lf 62248619) (lf 13494287108108) (lf 62248619) (lf 62248619))) (node (node (lf 27022140041) (lf 30120429140) (lf 27022140041) (lf 27022140041)) (node (lf 12117354301576) (lf 65110044) (lf 12117354301576) (lf 12117354301576)) (node (lf 16247379039372) (lf 7473269960645704) (lf 16247379039372) (lf 16247379039372)) (node (lf 66973427) (lf 16243068295188) (lf 66973427) (lf 66973427))) (node (node (lf 9575653213215756) (lf 17477870311440) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 6589012521) (lf 17069315231774) (lf 6589012521) (lf 6589012521)) (node (lf 108231) (lf 15348108648484) (lf 108231) (lf 108231)) (node (lf 218399) (lf 16243072489508) (lf 218399) (lf 218399))) (node (node (lf 48049811) (lf 11565285265432) (lf 48049811) (lf 48049811)) (node (lf 15986353703) (lf 6556823253969964) (lf 15986353703) (lf 15986353703)) (node (lf 51779) (lf 11425701448712) (lf 51779) (lf 51779)) (node (lf 210263) (lf 16381591477316) (lf 210263) (lf 210263)))) (node (node (node (lf 18094597) (lf 34142509100) (lf 18094597) (lf 18094597)) (node (lf 5263726381306497570) (lf 22560657436) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 52792967) (lf 17070126308404) (lf 52792967) (lf 52792967)) (node (lf 29150799) (lf 12941579013134) (lf 29150799) (lf 29150799))) (node (node (lf 40705675) (lf 7047339124469776) (lf 40705675) (lf 40705675)) (node (lf 6588487205) (lf 11566090571806) (lf 6588487205) (lf 6588487205)) (node (lf 107089) (lf 15343269451784) (lf 107089) (lf 107089)) (node (lf 55901) (lf 25276530726) (lf 55901) (lf 55901))) (node (node (lf 28093784717) (lf 13218604936208) (lf 28093784717) (lf 28093784717)) (node (lf 23801712784) (lf 15416292300840) (lf 23801712784) (lf 23801712784)) (node (lf 65385173) (lf 14523476500522) (lf 65385173) (lf 65385173)) (node (lf 203051) (lf 6274935689863210) (lf 203051) (lf 203051))) (node (node (lf 21649239689) (lf 7048714587756568) (lf 21649239689) (lf 21649239689)) (node (lf 10981448363298840) (lf 34141722668) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 120483) (lf 16243065149448) (lf 120483) (lf 120483)) (lf 203659))) (node (node (node (lf 3936775) (lf 30112040500) (lf 3936775) (lf 3936775)) (node (lf 5298136284355380230) (lf 34136414236) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 28104297097) (lf 33344810038) (lf 28104297097) (lf 28104297097)) (node (lf 55857) (lf 5992633124538388) (lf 55857) (lf 55857))) (node (node (lf 45423237) (lf 30102534160) (lf 45423237) (lf 45423237)) (node (lf 23264578189) (lf 7470927861274654) (lf 23264578189) (lf 23264578189)) (node (lf 108115) (lf 14522663326732) (lf 108115) (lf 108115)) (node (lf 200969) (lf 49365048) (lf 200969) (lf 200969))) (node (node (lf 47000211) (lf 17070116871184) (lf 47000211) (lf 47000211)) (node (lf 8527424074368146) (lf 6556822717099048) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 6237280849675981850) (lf 16385212210224) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 198969) (lf 16792829880362) (lf 198969) (lf 198969))) (node (node (lf 41760395) (lf 15417361852440) (lf 41760395) (lf 41760395)) (node (lf 49112731) (lf 25817016366) (lf 49112731) (lf 49112731)) (node (lf 64346853) (lf 11291505739788) (lf 64346853) (lf 64346853)) (lf 30115962896))) (node (node (node (lf 9804456457) (lf 34142516282) (lf 9804456457) (lf 9804456457)) (node (lf 6587436553) (lf 34138515484) (lf 6587436553) (lf 6587436553)) (node (lf 54892173) (lf 34156409914) (lf 54892173) (lf 54892173)) (node (lf 33484564149) (lf 6274932737073172) (lf 33484564149) (lf 33484564149))) (node (node (lf 14175577117830) (lf 6415119933788176) (lf 14175577117830) (lf 14175577117830)) (node (lf 8316454742348940) (lf 17478947727390) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 7755433910044820) (lf 16385203297294) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 211225) (lf 6274934884556836) (lf 211225) (lf 211225))) (node (node (lf 28635900549) (lf 30104631320) (lf 28635900549) (lf 28635900549)) (node (lf 32932981427) (lf 33344802856) (lf 32932981427) (lf 32932981427)) (node (lf 59095765) (lf 11014210853896) (lf 59095765) (lf 59095765)) (node (lf 213321) (lf 14317562916914) (lf 213321) (lf 213321))) (node (node (lf 42286747) (lf 13769705033752) (lf 42286747) (lf 42286747)) (node (lf 66945719) (lf 66682926) (lf 66945719) (lf 66945719)) (node (lf 60657319) (lf 11701116228620) (lf 60657319) (lf 60657319)) (lf 24470383644)))) (node (node (node (node (lf 75403) (lf 33337195550) (lf 75403) (lf 75403)) (node (lf 15418974875792) (lf 11566088993820) (lf 15418974875792) (lf 15418974875792)) (node (lf 100933) (lf 17067441943604) (lf 100933) (lf 100933)) (node (lf 65918635) (lf 16792822016012) (lf 65918635) (lf 65918635))) (node (node (lf 7048439726935172) (lf 65126595) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 5370334616419582986) (lf 33338462236) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 14919441935) (lf 17483253721160) (lf 14919441935) (lf 14919441935)) (node (lf 65400565) (lf 11429486808100) (lf 65400565) (lf 65400565))) (node (node (lf 21647138445) (lf 25807576080) (lf 21647138445) (lf 21647138445)) (node (lf 12869137) (lf 15421658408990) (lf 12869137) (lf 12869137)) (node (lf 126687) (lf 29979920420) (lf 126687) (lf 126687)) (node (lf 202021) (lf 12942122177574) (lf 202021) (lf 202021))) (node (node (lf 78361) (lf 13216727978008) (lf 78361) (lf 78361)) (node (lf 10915271776422934) (lf 17066902973484) (lf 10915271776422934) (lf 10915271776422934)) (node (lf 6381115388755739682) (lf 7330049980126216) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 221527) (lf 16799277049964) (lf 221527) (lf 221527)))) (node (node (node (lf 37032581) (lf 50415150) (lf 37032581) (lf 37032581)) (node (lf 24338846373) (lf 25813864476) (lf 24338846373) (lf 24338846373)) (node (lf 102985) (lf 34156406836) (lf 102985) (lf 102985)) (node (lf 34288291535) (lf 12943189632014) (lf 34288291535) (lf 34288291535))) (node (node (lf 7118946179815563) (lf 17062869086224) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 14641550885) (lf 13216729550878) (lf 14641550885) (lf 14641550885)) (node (lf 21271057) (lf 15348101308424) (lf 21271057) (lf 21271057)) (node (lf 66973423) (lf 22858985514) (lf 66973423) (lf 66973423))) (node (node (lf 28097979017) (lf 17479212493840) (lf 28097979017) (lf 28097979017)) (node (lf 91699) (lf 12804386479144) (lf 91699) (lf 91699)) (node (lf 59093657) (lf 28369310762) (lf 59093657) (lf 59093657)) (node (lf 220463) (lf 8597104265027626) (lf 220463) (lf 220463))) (node (node (lf 11015690987656) (lf 17065555548184) (lf 11015690987656) (lf 11015690987656)) (node (lf 95803) (lf 17481635762220) (lf 95803) (lf 95803)) (node (lf 8530729332999330) (lf 8317823746088968) (lf 8530729332999330) (lf 8530729332999330)) (lf 211325))) (node (node (node (lf 39654023) (lf 25817597494) (lf 39654023) (lf 39654023)) (node (lf 24606232199) (lf 50355228) (lf 24606232199) (lf 24606232199)) (node (lf 54891145) (lf 14182030810170) (lf 54891145) (lf 54891145)) (node (lf 124531) (lf 12941312149524) (lf 124531) (lf 124531))) (node (node (lf 10611335695) (lf 6062589015505936) (lf 10611335695) (lf 10611335695)) (node (lf 23801973389) (lf 12390725868574) (lf 23801973389) (lf 23801973389)) (node (lf 124627) (lf 15350786721804) (lf 124627) (lf 124627)) (node (lf 199949) (lf 27966652496) (lf 199949) (lf 199949))) (node (node (lf 76309) (lf 17483239041040) (lf 76309) (lf 76309)) (node (lf 7664330261) (lf 17066901924904) (lf 7664330261) (lf 7664330261)) (node (lf 113307) (lf 31730792556) (lf 113307) (lf 113307)) (node (lf 212283) (lf 8315767530480688) (lf 212283) (lf 212283))) (node (node (lf 12803069781130) (lf 13218607033368) (lf 12803069781130) (lf 12803069781130)) (node (lf 25953662645) (lf 34138515502) (lf 25953662645) (lf 25953662645)) (node (lf 64342693) (lf 16239308101644) (lf 64342693) (lf 64342693)) (lf 12391423174680))) (node (node (node (lf 4758337232222555140) (lf 27700068430) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 7661177353) (lf 14180660309020) (lf 7661177353) (lf 7661177353)) (node (lf 62235333) (lf 33338523720) (lf 62235333) (lf 62235333)) (node (lf 32943483573) (lf 8385995078131732) (lf 32943483573) (lf 32943483573))) (node (node (lf 74257) (lf 7470651104317456) (lf 74257) (lf 74257)) (node (lf 6589011471) (lf 15417631861790) (lf 6589011471) (lf 6589011471)) (node (lf 45639) (lf 29974151206) (lf 45639) (lf 45639)) (node (lf 218393) (lf 8597103459721252) (lf 218393) (lf 218393))) (node (node (lf 7471476828873860) (lf 6062590089247768) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 25414683285) (lf 12530044394540) (lf 25414683285) (lf 25414683285)) (node (lf 48671) (lf 12939161511944) (lf 48671) (lf 48671)) (node (lf 221513) (lf 14318930796594) (lf 221513) (lf 221513))) (node (node (lf 41758351) (lf 33336406040) (lf 41758351) (lf 41758351)) (node (lf 66942623) (lf 33340038190) (lf 66942623) (lf 66942623)) (node (lf 65391273) (lf 6274931663331340) (lf 65391273) (lf 65391273)) (lf 27700010012))))) (node (node (node (node (node (lf 9739) (lf 11566791020574) (lf 9739) (lf 9739)) (node (lf 25946308241) (lf 17069313658904) (lf 25946308241) (lf 25946308241)) (node (lf 34140155038) (lf 66699310) (lf 34140155038) (lf 34140155038)) (node (lf 33346392232) (lf 12250872046604) (lf 33346392232) (lf 33346392232))) (node (node (lf 22722974343) (lf 65111744) (lf 22722974343) (lf 22722974343)) (node (lf 23800925833) (lf 30113559580) (lf 23800925833) (lf 23800925833)) (node (lf 62241477) (lf 34145402958) (lf 62241477) (lf 62241477)) (node (lf 16868812368052) (lf 8315763772384276) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 10876100105) (lf 6345026066995216) (lf 10876100105) (lf 10876100105)) (node (lf 6319525391) (lf 17067436176414) (lf 6319525391) (lf 6319525391)) (node (lf 60951) (lf 58540088) (lf 60951) (lf 60951)) (node (lf 217373) (lf 8597240898675748) (lf 217373) (lf 217373))) (node (node (lf 14430743) (lf 13215385795608) (lf 14430743) (lf 14430743)) (node (lf 16792832795812) (lf 30109883436) (lf 16792832795812) (lf 16792832795812)) (node (lf 15491736383696) (lf 21510516744) (lf 15491736383696) (lf 15491736383696)) (node (lf 221519) (lf 27966611512) (lf 221519) (lf 221519)))) (node (node (node (lf 6836920372497540) (lf 30115975208) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 84643) (lf 12803044293660) (lf 84643) (lf 84643)) (node (lf 28641168005) (lf 30115194932) (lf 28641168005) (lf 28641168005)) (node (lf 28625453) (lf 12253578945550) (lf 28625453) (lf 28625453))) (node (node (lf 7084555) (lf 5569595485728784) (lf 7084555) (lf 7084555)) (node (lf 31586604683) (lf 34145344540) (lf 31586604683) (lf 31586604683)) (node (lf 32132931271) (lf 33344822350) (lf 32132931271) (lf 32132931271)) (node (lf 66975475) (lf 25276006436) (lf 66975475) (lf 66975475))) (node (node (lf 23798817423) (lf 6415944567515152) (lf 23798817423) (lf 23798817423)) (node (lf 10699422554935312) (lf 34156395550) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 8670640303869078) (lf 15347303863334) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 200999) (lf 12943195923494) (lf 200999) (lf 200999))) (node (node (lf 9857674860046344) (lf 17065018675224) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 48058007) (lf 15418172404780) (lf 48058007) (lf 48058007)) (node (lf 117411) (lf 8385993467518984) (lf 117411) (lf 117411)) (lf 202083))) (node (node (node (lf 43326085) (lf 25817016355) (lf 43326085) (lf 43326085)) (node (lf 6345029317903492) (lf 12804923349020) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 11546531175368712) (lf 14182029761590) (lf 11546531175368712) (lf 11546531175368712)) (node (lf 34154073294) (lf 11291507836948) (lf 34154073294) (lf 34154073294))) (node (node (lf 9431338016052228) (lf 19339425808) (lf 9431338016052228) (lf 9431338016052228)) (node (lf 14641547789) (lf 17477337108510) (lf 14641547789) (lf 14641547789)) (node (lf 28105872017) (lf 15352396292104) (lf 28105872017) (lf 28105872017)) (node (lf 201607) (lf 23664291888) (lf 201607) (lf 201607))) (node (node (lf 7330465535302796) (lf 13769702936592) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 5516420680164066322) (lf 34135366696) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 63069) (lf 16383600024618) (lf 63069) (lf 63069)) (node (lf 199987) (lf 25277526058) (lf 199987) (lf 199987))) (node (node (lf 79387) (lf 25809673240) (lf 79387) (lf 79387)) (node (lf 49641131) (lf 15421662079020) (lf 49641131) (lf 49641131)) (node (lf 30722629) (lf 5991532539160588) (lf 30722629) (lf 30722629)) (lf 13420736819216))) (node (node (node (lf 52240007) (lf 30115982390) (lf 52240007) (lf 52240007)) (node (lf 8104935117636742) (lf 66608156) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 106187) (lf 15420055130170) (lf 106187) (lf 106187)) (node (lf 64874163) (lf 12941580586004) (lf 64874163) (lf 64874163))) (node (node (lf 21378702987) (lf 7469963909544976) (lf 21378702987) (lf 21378702987)) (node (lf 25412586125) (lf 33327438878) (lf 25412586125) (lf 25412586125)) (node (lf 15725791765) (lf 15346760698894) (lf 15725791765) (lf 15725791765)) (node (lf 211217) (lf 12941584780324) (lf 211217) (lf 211217))) (node (node (lf 4973805503337735172) (lf 11840162641944) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 7664323093) (lf 14182026091560) (lf 7664323093) (lf 7664323093)) (node (lf 128715) (lf 16385220598864) (lf 128715) (lf 128715)) (node (lf 222127) (lf 13494296545328) (lf 222127) (lf 222127))) (node (node (lf 9998687764228108) (lf 13219143906328) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 25819444396) (lf 25818592302) (lf 25819444396) (lf 25819444396)) (node (lf 122599) (lf 11288799365132) (lf 122599) (lf 122599)) (lf 14590446446616)))) (node (node (node (node (lf 75397) (lf 12528863702046) (lf 75397) (lf 75397)) (node (lf 30241272465) (lf 17070118968344) (lf 30241272465) (lf 30241272465)) (node (lf 25953657505) (lf 15417637628980) (lf 25953657505) (lf 25953657505)) (node (lf 62773995) (lf 25269661708) (lf 62773995) (lf 62773995))) (node (node (lf 22722974341) (lf 30118872654) (lf 22722974341) (lf 22722974341)) (node (lf 46486181) (lf 27699223580) (lf 46486181) (lf 46486181)) (node (lf 16247379039428) (lf 65126592) (lf 16247379039428) (lf 16247379039428)) (node (lf 66974455) (lf 16237689073684) (lf 66974455) (lf 66974455))) (node (node (lf 10884489741) (lf 7470925982226448) (lf 10884489741) (lf 10884489741)) (node (lf 10633245968061478) (lf 30115183646) (lf 10633245968061478) (lf 10633245968061478)) (node (lf 111303) (lf 15346766466084) (lf 111303) (lf 111303)) (node (lf 213279) (lf 16789594468388) (lf 213279) (lf 213279))) (node (node (lf 40185479) (lf 17063676492824) (lf 40185479) (lf 40185479)) (node (lf 7664854567) (lf 7260373262034988) (lf 7664854567) (lf 7664854567)) (node (lf 15491735330976) (lf 11288262494216) (lf 15491735330976) (lf 15491735330976)) (node (lf 217429) (lf 16799258171448) (lf 217429) (lf 217429)))) (node (node (node (lf 18092549) (lf 14182429793324) (lf 18092549) (lf 18092549)) (node (lf 84517) (lf 33327430684) (lf 84517) (lf 84517)) (node (lf 101959) (lf 15420053557300) (lf 101959) (lf 101959)) (node (lf 31871060140) (lf 12941310576654) (lf 31871060140) (lf 31871060140))) (node (node (lf 40704651) (lf 6414020422152208) (lf 40704651) (lf 40704651)) (node (lf 8245948021818506) (lf 66699292) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 7825252091006094) (lf 34156423252) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 65918651) (lf 12116950016038) (lf 65918651) (lf 65918651))) (node (node (lf 23794621065) (lf 15417359755280) (lf 23794621065) (lf 23794621065)) (node (lf 25950507665) (lf 6556135522326568) (lf 25950507665) (lf 25950507665)) (node (lf 23368217) (lf 28369308710) (lf 23368217) (lf 23368217)) (node (lf 219433) (lf 16243073013798) (lf 219433) (lf 219433))) (node (node (lf 9857679021582344) (lf 6415395885439000) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 7664855577) (lf 14594344003628) (lf 7664855577) (lf 7664855577)) (node (lf 118435) (lf 14311925772296) (lf 118435) (lf 118435)) (lf 218023))) (node (node (node (lf 51726981) (lf 13768097304628) (lf 51726981) (lf 51726981)) (node (lf 8034429470852228) (lf 14591636559900) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 54891207) (lf 15420054081590) (lf 54891207) (lf 54891207)) (node (lf 56913) (lf 25274951700) (lf 56913) (lf 56913))) (node (node (lf 45423243) (lf 25807566864) (lf 45423243) (lf 45423243)) (node (lf 23801976461) (lf 13217266423838) (lf 23801976461) (lf 23801976461)) (node (lf 59089553) (lf 15344344246284) (lf 59089553) (lf 59089553)) (node (lf 206083) (lf 23932727346) (lf 206083) (lf 206083))) (node (node (lf 13380115) (lf 33336401936) (lf 13380115) (lf 13380115)) (node (lf 6556824359486610) (lf 15417366046760) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 63051) (lf 29976719408) (lf 63051) (lf 63051)) (node (lf 210231) (lf 14318928699434) (lf 210231) (lf 210231))) (node (node (lf 15482395) (lf 6556683130660888) (lf 15482395) (lf 15482395)) (node (lf 25416259227) (lf 34150111276) (lf 25416259227) (lf 25416259227)) (node (lf 125669) (lf 12939162560524) (lf 125669) (lf 125669)) (lf 25812606992))) (node (node (node (lf 70153) (lf 30113613370) (lf 70153) (lf 70153)) (node (lf 7661178405) (lf 13768073439260) (lf 7661178405) (lf 7661178405)) (node (lf 54367883) (lf 17070933190714) (lf 54367883) (lf 54367883)) (node (lf 30714421) (lf 12942117458964) (lf 30714421) (lf 30714421))) (node (node (lf 27824823943) (lf 6063276210278416) (lf 27824823943) (lf 27824823943)) (node (lf 6626779844921484) (lf 13218340169758) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 32941386389) (lf 15348102881294) (lf 32941386389) (lf 32941386389)) (node (lf 220433) (lf 12942121653284) (lf 220433) (lf 220433))) (node (node (lf 24333593221) (lf 12802238986264) (lf 24333593221) (lf 24333593221)) (node (lf 10844765592773652) (lf 17481634713640) (lf 10844765592773652) (lf 10844765592773652)) (node (lf 47701) (lf 5779876012365832) (lf 47701) (lf 47701)) (node (lf 206149) (lf 16792831453232) (lf 206149) (lf 206149))) (node (node (lf 19666394952726) (lf 15418167161880) (lf 19666394952726) (lf 19666394952726)) (node (lf 50689695) (lf 28504533038) (lf 50689695) (lf 50689695)) (node (lf 62770887) (lf 12941578488844) (lf 62770887) (lf 62770887)) (lf 34142498840)))) (node (node (node (node (lf 75399) (lf 14182426123294) (lf 75399) (lf 75399)) (node (lf 15414813339792) (lf 33344794648) (lf 15414813339792) (lf 15414813339792)) (node (lf 101059) (lf 7049680418534452) (lf 101059) (lf 101059)) (node (lf 65920747) (lf 14318920835084) (lf 65920747) (lf 65920747))) (node (node (lf 5921439234722948) (lf 30120445524) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 87595) (lf 66682908) (lf 87595) (lf 87595)) (node (lf 16247377463436) (lf 17070131551304) (lf 16247377463436) (lf 16247377463436)) (node (lf 64874167) (lf 16380507249684) (lf 64874167) (lf 64874167))) (node (node (lf 9575653213215752) (lf 12388846820368) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 12869165) (lf 7473264323501086) (lf 12869165) (lf 12869165)) (node (lf 126675) (lf 28362960932) (lf 126675) (lf 126675)) (node (lf 220447) (lf 16380511444004) (lf 220447) (lf 220447))) (node (node (lf 48053911) (lf 6344752262828056) (lf 48053911) (lf 48053911)) (node (lf 10911011033336854) (lf 7049404466883628) (lf 10911011033336854) (lf 10911011033336854)) (node (lf 54887) (lf 12941577440264) (lf 54887) (lf 54887)) (node (lf 214359) (lf 16245763135568) (lf 214359) (lf 214359)))) (node (node (node (lf 9710085) (lf 24201947182) (lf 9710085) (lf 9710085)) (node (lf 5263725831013024772) (lf 12392068042780) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 60661447) (lf 15421664176180) (lf 60661447) (lf 60661447)) (node (lf 29138479) (lf 12942115886094) (lf 29138479) (lf 29138479))) (node (node (lf 44899979) (lf 7258445358575632) (lf 44899979) (lf 44899979)) (node (lf 6588487181) (lf 6344753068134430) (lf 6588487181) (lf 6588487181)) (node (lf 21274185) (lf 29972566024) (lf 21274185) (lf 21274185)) (node (lf 26129806186588) (lf 16377557605414) (lf 26129806186588) (lf 26129806186588))) (node (node (lf 28097979021) (lf 7471613176998928) (lf 28097979021) (lf 28097979021)) (node (lf 25816291472) (lf 17065559742504) (lf 25816291472) (lf 25816291472)) (node (lf 56994457) (lf 15348110221354) (lf 56994457) (lf 56994457)) (node (lf 207147) (lf 12117459623978) (lf 207147) (lf 207147))) (node (node (lf 21649238665) (lf 7259820821862424) (lf 21649238665) (lf 21649238665)) (node (lf 21448141334568) (lf 7472853885685804) (lf 21448141334568) (lf 21448141334568)) (node (lf 124611) (lf 16380504103944) (lf 124611) (lf 124611)) (lf 215971))) (node (node (node (lf 10228231) (lf 30115981364) (lf 10228231) (lf 10228231)) (node (lf 5299825684777029154) (lf 24172846108) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 56988357) (lf 34150116406) (lf 56988357) (lf 56988357)) (node (lf 28615217) (lf 6203739358644244) (lf 28615217) (lf 28615217))) (node (node (lf 11839114384516) (lf 33323759632) (lf 11839114384516) (lf 11839114384516)) (node (lf 31855040165) (lf 15416289679390) (lf 31855040165) (lf 31855040165)) (node (lf 43603) (lf 15347297047564) (lf 43603) (lf 43603)) (node (lf 201993) (lf 27959271480) (lf 201993) (lf 201993))) (node (node (lf 40709779) (lf 17482433731600) (lf 40709779) (lf 40709779)) (node (lf 8527424342803602) (lf 13218611227688) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 113363) (lf 55408696) (lf 113363) (lf 113363)) (node (lf 201017) (lf 8601227433662506) (lf 201017) (lf 201017))) (node (node (lf 49102491) (lf 17066629294104) (lf 49102491) (lf 49102491)) (node (lf 49108635) (lf 14592710305838) (lf 49108635) (lf 49108635)) (node (lf 62245573) (lf 11703822603276) (lf 62245573) (lf 62245573)) (lf 33337188368))) (node (node (node (lf 9808650761) (lf 26893960776) (lf 9808650761) (lf 9808650761)) (node (lf 7661178377) (lf 12806265531420) (lf 7661178377) (lf 7661178377)) (node (lf 62232261) (lf 14183106124872) (lf 62232261) (lf 62232261)) (node (lf 33484557013) (lf 12114506833940) (lf 33484557013) (lf 33484557013))) (node (node (lf 14177456430730) (lf 6555857423192080) (lf 14177456430730) (lf 14177456430730)) (node (lf 8316454338906252) (lf 6556821374921758) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 8600134121530516) (lf 14522665423892) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 213273) (lf 12116654317604) (lf 213273) (lf 213273))) (node (node (lf 12389946041476) (lf 33325856792) (lf 12389946041476) (lf 12389946041476)) (node (lf 24340417173) (lf 34150109224) (lf 24340417173) (lf 24340417173)) (node (lf 115421) (lf 6202225919532040) (lf 115421) (lf 115421)) (node (lf 214345) (lf 16241715605554) (lf 214345) (lf 214345))) (node (node (lf 42286743) (lf 14182021897240) (lf 42286743) (lf 42286743)) (node (lf 66945695) (lf 14595394670638) (lf 66945695) (lf 66945695)) (node (lf 65392329) (lf 12942115361804) (lf 65392329) (lf 65392329)) (lf 26220194844)))) (node (node (node (node (lf 83595) (lf 34142501918) (lf 83595) (lf 83595)) (node (lf 18979) (lf 11840967949340) (lf 18979) (lf 18979)) (node (lf 11406618186253316) (lf 17479758804020) (lf 11406618186253316) (lf 11406618186253316)) (node (lf 61707947) (lf 8601223407130636) (lf 61707947) (lf 61707947))) (node (node (lf 7048439728771718) (lf 66699427) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 5372024291182269986) (lf 34143768604) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 6020121941324106766) (lf 34150125640) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 65399513) (lf 11704364717092) (lf 65399513) (lf 65399513))) (node (node (lf 28089589389) (lf 14587878464528) (lf 28089589389) (lf 28089589389)) (node (lf 6588486161) (lf 17070925850654) (lf 6588486161) (lf 6588486161)) (node (lf 114327) (lf 15352403632164) (lf 114327) (lf 114327)) (node (lf 204069) (lf 12116922753062) (lf 204069) (lf 204069))) (node (node (lf 7656975881) (lf 7048439709847576) (lf 7656975881) (lf 7656975881)) (node (lf 48064167) (lf 17479219833900) (lf 48064167) (lf 48064167)) (node (lf 118501) (lf 12112896221192) (lf 118501) (lf 118501)) (node (lf 212315) (lf 16799545485422) (lf 212315) (lf 212315)))) (node (node (node (lf 39129733) (lf 51216430) (lf 39129733) (lf 39129733)) (node (lf 23264053893) (lf 13766462820380) (lf 23264053893) (lf 23264053893)) (node (lf 9816541705) (lf 13219151770678) (lf 9816541705) (lf 9816541705)) (node (lf 17486886587598) (lf 25270185998) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 72205) (lf 17475185946640) (lf 72205) (lf 72205)) (node (lf 14641550861) (lf 7048440515153950) (lf 14641550861) (lf 14641550861)) (node (lf 54894281) (lf 29966233608) (lf 54894281) (lf 54894281)) (node (lf 17557085609182) (lf 25277579306) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 28097987217) (lf 13219141809168) (lf 28097987217) (lf 28097987217)) (node (lf 7933291059) (lf 25813867560) (lf 7933291059) (lf 7933291059)) (node (lf 65385161) (lf 14526160865322) (lf 65385161) (lf 65385161)) (node (lf 198961) (lf 12254898578474) (lf 198961) (lf 198961))) (node (node (lf 14864921996436) (lf 17477872408600) (lf 14864921996436) (lf 14864921996436)) (node (lf 21594305750042) (lf 7473266202549292) (lf 21594305750042) (lf 21594305750042)) (node (lf 117349) (lf 8388192490790920) (lf 117349) (lf 117349)) (lf 212349))) (node (node (node (lf 43848327) (lf 26222881846) (lf 43848327) (lf 43848327)) (node (lf 31052354215) (lf 26862443548) (lf 31052354215) (lf 31052354215)) (node (lf 56988297) (lf 14594347673658) (lf 56988297) (lf 56988297)) (node (lf 30729779) (lf 7329639273875476) (lf 30729779) (lf 30729779))) (node (node (lf 10615529999) (lf 10877016751120) (lf 10615529999) (lf 10615529999)) (node (lf 31856089765) (lf 12803044301854) (lf 31856089765) (lf 31856089765)) (node (lf 108179) (lf 16247763818508) (lf 108179) (lf 108179)) (node (lf 203021) (lf 31724748908) (lf 203021) (lf 203021))) (node (node (lf 7121154581) (lf 33344790544) (lf 7121154581) (lf 7121154581)) (node (lf 15718443571) (lf 13219148100648) (lf 15718443571) (lf 15718443571)) (node (lf 128735) (lf 31733938284) (lf 128735) (lf 128735)) (node (lf 215355) (lf 8597242509288496) (lf 215355) (lf 215355))) (node (node (lf 19520230533132) (lf 7471614250740760) (lf 19520230533132) (lf 19520230533132)) (node (lf 25953662637) (lf 25817541678) (lf 25953662637) (lf 25953662637)) (node (lf 60132005) (lf 5851894561392652) (lf 60132005) (lf 60132005)) (lf 12528862129176))) (node (node (node (lf 4758337233296296964) (lf 28504573524) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 7663276553) (lf 30112508956) (lf 7663276553) (lf 7663276553)) (node (lf 54889101) (lf 34143830088) (lf 54889101) (lf 54889101)) (node (lf 17075377129684) (lf 8597101312237588) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 2285640201) (lf 15415749136400) (lf 2285640201) (lf 2285640201)) (node (lf 14911036971) (lf 17066899303454) (lf 14911036971) (lf 14911036971)) (node (lf 61017) (lf 28364587050) (lf 61017) (lf 61017)) (node (lf 220441) (lf 12254093272100) (lf 220441) (lf 220441))) (node (node (lf 14592727393412) (lf 10878090492952) (lf 14592727393412) (lf 14592727393412)) (node (lf 32932981413) (lf 12804923350060) (lf 32932981413) (lf 32932981413)) (node (lf 115423) (lf 7328538151626760) (lf 115423) (lf 115423)) (node (lf 210255) (lf 16243076159538) (lf 210255) (lf 210255))) (node (node (lf 7821947101064334) (lf 34141712408) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 66940575) (lf 34145344558) (lf 66940575) (lf 66940575)) (node (lf 65376937) (lf 12113433092108) (lf 65376937) (lf 65376937)) (lf 58803740))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5c0a05e6d98b7e11e814600e96fa1db8c126cc9b3a1118062135844e1749b7a30585423998d8e39384ae1c6878a1a7605f2df970211e96fa1db8c126cc8bc22f19b7e00e9fe611397aa817869e819c6aa2d8a0631fa8c81817c03a1f6a0531f886a6806cb6232057031db96fa3049701360cd82004570301897026d988166c556fb5bea04e6cc56fb8069b5e11396fa1c79b561e985526d796fa1c79b561e9871a806844e00e86ae2d885555bee01a018876e6d196fa058816e6b9828a6bd820218092095bee01a018876e6d1844e154855a30d9b7e18197021f696f9813c50a2df601730a8559804c202193468b110871e1a24e8b39f864d362cd8a0044b832ec8c5d244dae67f9876e6d19af60a28202180922d23cc3f26c5438b0fe81e1018c76e6d180622ec9b7a6d985726ce8b42159844e1629ae6058878e15740636d985661db9b463b69afe23c806201c9ae66dd89166de85726ce876e113998a6638162245838923cc5663b69afe1db9b461138e8a6de858a15c9ae66ce808e12786e26d586fe6e081621db844e662998e24489ce23c49136de8b820589fe61db844e662998e366a00623cdb760e2c91223c838a30d9f4d3a2c5663b69afe7f9844e3a29ae6023849e1bf86e26e09b5680489166dd8b8e366a005804c9ce2459b75801c8262e389ce2114edb11380961be849d3a2c5661db9b4615ba00523bc90e23b8ad92dfdfe61db9b46113a0121599fda6dd88262df8496124805202380966b99afe15b9b3a6d9a0161bf9b568149b812dfe0121599fda6dd88267f9876e6d18b7e2ec8bba6de9b821629ae66d9a04e1be86e26bf9b5627380723b64dff3dc8e89368cda237f605b2b38929804e0126d940cf0338a4d815c0d6293604b2f38c0980ecbce3014f673d48f65804c44e804808e1738ba6125601381286e26d586fa6bfa0126e09fe66b9806280e9fda6dd8826814cb8e2738edb2118d9b32f8eda3668f66338603b81286fa6bf80621b89b56112876e16985d21f19b3a80e9b7a30581521508e623618db66d18192192967d812cba6812604f113808e173848d812e0126e0a02a6dd8b8e209844e124849a16985ce17480520259b3a80e9ae66de9afe111815230589ce15088463988f723b4604703284c9810cf763a0603f13084c600a8b5215860132ee844e80484921bf9b6580edb3a1db9b4630485fa80e80ca6bd603b6ce876e6d1844e30485fe1328be26df5fcb1139fc980ce0326de60373dc8e4980cc5d26d9602b113809e2ef84997f9dfe66d59b5e804a029394cd96394602f023849d80ac6b211386ba1af9afe6e080962ee849d809c83203389562f788757f9dfe6808c78a6d94c273088c262b6601f32a9b7914fc5661db853e6d15fe77f99afe1ac9b660aa844e1a780960bb82fe0c88a6e0e188161f2601b1699b65805c08e6b9801a1db9b46113858a6d99b7a7fdc79a7fd5feb1138bba332849e00786a57f9e0127f9453f7fa853e6b98c161759b79804c76e6d985d26de8caa6d15fe76d786d66d99fe66e05feb054856e14e5fe71ac844e804476f1139fe66d79fea6bf876e1ac86ba1b59b566d99b82804cbba127801e1e29fdd803ce4e802cf76399476f7f9844e1db85062e984960058bda1325fef141844e80284962cf8b427fb600b005801a1328b5215646870a786851dbc76e6e08bba7f9844e6d986fe1478491801db3a800cc2a3175fff2d88c5d7fec82e0278bbe2165ff730a855d1dbdb321479fe61db9b561138ba612486e26d94f633dc8e611dbc4427fa9afe7f99b5e0a78cbe1c7868e3a28d863d8876e7f69b762e389ce338476f6d7871e1108cbe7fa9afe0a7868e3a28d863aa84d61db5feb0259fe61139fea2e9849d7fcc00a1a35fef132802a1565feb1be9b6524cc78a1aa492724c8ab22495fe716d9b657f8c3f210a4dc33d08dc13b5cdbe3da8ed57f7ccca1aa5fdb113809e2ef84957f5c81a6c55fd33da8e393d3cd963d38b397f3cc361565fcb1a786a20078b461275fc72ba8a622c45fc311180b218384b17efcdce7eecf8a3865fb72f38c0107ccba230041ef07b802a07c5fb34988cde4ad5faf14a8ba63005fab3328b9e33f5fa705b8c2a1585fa32f89f9f3078c913bccf5e3bc4c136cc9b4617d9b39303cc122cf8c0d7e6cafe26c8a622935f972bf8a762c55f932bf89827e3c8ce2575dcb110843e1119dc922bc16216781ad226c8ae2268a4d7e2cc363215f872c18809357c7b6356cd5e3568b797e0cc3230b8ad9236c8da2b68c2e2594a832a083817dfca820e15f7b3e08f157ddcb062938d722b65f7329c8afe2629f6a2ac8b0d7dbcb0221988ce25f895d7dac8662bf898a2575f672bf89962bb8b0d323cc361584c8b3238b523225f630d69f5f3868f8a37a47a32a183851e7c39a1df438b1e7855e1e88ad90dec38a28983791e7c79e05c855d7d6cb9e3005f572be83927d4c3120f75f4f6df9b7a3269b457d2c15e0598ad97d1c2aa1a95f4310f846d) (ReplayFast.packedGroup 6 0x19f877d7d3ca867d360233db8f197f3c9d60d49fc73c58f8237b5f8f2758f1a3db8e0a0f15f4f101831a0df5b7f2f38d7d6dec3220df5b5f06e822d6cec9b233b9f822de5b333d18e29381cf823815b270f19af73868f8a3805ae72bf9fc5663cd1e59fccf6594ca6a3505043218888911bc07611b4e632bc884a27a4beb0589fcd2f9cbea2f98a4d392cc3632043b71148bea0ed42b32d88b6a0ac86a937ecb6a2d480be1324c133d18df92f0c16206b4b7f2e68c052cdcb9e3014933168a00123cc566317453f2ea8c5d11dce626cc8b7e80889322cd8e323dc9b5e0189b2611d9b4613c9ae66ce853e6df852a30490425948e4a116843e59f85e230788f212c8bc23208d7a2e68b7a3018c0a3328a7e35048f36639af66d780626c984766d184f2398852a2df9ae6304965280889322cd967e177815a38d8f763a0864e07e80a623c5ae76639f4e6bd598f3989b3280889322df8b3638c8f723929b5e0189b2611d9b4613c845a10f86022c880b26ce84b22f19b7e32381626de9ae5398e02224c8b7e2cd8e323dc8e6211680626c9843e663873e3638d866dd85626bd9b3a2c99b7e2f884d20359f8e3214b7f11d9b462df9b656dee02224c9b5e0189b2611d9b4613c9b7959fd65259d87c659f5b7b16082022cd9b7a1935f4f8088476116816e7e98c8e7d35b7b8108e356ddcbda6dd4b376d99b5e0189b2611d9b4613c9b7a2cd601f3a385dd7ffcb9a317447780884766d95ff305c8ad97f8cc2a1555fd70588551361c45a3615b832d48c5d6c5ca7e293598b2a183812cdc0626c9843e11a84662e48b366e0447711d998a6c55b7b0189b2610f86ea1b99b826bf8b9201b84716ddc0ca134598b20787cd5e9cb467ff4edf2e68bda1448c0524cdb5e0189b261b386d26bf96fa6e0447724c9b661669b3a1709ae60189b2601985c66de8b8a11d85666d7843e662998e1e288127f59b32137846e38c8e423dc8f4214f8ede6df8bce5e99fe26dd87ca1ba86e66e0a0066bf5fe32e8889a30087ca2a186e60e05fd7116873e2f6851213149336d984761168a222928cce0e082aa1b989315e9c31a1d088015bec45a8074e672ed8d0114fcc1a14f4e3b30785ed2c9cc1a1858156150453b2f68512811447714e9b3211d80ca116873e14484c111dc53a6cc97a66ce9af611d86166df8be21449ff111dd7a66ce81566d9853a6cc97a66ce85666d780626c9843e17185c26de9ae61cf88122e28c16019854239a8f6a38e847611b875a5ef453b5e99b3a1599b5e0189b261379fd66bd815618380b22c886b21b386d26bf9b826d98cca14e4b2302c860e10f8b2612c8b222cb846a5be9ff52c9c43e3928e4e3dc8f7638c8e6611a8b267fd5fd77f59fe26c5602f2f38c81807c2aa1bd9fdd3abce363dd8ead7fdc156183854114fc6122f1853d7fcc45a1cf84c57f8c24e7f85fe70fc88016d5caea27b57a71669b655c0c16e1564847209884523cc8f207856fb3d88e315bdcf423b74e9380d8e313a3c8f62468ad939fc2aa365c08a0bb4d8f1168b522d884d200b86ad361c02a00e84d22d586ad14ec2aa11680626c9843e7d186aa1c6877a1e684aa6ce8e4e80285392dfc45a0189b26159858215a85866b99b3a6de81627fd4b370189b26014807601b9b766bf89e20aa82fd244ca66293476f2e78c0914dc09a27882fd0edc0d613343b33078c5d018e04e01841470ed83b201340635be876e3049b326ce84462df84d66d78ba65c081466d5871e12b8e4e3638e663a39b6614d96fa6ce84460189fe61138eda6bf829e1a38b3632f85426e081521bfa02e6b945375be9b3a8078e91051c1465be876e30480627f985366d9453f1118e4a39884b2001854114dc6e25bd41470519b7e1db8ca26d141472df847a5c0876e5be8c126cc9b3a11180621358bce051871a12b8e4a3938d863638e7e399853e1de85366bd81561508c166de85d624445371c68b7e11e96fa1db8c127f9844e5e997aa00ba065051c76e5be8c126ce8446051853e36585368144d975be876e3049b3a11181463654dbb3dd8db9051cb7e1db8bce11e970205196fa3049b326ce80621359fe66d1844e3988e663618d8e39f8e4e7f09af619381fa80c57031db96fa3048b2e5c0a0523988d8639f9ff1814d6fa6ce84460188542807c1526b985ce6d95ff36d79b327fc871e6d5871a2df970211e8bc66df8bc205196fa1db8c1201884d67f99b46113864e07ea0326bd820280760335eaa03200b81e21fb87de3208b621a86033814869d7fcd7021db96fa6ce9b467fc8152807dae6175a01d7fccb7e5c0847a6cc8b2e5be876e3049b3a111806213585423988e663618d8e39f8e4e12a80a602c9af65e9c1465be876e30480622df84d67f99b465e9864e5ea81fa1f981e13a4d6fa6ce8446365c0621508c1680c41476d78b7e5c081465be876e3049b326ce844601884d67f9a05e6d5871e6d985d26de8c161508e6639a8d8e3658e4e3a484ae12a8b327fc605f)) (q (ReplayFast.packedGroup 6 0x21988c13e0d492386976629a97623ddcaea2c3432b0ca804d3dccce66ce4f6f2bda1513daca6e84c4f5f2be96613d5cae25964d9b1af8d993d4cae682448db2c088d93d2cb0a7e1446f2e5846d3d1c45680f4f431679fd53cfc4567f84f3b1109ff53cccb86211468711286850f8cafa0f844ab11084a91a3c44a1a344b311084b112bc44212b45431118541151c446151483f209883d210c826210446b10f846924fcaf624f49d726b89d5274c9ae27443db2be83d90f9cafa0f949472bd8945250caf6250447310f8471119c43e1194d933d18d91384cf463844ef73d18ef5004cf6a0044de73da8de536bcf6a36b4b3b3dd8b39362cf763624e373dd8e3539ccf5e39c4ddb3d78dd93cbcf6e3cb4e973db8e952aacf822aa4eb73e28eb53b2ceca3d54ee33b28ee1372cf423724db33d08db13accf523ac4d833dc8d81371cf723714b3b3d28b392aacf3e2aa4a133cc8a113cdcf3a2844f2f3cb8a11364cf362844013364801112dc44212d43df2be83dd821c03a1aa49e72998af22795b7f2c19b7d801cafe8215f8f1169f8d01cc0728015b771149b752c9c4462c957031159701811c4528114beb1158be97e9c4567e95fdf1169fdd7fac6f27fa615b2f89f89323c456323449f113849d126c44e126485b20b8859334c9ba33442b726f82b5124c44e12444971138495123c44e12344cf11484cd134c452134455311585512c6cafe2c64b172bf8b152c4cafe2c44b0f2bf8b0d132c45213244c711484c5130c45213049f726c89f527ac9b227a49f326c89f1257cb022574b1f2bf8b1d21dc83221d45631158561155c456155455f115855d156c45615649632c08961256cb0225649672c0896535fcb0635f46ab11686a91abc45a1ab46a711686a51a7c45a1a746a311686a17d1c45a7d161570c887a10ffcb0a0ff612f29ca12d81fcd2a81f453b11485397fbc5967fb5f6729c9f65854c3da2a8893d853c8ce24a614b09d813d851c99a2305b7f34c9b7d850ce1a5d98a6a7d9613f2c08866293613b1b586da78461373ae8e1d84cc37e0e182da82e43ab2c283a9817c8a22934f1729683920c28afa0b089ae2b989d68178f15386d766386976229f9f6584bcafe2bb89962c44e1b5d98e1a29d9761837cae60e683c5386d75e5d5976638a9762386a12e4d94def3ba8dee0d38a0a0c28892567897a837612f03c82c22bf8a5626b8ae62bb8b0e25a89825d6976a2188d1e2248eea3e08f1684889d5840ccde5954e1b38a97565d797622bf8a56810840a107959e4868afa0e4864a25e80ee8408f8a2bb8e1a2c389825d681ba0f860432bfa04184acba630261270c88381848ccd63505ae72659ae5595cae6595611f7d78349846c8ce845caee260891d59ccafa0c283dd3bbc44e59c4ecf3db8eed385cece38561131d9971581bcc4681b610f18c84a6757610b3bb8f6e3756107218889139dcf5e39d8621840cee6373889208b885e21881b27e4975983fcefe37360fb2a18d4183dcbd629356570b2965583ccd1e35060ef0b283c583ac6ca0f14d9f0048f4236760e72e68b79838c9ae0ae89d57d4c1260de4ef32be9f51374ce063744df73bc8df53c8cf463c84ddf3b38ddd3bfcf8a3bf601701e81ad0d7c456805434b0d78a020d260df104921982dcafe102a0b52a9caa62a383c5279c9b22794e6326c8e613d6cf5e3d660db2898a4a350566f296966d073c31a2c284020ff83860df81ce0b5a0b939ecece39e60d73d78e75834c2c20f149ef26c89ed0d4cae60afa0925998351833c39a82460cb2338ad9831cafe82d60c325481ed82fc1267df60bb045810a01347371cd8ea31df8ea23aecf823ae4e9f3e28e9d82dca7a2c560b32188f2b3e28f2a28460af34a8d322de4f0b3d78f0982ac0ea0d6566f0b0835138ace2a59b60a719f879d27bc2e627b60a326e8ad9827cbda302609b7d2804d825cd2635060930af83c5823c0ea0d356732e9849138ace2a59c5b5726c9b5538bcece38b608b76a9dc61b49d4d821caee2678b113a9cf6e3a94df33db8df159acd223468b7938ace2a3478d4229d9669820cd523538b7981fc9ba3538cd181ec6167b6607726c8af227b607326c89ed279c84a279606f231892d814c9b22795f8f0aa869d7d7c3c6599ce0637b56630e4830a6c983dd597df5e0d441430c2a05104fc13e0058141559cbce519cb9a3024e2b38a96613c6ccea33c8b7938ae06e38a9566105966938ad4663c6966633d8e293c6cafa81b8cd63c69669596c2c2595c9ae7e34e2b59c87e25978d4a595839e2be87ea5969f5219f8e2a1e78f463b1606f59c8b0659a8a76810604f2a1837d7f3c75e1cd53272a19b790eac3aa07383fd477ca5a26b9fcd3c6c3922b889ae2bf842681384224779326296830a2758f163c68f823db8e1e37b8e0a0f6834e81ac1fe0f060670e78d4a2be831219f877e3aea05f3e08e1e0f74f7f3e08f7d814cafa0e783dd1b7c67e1b7604f29d82c24c98422810caee2c56033) (ReplayFast.packedGroup 6 0x3874e632988aea8148e6281c6273599a0dd398c09a0bb4a672998e6189bc5fa1829d8589ac08a02489e95dbc08e5db626705681e9898cace247625f7689c9e1b09d4d896c67e5834e47391883d0c9c3a60c957330c39731892caee89262570c4a247218a245894c30e0c2944982ccaf682c624f29c89a22c7624b2678b19477c2c64776247070a21f88783d9890c0ea6c45aeb2189ae97f4dfd236f4e9b3a686dd883e20e891a24279c624715a85826fb624315d9c01883ddf28839ddd88fc56a1619ea188ec57a7b5620f15b9bd1865c2a20cd606b0259b872ee849d597c30a59796716bac0ea865489f22d889e29357972f58bd2293577f19f92715dbcbb2175849d5d2cb0a2c1880d5ccc30a57f51df2b791dd0d7c5b20d755ab19485f13c8c54a2de4e9b3c88e994dce00a3a0536b0e68ae60f24e136e19aea0859c490d4c75e0d443033848ec50bdc30200782f5477c30e33791dd4b3cbda134518b381a0dd3b8d18a0d28ee24b397964dc841656a842648797922b98a761f887ea347974a5cc8d4a86a8e1e3898f7e3768d422bb9f663358b0e5db8d6e25a898203a8caa6d7977d4b3c34a4628ee24b3936a1fa937d4dac34a4628ee24b3841610993695bfca76825536f0c2839229682c22b89b4e2758f123c99fba385a06a0f6536b0d2936a1fa95b54dac34a1f6936e0c28a5a0b0936a5d4a0de7d98e0a5dd8df2823536f489936b0e48a5a0b08ae229d8d263508cd62758f127ee96714b3cae210584265bf91564be937a4df8a761f8a20e4d88e1e3898d4a3df8f0a83c8aee7d98cd62c3936a35b896a2608c964b3936d5bfc4161098a5a0b08ae288895b656c87e23478a765bf6237335a0f1866c0ea7d7df5e0d3572b38183c55bfd6fe8668d415bfcf123c99fba385a0de566972a485830a5bf6233218a195884e212380622f02381ad3b8cee25e6622b18e822d3b8d78e4dda22a0d28ee21f995ad889c9522694ee388a8ee2462834a56b9736103922288ba2265d3622f0c382c28378e0a37c966e0d3876203a8e2a2ff97712e0cc2a2e0622b5e3918a8889375889c7e25e762230b08ae23d7621f8608945477c75e477621b0588559527c8362b654972ee8cfd523c1c20f6548b03b822d4b3c86206e8945462c34a528949e1058426462948a1fa94a9462c34a52992ce296943e46294aa7d9949625e80ea29d87e2523a1aa3888ece2248aee2188b0e2609499885c63a06d822d5bfd76a86a96fd884dfba86a620f1f8936286a87ea4d761a72f38b9e2de576b06d83e55d9e08235f57630e783e15d6c08e12757572ea959f3078b79524d0565e0521b06ea1a6250505b06e83d93b8d78e2969375391cee2391434b5d8834a29e8e1a810505731e8c762de4e1b0d29762102959e107921a29e8aee2c389825d681ba7d99756218896a5248392415905a5d9976a83c8d1e2e78e2e8208d562fc8bd61f38e2a38686767e6864a03b836a6d04e2f35f8c6238b8945882c3920f7620721d8a4d38bcf0e38b83e1880cd0633782ca74c61ff2e79f5a87ecb5634048d7235892d87dccc634061f30c7813587bc15a06b61eb2f59f59879c3220e161e32198959877c10e0c79989876ca4a0df61d72b48929874cbb621661cf075804d2ebc85a2eb8929872c0ca13461c70488379870cd1e35f61bf048838586eca1e291838186dcbfa2de5fab1c29faa1c561b3292838586bc31a0e161ab0e78ef1869caa20f65fe32989fe1868ce060f0434b5d9834a5d8a19f2bb9f95866ccd627561970c281ba0d3a19337c8f6d85ec86206ea1623db5b4f6d389d5858cece22457430b19b4e3e0536729c8b153e0cade0b18cde2754efb2b3892d37bc08604c434b5d9a16285e94924d98efa486834a5d580ea3e0976a37b87fa5d0618f04ca18b00b82ed37bca5e8378e0637b618735f8c620f98942860cf0a38960e3335a0e185fc08601e892585ecefa10a617702281ad85ccd2e1a58cd185bc07e04c616b00e82ed859cefe2514f6f3888f063db61633be8439857c8662576153218893d850c8d22b6434b0d28bfe5d9432b0cc832984cca762c3575f0c283920f64f830b0975e2bc8f81844ccd63118d6d824c8ce2564d1331b8945341cd122d18d0580fca762c75ff72a8893d0c9c3260ad5fd72f884d17f1df82321447711d80621c35b4f7f1834d3becefa5d95b4b2ba8a622c35ae70278bbe12746ef1bb850a1d55717233895d3e0ca6a0ae82be5c5a0713ddc39259c4efb7f5976229d8da32bb8b0d0d2c34a38a93663e0921a039949238686761929b0a04f9ae65d8434b3e09492386976629a843a0d2896a3dd434b3e0843a4d994923e0a1425d58a5e04f9ff63868aea38a921a039976619d864a260975a21888923be8da20d288fa2149b4a3028c962f39b4d7fdd492386976629a8f757f8caea2c54f833e09fd726797610d2ca6a814834a27a571733d97157e1c07e02189e96cec332598c0c2293565b214a0510d2c2ba33da1120d24f8b))) (q (q (ReplayFast.packedGroup 6 0x3108b79686cb521565a03023a29167ec16215459f32e999eb0238495679c24e07b59d72e985220208495673c51666459cb68e858e6af59c73908db203d59c32c08afe22e824a26959bf22ea04966ec8ba04d56835a09a9e68a84de69556835a09a1e13c9a595a0c4e61369a31029cb062c280a61f1968165fcece841597b2f884c565bc0ca1304e832f6a045283d7da06e9239029ce826ac8f4a28380a51a4c07e04d40a73d280a62c28b0620288061a4997a28f8a3a1d584d668e84fa65b597b029999a283997209c998613e9a3965cd97265f9a9e13784fa65e59731359a2a68c84e613f9a1e394997165fc4d613684f213d9a5a394997d65bce5265b597b1359a563949979668c0be132599f2f684c5664c0be1304c9332499913a0c0a66ac8e866a98e821399a613a1c81a6854a0f02985962839a623a0c4d66a99ab213f9986394c0be2afcbda1324a0f6a984e66ac40a78bd99a22af80a605f85661ac847a56a865217793722838e5267a8ca26774e53394a2d63908dc2019814a3a082020644e830528e528b58e423708e3280d80666aa996a695851665e81fe0644e5368a9a46672860a3944a0f283816e6678529394da4668a814a80482023a18e823948dba65a9a1e1459972015819166bc1fe669c0aa03d4e933a4996911ac7a611a59a32c18afe648599b2bf8b0a10d599728e8b0628f8b0a1d5880932bc4ca00d8b7912cc0ae12c4b2302f8be213240a70298abf1f087c611acb062c28805029cb022c1846a8b78b022c18c8a029464f02b84b5029c566029846a2c886b22af805a1198e363a0a2fa19385b232a9ad1193c62615985e21778cae4dc864e08899a532bcb022c2999605681f607b80ca08e99fa17d9a012c8c46a02986262afa2fa1ac8cae2c885dd665cb022c199927e8999667585f6673599717e860269359936a485fa67a4b238c29a92665999a159999267a8b22699807a66859a72429acd668c0be145813622ea2e26b359932c08b0a056999132bc46a32b85b24dc99c132bc46a02986268be8cae17c599f2c08b0a02d81f532bccae8c29996666c25a6864caf2c08afe8c299966b48cae6b388ba269599308da2e5324cb022c285fe181860a69399d6032815a07d446b32880a72af86b26a9846a38ca03632485a216799be02999a68bb8c9667040a71678b022c180a6666a2de65ac0b218684b1029c59e2c08b062c2816e07b81f619680a62028c8a1c699c22f184b5324daa61ac8abe11a8e323d88b022c18b0a3d2865a20681ee3248c8a6864c931598c922c9999a1728c966794c9366b85ca3259a8911ac43e159846e119846a016806e2e48b8a66485ca66e996a6678c92671599366499f26b59aca324c9e28af4abf8be99a23248abd4dccbce2c08b067e74abf2c18b0a4dc8abe2c18b0a5a0c7c22014f4b2c18b0a2afcabe3d253736898b022c18b0a1f19372196865207b8c8a6729a461859682478537368985662c08b0a68a85e28c29a4630685fe8c381ee67281564dc82122429a3d8c3c5fe30685662c08b0a07e819a4dc864e00181563a199ca39481f60329a1e12ccbc612c630b2c08b063224abf2af88055ffd5d25ff81ba49263033158b79690c15a0794c938be99a21679a2a16c8c9269062ef2c08b0630da2ed324e3022c08b0630d8bce324630709685298c0cc9a69162ff05b8c8d8bcceb21dd4abf2b08abe8bc62bb33da2b98bec47a8bdcb062bf96ed8bcc6921ed56832c08b0a55a81ba5a062ef2f88c918bac33a1dd62e3084a2e18b9c0b607962e32bf91fd8b7cc8a67053734dc864d8b6cbe281162d70198465283cb022c2816e03281f51ccc6ce78c472f1cc8a0e1cb62d30d9a1958b3c05a7d062cb03580ca257570330a85a25c053734dc85418b1cd4a2b983923bc8e1e3818eba3df83ca1e0857e35b62c329e841e8015eeb29e84220df5e172928d7e2f8874e1345d1b33286a572fdcbe7469e161b09ee9781cb9e2f38c367d68ce62de5d0b1b386ba77a5cbf72f9d0a1b39e0572fc6b61ae9cbd782e2c21b386ba78262c378686c27bb62bf22c8ba202188598aeca860b9a0758addc0277c858e7b562b3155856205885f18abccbe1a262ab096827624856a35a8875a1d7934d5a8d3ae1d896a18a9c02200f81ad8a8c7160aa86ad8a1e2a28a19bee15e9bd18a1c57e8a162a370c9e2a15d9ea18a7c65a1068ee18a6c01a00e82f18a5c01600b82f18a4cbb2125628f2608b0d8a2cbba12462871639ddd8a0cc36155625b1d684a67595ef7579a25a57f5dd77759ef67ae856a7825ef715c857a77a5e0f00e82fd775de8679a85867755cb37bda28278386d672c62831b486ce7445ef77bd9d021b69dfd6f2e2826f2856a6fe628315d856e77a627f6f99e6a1609dd5872cbb21244a9302282fd0f4cbe287243bf0ef8a920f449f702589f589ec09602789e989dcb5a2d98c853cbcb4e0088b720bb8d0281c4a972d08c8524fce263c28e222be81ba2188f2e2a5893d868e1a2) (ReplayFast.packedGroup 6 0x8d8101244cc3e2444d871cf87a63618d8e1584f2f0118f2d2a9cae62a95e071159e0524fc97224f43530c383516d3ca5a6d3643b1bca4373328d0d5fec1ba06d97f990ccd568704e7739d8e2590bc51219c642b2ee8d0d8d0c5ea8d085dd909c58a6f464232e9a41f025849d906cbaa343641748080ea5b6641326f89ba1a96323233a3210d6c0e60d6607729aa0750d6c7620d6640f00d804220c81e2257640b3bf9fba06e9ff70f983e22829ff5187cc6218748df26388dd527c9b652754975258709901c92e24988ce2696313116a31181bc83a81b64030448a818ffc8ce25863fb26f89ba1ab63f706e988d832cb02832485721589e9486c1ba4868a0a25163f306d9f9d8c3c39e8c361e3233897e87860a32de8d5a828609b28c831e82663ef02688c186cca2286c63eb0b089d58f9c02201182ed8f8c57a75f63df0168b8a11c4bb70268bb51bbc6ee14a516f266916d8f6c35637dcdf684163d702282f18f2c96e21881c28f263d33149dbd5c5c9865c563cf0c483d98f2cc6e88763c73119a5a15f858a79b4d132188d118f0c30a7d883d98efc99a21289218eee1361e063b702d804d8ecc05a11c4baf2eb89218ebc122195838614a831e4b363938e483e18eac8ce261892981cc18a0f2540303281e145bc1a60a54b132608b11214c852708516b45a897625e940145ad16a25b916d399c9ea399a07121ac31e21a63a728b8d7d8e8cb3e3215b572989b558e7ca72219898a230639b0ae9a15864c862864639706d8dda7e74dbb36e8da98e4dfbe08a638f4158d7d8e2c2c674c412b04aa3872e68c01804c7162eaa0118e0c52e177637f0a589520a061fb2cfa1f98dede127b986c274563772d28b6e3405acb2db8b6620d9ac98dcd796300636f6dd85296a7cb5a20c8b6620d9a9d8dac15a8d9c0b6078636319488218d7cc2a158635b02584991e1c63a5f4444b22e8c0d111c44611287858a8e2a21c3635705681e18d4c2aa1aa634f13084c60348be5244c176158486b21a89118d2c44e11585dd8d1c52a2f69f5956ac47a56a63432ec84998cfcb422d88d0187dccc63588b4287d633b02d812d6c6d9d66c64cff2d08b6233f5b1b72883426c663370c29059782de0a7479cc21ad9d0d8ccc63a5f0632f332a315873c1d2873632b2ee84998c9ccd619e87118c8c872259631f2c08866244631b06e8e2d237c86623763172ee8d018c4c44e1c2630f06d83e18bec5321e062f7005801a07862ef11e85298b9c83226d8a4d066c19a068804d0adc3160ad61db288a1d98b8c31e03662df11684521d562d328b89ba1aa8755041dece7b789ce73c410302d807a04d4003040800204161bf0c8a1bd8abc7161c28cca1ab62932648b122878a262578ad20ff5743296974188ec6be8ab47331b58731748c56a88e576b0c49769677cb067484bb72ed99dd2dfcbce2df628f2bba28d785c0d2785627702ea2d188aca7683c4f832968f8111bc43e11b4f431158f4186dc5a23cf4f3301a8f31685ca62685606b1c1a069845cbde32160bb0c89ee9811c4227f8491326c8911804c7161c28cca33f5fa30eb83fd7e7c0ea88a43ab100831a0e183aa82e5d2326d88322a18d1e2935cc720b88368455c232988aea8145ad720b88362bb899e2475ad31969acf1f188210b9c82e2db8b4a29b89ea81482e63405acb3588ad96acc3662935aab72c9d221ad9cc56a7cc82259451b14684956a4c65a2085a8b1eb8ad969bda667a4858679b5a6715a857a7b15a638ac85e1696dbfe70885726fa5a5714799f1691c39a3d5513b29a89e9420ca8626d883234983222934fd70c6a04d32bcb7a4428b7a32b8fd644e90e269190ce42ba0664209141691cb7a1fa914144eda462de4fd744e882e26d804a20c803644291422c18d1e1f890e23528fd62a18406400a0f229390362b9839a33583220d8836a43386ae8b1a1aa4198e1e1f18eba3df870a1df8d6e11e8c9630284ce2309a3e25fa2753f5d10a3f590831fb90353f5cfd644287e2438839e4008ae6420a0f229a912e68ac2c23d750833358cf63d5912d32bcb7a32b9109413ca8683c4fab1f887ea1ab4caf2de9a4668a88122de90e201080364208562695906619686523ea904e32b91421fa87ee433903607884a606d9c69695c5321598c5e3149ea1693df027c586b678b5a471f8914168fdf161c79e6168acb7a208804242091421fb87e21fa90364388562433831268a867e42b87c6317906668ccc5214c862e79d5a2b352839e20d88321df8ec66cc83da06c81b60708faa447898625748df07488de2574aa73818f7e2a98d6d685caea27a59df2788859672e1960a880160bb59b72fca1b53d5ca5a3d559a72f38c2e2de599b30d8559665c1c20f84c933249a6e6aa86166774f4b08299a53a1c01600681f511ac46a3a18f49386cbda1418ba61258016132446b685881a11a9996685881a11a80a63869fee1c3999a0999a2a67299b568acbaa800435f058835d689ccd22de5a1f)) (q (ReplayFast.packedGroup 6 0x6779115890c5260de623f4a7863a5f9621f337963d6ecdbb207f9b09598c31e59861178459d41774c57e7745b832cf9b81845dd7215d9bb183bccfe14f609b6458cde61457132e4a3b15c3ca4e7e0a1155c1c3220c688014d5c316826520b5c3920a5c193555c2cc7666d57075c484220d2520b5c3920a0d25593349967d37dca5e0b08df60d3520b0ce97123b89b4a5c1833a5c48ee26d2896a1059592109898248280ea297830a85e97095c1c9965c14f373858f355c4e19e5c45d23918a28235f5b172f49796226885a29a8c0d4a0cc0a3018d266c5469b1a6a23e7489e711a6ddf278a857277742fb0be97d21f8980d0bec2fa4a043cf06283cd0bec2fa60344cf2d48bda14f9e5d0becd4a60282fa4e48a86347a0ee1fb95ca1de871a5d28812206839e1c6a1aa3878eba1df871e133851275a42fb83b980a0be881220687621d796865ec865233c970e314869a76f60ef204881a76a5f630398a5a7d881410bec2fa1479686206a0ee1969242602980e1fa904e83c97c24e48a7e1d880e604f9b0d83bc2fa1479686204881a6758e1a7c6ddaa75a84ee6c452bb13e84ee77352b72f38c1e32b529779684de789469b3178c22307980a870980d0bec69a204870e0be87160aa8faa60346971a59d151a6d80a5ec88121a692b65c386525ec88122e9849a16f80964a59f1a3599f114add7b2204856611d869b1a692ba83b92b684ee13a1af86d2780613b78486c67b960ef204929674552bb20497b21a69d3292092b70be92b11a6c7321a5e13a7c644771478eed0bed80a3328cce2d88b562d18812350a0fa29f93925fc82fa5ec86961a697c267992b61d89686197865214992425c3855625e80ea11d9b226cd857615e9ae22429b694add7f24e48812302865e14992b90beccca3338d4229f97f283e93924ad82f9679c51e30252b7204881a1d99686197852689092410beccce3329652600a0fa4e482c61ac8d4229f97f22d58b462049d160aa82fa01f92b65a1865e4aed24203a9b594adc4d66028d4229f8c094acc2aa7d187da1aa529720692964e4837a4c997c21d685265a152971d792835f087ea603526f218897206ea21d496cb9e413523f2b8a0ed486c976486521f25581ed47eca86347831a2c2840a8318aae2ad8aba293a1c280983fd473c40a93d51a70fc99e52c4caee2c44d334a58d321f892b934ccd324ae51730e6936a1e0817e8e04d334a5925a48787c64ac8d328d88422469917134cd2964738ab61fa91fa48f997a1318d3235f523f4a587ea49b925a48787c648f84a69449e51473d2b24a5a1f245c91a67e592b5469d2961fa926e4a08d4a1fb91ce0e7925a48787c6206a1aa4698e1e2b98f5e3818eba3df82ba4da87821df817e14b867a17aa1121c465373358d6d487d21e4ad6533050a1368be521f48792b24a09296469a53210591ce4aea22a1fa8cd68b1926d94ce19e4ac525b49692961fa92b994bc2fe0e0525b49b925a4a0a52e81991cd94bd2961fb92b98bec39a8be65134a58762944917194acd4a8be6527352879d850e1422de652317a86fa179651f03584c9946cae6833651726e8a4d944d2b2943caee87c650b0c781127df650728c8a160e041ab06781aa0135a1f26d89ba2b18aca68765037279dc61b59da993fcba221664fb220883d93dca7a2c744cf75a9a120edcbda0ed84ce0348a4d3a4ce9211c64f300a801a04d64ef76484da75a5f077c19cba78c86ca7805f077c19d061b19d317c1c6da1b09f0593ac02a006812d939c29e0b44e6f32f868d372cb921b6806e11c41cb0558b260728dca39b64af1c7a4ad938c4de11c64df107a0c582aca5e82a64db181872d0f3c3020f364d702da26587cc4228314d8f2648d8d0dfc37e87c8379934c5ce67c42cf0a782cd5dfd2865df925d1bdc6f67d164cf2e78d3a34064cb00b803a07a64c70a983b9930c44e114852992fcb5a2d28cad92ecc8635f64b705b856192cc7be2085f531069f5192be03637f864e2cc868d92ac082929cba612664a3129969d927c16e154649b87181223b68529925c9be26c82fd924ccca1a863cf0e7a3cd923c7068d6648b02a805607f80f9909c01a07a62b78ada425921ca02282889127bca6e27b64837c19e321ad9f1991fc67e1d69ee591ec75a129867e792647729b8af239964731298621258c95a2588872078646f343913a340646b052819172ddcb61b29e1d8ade46a8ad858270c646b1638586700642778aa4268ad64672f9a205918cc3a155645f0af8f5d916c2a60bb645726ca4558c7e13e8c7a45726e8d0d7e7c97a7e764531fd8d361588c3a35f4d8f0768d8e1048ab22ae895e29183fd913cd5635f644b007801a1e685a61578b621aa64471e98c8d595c69e1a8802e2d584d10eac97a63d43a70e69655073c1ce0e983a930fcc3e15664430b0965d525d4961c450bb42ea43f0c88d268b763972fd8bee820521b3bf9fba486565b33b96598a4e396389565b29a9659363c4128a44103) (ReplayFast.packedGroup 6 0x1f187115c9c7ee86798115c7c9822c6571b0809ad959cc2fe005a425599dbfe6f3856a6fa55b71bfa329569c75e0af9c99568db2213a9dcd4b3d2ce14a559b1349fad565c31a92154ab8a4976950fdb3a7e1812d4d7c30e19f9fcd3baccf66d543473ba8345489ca5e82343475e8834a0a4ceea0a483464899043109a2490d1ceea0a487ee56c83462bba1f24d7937a26097864109f665dd504306e830a25ea19282a4cf30c281b633c83d93b8c65e30343473ba82921fb95b250f8eea1fa973a0a487ee56c87e25d484223b8a1aa529937a6d28a623888ae625a8ece3d782ba0d183426859f668a3883a5dd90425e154a32888d7d50fdfe25e4943e9439379526c97285e543f88894a54dfe27a6e15363916801a931535f0a49b4a3b88b194beca5e03aa17948acae2834521729ea28d3baceea0d252130fc81ed483e05691951bb70d8c9670c4eeb0a4a50e0a48a7681082923b89b4a25a94a233d84161098a767d9a28e48a87e24be91ba3ba95a25c697461faa0665cb4eeb29780ea3ba943e526830a85e51bb1f8920e46e92161faa06648452fb1f892fa4d693621faa0664d74eeb3ba95a6968971d3baca5e8418ee63baa40a3819596946959948ad4aa4df922a56d97265de978a29780ea0afa231528c29229da22a5bf973e5288bfe5de96664df830e2979672109841648a95b625e80ea85ea59559ce19e0a456679438291528c29229d8d423489492943829229d8ee281054936d29c222e888a630252235be8755482c51639446f733286f5419c6fe8a242930a4979d418d6660d34f5b6cf9b2a1369b1d3a6db0e6649d6539dc07e8634d6b03c9b5933cdfbe7e74cb704884350a4c2925e644cf33d82ed0a5c03601283368b9429334784ce4dd8292594978e2b782960d246db33782c63e0875e3a6429348284ce4dd8292488834a18e86da5dc8bee2ff87ea38a84c619a973612988931d89e3d1b6d20a13393760a492220d287e21b6974d1cbc0ea21881be25c822e83f89451b6c34a25e87ee56b839e8fc9fbe59c429334782922cf8b561b68d0e29a8bf22f3a44e0d287ea96a46db0d284ce33d978e2b793760a5c7ee56b9a2a52842934829066418829238a829633c8cea820a1c20d2863631890561fb87ea1f8978256b97365d381c21298e768f342970a48e2a48297220d287e25d382961fa973613186d90a5c34a1f887d10a4c34a1f8974e352865e133937648290664188d1e34f8b9e2ffa0821fa97721fba1c25cd95ae8a0839e0a58292037872e5c88cf65e3873788894a11cbc39e0c48a5e1d7867e1cd877e2818ebe3b18ece3a99b32224872e8f38cb21839e6d0a5cee2819967e5c8429356b87ea19788220a4852a1bf9b865d6801600682960a0895207d42935cd83123189066418a0824828b060f49e161348292035896a293a24626e9491133d062419979a347a0fa2e7834a1338bf28208cb635a92221068122208a49a78587a135ad79a4199062347a0fa2e784ce2fca0828708c622ff97720d287ee56b87ea5cd83121f8974e0e78d4a48281b649ba3ce5e08e1e31d8eba3c6a0325c84cb75e690664188d1e83e8b9e1338bf2820a1c23188bfe5dc834a1fb95ae1fa97360c487e25d3839e335920a189865e149881a488837a06d897a49b82ba8f397823878e264159f7a3d68ce632d978e35a8fab29589d5133d79a347a0fa2e7834a1fa97361f88a864828e2a7f28636129a5aa3eaa3b219a88127939e5296c8c0a2f384ce3259a3d96cdf52049a06a96bd2ba6cb63b338a86360d29e422059d5d3eaccea1ba8faa8ec881a79065ab38a97365d3920a5c8a492792c71a129875a19f9fca792656b7909c761839e717f2cb0665ea56a8d346db129867e79386a27e39fca3329cce77386da79964430e48a5a91065a70c38359968cae69174ea33a8872d527c04201283ba527659f0e4a101966c0e684763c30e7a3c1965e28e5e24df703a8df5597c39259749ff27f8735964c6be39b47971e487963a3658f307853d258c96207b476b3aa87693cacd163ca658b36980fd92bc29e92b658704ca58300a81ad1dac71e1da63e3144a09d6ebdbae6ed4f338f89dbd366c9ce3668f31146c082146657f75f85767535d3f2d88d0d6ebddbe15f9d7d6eadd3e6eb856a6ea5d3f160856e74f657b1bf9b85921c1221e85ff73c08e1e7fd5d437579d421389b0927dc09e27d43e725ea21606d8dce3759fba3b3a4860f965773498a861dbc76e350657319781220a0656f2188972251656b2b2a1c1959ca6a83c65631099f95957ccf681d655b2bb898224865572b882c20f065537eea209073ca86073654f107a4f5952c8ba0de411f047838127bccf627b65179459055951e30e6bd9369950e13694a638f29f8d1e83c8cf233aa3968e3653f0c5a04d94ec952322648f2eea48d944c00e001871e1a39fc32cc84b52cbe0363d89fc22cb8f3928dca362878a4628a979614988a2302484b2bc884a24763b30c582d68136383)))) (q (q (q (ReplayFast.packedGroup 6 0x8f19ec56f5dbd6160858a15b9de16f5dbc26f5856a6fc5bc315c85866f05d032eaa455731cb3e2d08c8172dccca1d55cb300d80420785c431a5878a3fe47332908d7a25646971a5873272e86d274c5bff84ea4816fac02e00e81e138ecc823928e39342cb9e34251a70fc824e206842a10d8a7a8a391a56eac98210d521748584296a2cc1a184815212ca00e15047b31ec9a896e9c05608680f92c8c50e2c85b9b70d9e2e1639f356e5c2aa0bc56675999b9677b856e7765b97160857679b5b876eaa11541fc2e65e289822bb8b1a0b9978a260882e20d8aee24888327e49b8608e948e1fb907d6e1d78a0b988362d988322d68c82260895927cc64627c5b3f056823e25480ca07a41cb18581c942fc07642f59af01599ad5cdc16e5cd4df72978df56cec41a95c5b2b2e1a4f9565c9be5654b8316b8b816c7cc1e7ff5aeb08da3696b5c6e29125a9f330a4cd523c8365235a576a782e5680c5ba6954c3f1759a0105dc17630f5a3f2bc96595e4dcc60b9578f86fa3ad597ca5e8f6559728ca2d1523e40e0b951472bca3bd44dc0960bb513394397b1448d74a13480d2815511b0e7a5428c351170e4a07143ae2b617c8345438c34203f50bf2e58e4611b50b72e29f4140fdd4242d903e74e50b713a84e63d648572bc885541ae042269503f13c9d6540ecb4274f502b6e69ba61af9b95408cb8a8b3500b1b095953f7c71e5344fb374e9d621ad9d653ebcfae75b85fe7564faf18185f67614f6b11e8c092a3c2fe013831e3da49ff19f839e0c4875e917965e2a389fd3e9c47a7ea4df725c9ae9292caee2b649f3062822927ae0521c189e90cbc82e009804a0bba37627c42e7292832e37d82e640887e240f4df70cb902a292ca4a3e98df64454fa72928fae1f8978a2d98b6e2d28fa62bb87be1ee9f96958906a317978e42d8d0e2078fb2314864644d8cde7b84fa72928fae1f8978a402832e3e98026012804200d8aee958a1f20798fb23f784ce06e903a0bc9c45428c4268934a4b0b990ea5e28fae0b990d60cb911a87c8ab629250872968ae23879f7a428a3e937dcfae2d98b5a3478c8691349470e483e10cbd0e23eb978a25182e6435832e44c8fc63e88026012804200d8ff613391020bc82c207a90850cbcfa23e9897629d832e42f840a3f184ce3fd830e4409f663f18df63e850e33eb82e644890e21f79109448ca7644851330c6804200d81ea7e850873e99c421fe81be42150e72bc913940ec2be5e490b5401d78a20b88362d98b4a2679ad62bb9b1e2484fdb0c283925234faf44382e643987e2451435b1099fe10b9c35a4019a3e3e98b662db8b762d68b4a32b91461fb903a0b991323eba50e3f64faf0b0a0de3809fba67790423eb42e720b9fe20b99a161098fda0ae8fae8378e027ee99dd6c7c1a63175b0f0c29f616b6c4128925acb685a06a7085aab0e7a3c968fc35a4435a2b03a8bfe43c4eff3bfa56d677c39e8cd579320b82ba0b0905e44d572b1d7867e7404ffb3fe9cb21af86c672d55ab8a1834528eca3a35055971b39d9d049c1220498c09447ddfe7ac856a79f435b0d69789292cd1e2d98b5a92e435b3e9835a4478a4a8b08fa1292ca4a40a831a8e04a4b3528afe42090be06ea3ce3878f7e0c4839e8e08a4a83e8ff67d98cd62b990f2449cd6e325926d447e50e0d64947105a19d0d6c9460d6877a2bb9f96105911d0d6ca7640a8fc60cb84ce3fd90be440835a3e89123104a0050d6ca5a0c382c28378e0a37c92260d690f22ff904937dcdf643c511b29d8afe4464f8f1339101251c39e0f5877a3e98f8e06e911e3f1830a25d905a3898f0a3769f66251511f2bb8a762bf89b601280420ee9aca446cd1e1fa82953e4cae60b097293e3ca762bb8f8e4468fa13e3caee0f58a762bf877a26d804a0109f9610983ba1338f923e38d326b2a2363c5494743c886203a8946328822d446c99e2c34403100959543ec31a67750db19f9d05430cf56428ccd688a44cf20b80260129a161339c21417ca6a33d89f13e9cfa643e42e72ba82e53e9cfa6448502f1f195a93fedcb26aa86ba1b09e1d3f2c52292a4fa73f290c23e98b4a2db979234396fe4474fcb3e997920098b6e0128b4a44782fe3fe8fca7ba8d0e8364ffb5e4911a3e991de4284f333cc9d4d3e9d7924468ffa449902e3e9911e2bf96fe4208cd63c58fc93e9d12640b8ffa5e4911a8888fca2a1905e3e9841a801911d417d12640b9a2a43690c23fe9792446a2223f283120e680260f78e1e381a0de4da82ba062905e1f19a3e44751271fb912568fca86108837a80f882209ea54a149837d68ac7e2449579320b979233d9c22447432f349832d5e4d78a5e3c82e009804a685a0460bb432f2c2832e8b9578b2db97872dd8b4a2d98b5a32b5783295a1015ded90e31b97e95dde27a929577316d90654bec30a4be57533099ffd5d1c0961be848d5cfcbba90e573b20882425cdc3f28d94c733068c715c9c7ee5c9841660357275c987ee603572f) (ReplayFast.packedGroup 6 0x1aea4ad053c9ba26f878a1aa40fb0039a6a13f9a7a0009a221ac86e292b9a71026c0026888ba665d800e69a84fe69e808e173a4d21278eda14286b21b899ee6929a720d0a4ae1da406f11e8345014c9b226f8a32285a52d003c00268880520009a22003806e4199a7901bc0021479a21003c0026889a96003851e0009a220258ba6125400f69d800e67b80026888a322858382147800e65d83420009a2226c9fda69f89ce4d184ee3869a49003c002688800e014c5b669e400f00099d6688400b2f38009000da760009a79002c9ba26d8b9a56740073078c85000d9fe00080061708266207866d001c00665d84fa66a806600084ae0e8805269289b22f6851214e99d202a814a00299ae0ce834267ba296132400b10f8da636a8e3611c97122ca9a9636086ea1c09a720a799ed001c50e000d9fe69a84f20e88052692800200180be12d807a09699ee01b800a1619a862459a7e2e5847239096f620f887a1458135002c4f226c800a8af90be69f400b12d99ee01b83a213c846638f8eb20149a4a02f807a096887a8ba8131001c00269a84f20e89976001805a1619a86245890a69f9a822e588823918471001d97601684f20e88052692845226d89be1198e425bd8db2001800a67480ca056804e02299ee0038342198400f26d89be11480ca056804e02299ee2f6890a6a18b8a23f9b3e69f9a1e2108b9e2739a95002c0aa08280f9001d97601683a213c84663908db20149a4a26c887a00199ee756808a0cea4fe69f88826a0890a6a18c9a6a39b3e3d299d1001d97601683a213c84663908db20149a4a12b8a3228582ba0d083821a19a7e2209a82001820a6749b3e6a3890a3269a85001c8826a0826a45587c6459400369a84f212b83a20149a4a26c99aa01985821198e323908dfe3708db21179976085800221e800a69fa4fe026800667b400b01983a21198e4236c8dc238f8f6638c8dfe12b8b9600280070d080f60018191002d96626a99ee06587021b99a9669c8cbe338887e22189c60648006003814e03d8e6e0f1833e1c88f35000c216922800203e99d20d0800a67b87021b99a9669c8e6e1c69b75117cbda69a99aa160845e26c85168af8e2a69f85e62e68c0a21e90bd12bc3a20149a4a12b99ee19399761dc868e69a84f22cc4b9317983452ccc9b2145969a0b0946d1dcc64e65d84ae67b806e0e8805269289b21a39a6a13ca2be6739a7e1c68b9611c8e3e3ac87711a3c64e65d850f0149a4a1438e51193c4ae67b83a20149a4a11489ba26d89b228c8a1603784fa0d083824cb93a61939a9637289ce3909a7e36c8bda1448ba269a86862de868e66a858231593591a3da6a1179a8616185e64d6468726c809293f88fe21e86636a08222000464f0e88a1612b8a32037838267b834213e932e01b80526929d026a1a3de39096f636c864e66a866267480aa03d820a1449a69198da861148aca2b189b626f80ca056804e0249a7e6ca9a826cf8c4226e89b626c99b6342464f0e884fa7409a868f78e4236c84ae67b83420149a4a117817e16399ae0d199d214e85e512bc3a226c82f60ce89be0bf807e65d84fa0269a7e2e584aa66a806611ca2f238f43a31ac86d20e89a9512ac08a92543a32e7a455014c4a201486b21ad9d9e5659a7a1e29a71014c4de26c80523908db20e88b962e28b9269f9a866a589168af99aa65d806602b9d6e03e80f621e83422ed99ed0e8c3a21c79a7226e871a26f86ae1e29a790e8c3a266a80524389a7e01d8e4236c8e3237fa03613784a21179a7a12b997602b864e12a8bc66a38686674860269a8812170866e07e826e198468765d9a7e1a38b321a19a692ccc62614a8b322f2a0c12ccd97669f8a2a2859a82230888208891f11a3c1fa08f866303e88826a044af1989a6a36484ae12a8b3200280b21a399d269c845a7614d9318099d26ba8bcb0fc99fd198c812170825e14986611a1c812170866d0e8c3a210f84de0148e4238ca03637f90e269f807669e99fe20996f620584b667b86862f280726a546871288a2e28c875669c871e944829e1a18d9e1de80b27f999d12f2c9ba26f878a1ba86a912dc9b226f807e75843a301490e269f80763908db238c8dfe80d84de65989aa26c997602b9d6e75080f603e99ee0ce8a5e0cf887e69e82f61c086e66a59a721c7a59288e84b60e88bca3648ec63528781438ce4236c90e266a9de226c9dfe8af997577fc06613789b226f80ae75b9d4203d99ee0ce82f175bc1fe75b5de31378086026997667b80ae0d09d4266b9d6f08599d267f91a669a50e33908db213789b2024a2be93f997621e805a02b80fe438833a75699ed014c0521378b962e29a7e6a1891666aa2d61599b1e23e9a8e3279a81014e4e2014805a01b997667b9d6e67f5d9f1ac86b69049a71761c07a26d89be056a3b575bc9b226f9d630db82f1756c9b226fa3d5750c4e201686ce0d099c69385d3f15985726fb8eda6e35d3b7b59c0215f9e71696e3c6696856e7a45bf3)) (q (ReplayFast.packedGroup 6 0x2b98d4e3548d4638d82be3d48e0a385a0223e18f823918eb23e3a22a3358d0e35b8f362de844e8f99d0674586b672e4f3729d8ab62fc8bce5dd8c966934eb32e3887d391c67a2ca4e3735a8bca0e68e364fc97827d993e938dc87e29d8ab62c39f9638d899e10a4e373f08fc621f8ab63919f9512dc87e35587ca35a8bca353871a1a88e3e19f84b68198e6e4c38e360bd93f20b29d0538dcab67e584124598fc23f18a763538d523608b7a38d93ee0fc9c7a06f938d39bc39a0af875e3d48e0a3a58e6e88a44b72f28e3e3558d4e1c686a21f284b64fd4e6f33586dd38fce3e6134e473538d522ad8a6a3478d822de8aca2c183ee83d4e3f4e8887e3478d6a2f2839a29d8e3e612a1223d54e3f21f8a762ad8b0e7e590924268d561f28d4e3548d822de899e495842a38d984635d83f238f97a938dcd1e21b83ee7e64dab0b282be4fc4c9b006a169169d8925f8867e7c085a6793487f6478d6a2f2839a2ad8c9a29ea0b68318b0e61489962608e3621f9622819989521fcab6353887e0d88d562b28b0634d8da938dd8fa5e09915326d8527d98ab63558d6a2f2839a3268b0e2c5899e10a93fa0af8f523828df24a798fa489830e372c7fe6254c9b2948a6284093f20bd82be3264dab483887e8d487552f2cbca355982a36a87ee5764dab36a8d562f2982a2ad8dca29da5624948d562ada1f24e78b0e25a89968a3982e4be9831372cd5660d8bcb36a8d6a3558e362f28dca62f98c2355a5a24f38a860e48ab62c3a4de25a927e5e0923e62d8e02262a40a62e4dcb35a8daa38d8bca355a5a24f398c22ad9f9635590d63538d524348d1e2a18d822de8dca1f28aca2c1a0f62fc977614383625af987e1d6a3792f2cd6a38d839236a8ae63558d462ad8bca87c8a7695887ea2c3a5a24ed91620c48ef23878e063df923e4f6a566265a28e33593d244993d52f2cd564378d4e354a4be36a8e363538d523558e6e391a39666d97d210698ce5b18bca4a14e6f35a8e362b98d5691793dd391cd4e3548d561fa99b666797d2620a25a5b14e373918d5638d87ee5824e373918d6a36a8d562ad87ee87c9f961fa8e3657b82be1d7881636a8b8a7454e4736a8d4e3548d562b58ace2b28ab61f290d243596066309f9629da0b610493ce49f8d761ff83ee0fc9f7661f97ce47798be3608b7a21b98ba38fcc6e06f9c8936acd566318d5660e8d6a3558ab636aa1f26384e371fb930936acd562b393e263882be1fb960e0e4830a3d48e023829fba37ca0220f68f8206c98de0d6928a06e92266359f6a6344d6b3558e365438d6a3558d4e36a86a238f8e36354955a2a190023ff94fe53199b6792948136ac7ea36a4e3f38d94e135acd6a4ba8e3736a8d6a3558ab61fba1f24b292d64b787ea81992d936ad52a35a92e23fd8ff236a8dcb3538d5614386a136acdaa51e8d6a4b894da35595063fd8ff21f2850e91f94f136acff63fc8d4e35499b535ace3636a8dca35587ca5498ff63fc833a3538d522ad9f9629da3962c3951a66d947a852876635a4e373728daa0ce8d4e3558d462ad8e361fa86a235d87ee38f9f9629da56288a8b8e2e288162c3a46e22984b652c944a46594f60e78cf112dc75e12d4e3f53194fe516875e19f839e7bc9ee61df88123af9eb23a9a4d938dcd5654394b638d87ea53b4e372ad8a762c3896a35587ee513830a958919a1d7976a3888e2637c8dda82a950a2ffa2160399475386c75e1b74dcb5388d5653594da1fb94460e78ab636aa5624648fe63f8a3965378cf252b4dab539952a1fb952a3559512517a0661fa9501367c2c65484d9b2e7a095364cb9e8364d832e88b9e8144d0b74b8ca273c4ce306f863a71d4c9b3418c9932fd14621289e6069853d326c7ca8269d312f7c41a0c8a0bd2f2c0ee0f94bb72f991212e3cb9e88a4b8b3478d4e3548aca2ad8b060bda3e629a88425948cee2de97960fb99c92ccd6b619f96c52cae0de0c0c30294949c72c1a43e26dd08214349ab2988e6521dcbde21d487f29b8e65210c04a009882e0bb91391dce02a2eea46d1dacd767c546e31838616798468f790861a7b6468717786638838345193c5e21a68345169c61a1849c7a92d9e81143cd4e3548aca2c183222a1a39666d979695d44f32a1a09512dc67e7b944af0fc825210d44732e6a001119cb8200043a311589ba26d83a1117da3613c9aad10fcac626c8aae7fe88a624a43a330aa0e50cfc5a60d1419726e89b6869414f1f0834903ec9ba26d975503dc3f210c409b2b2a3a5003cac624b400326c80026889a7a00399d63f2a2be17385d21bf86fa1b89a7e66a9a866a59a7667b9a722e38d99003da7665d80026889a7a03e99ee0d08a1628c83820039a6a13f844e2b189ba26d89b22ab8ba602699aa03d850a2f693462de814e1bf9a962739a7e7fe9fda2298c5624a414f69e80026888ac62ab8eee80a85d224b40fb26c89be02586fa0bf40f769280ae015800e69a821613f9a7a0d080f636980fa0539a72) (ReplayFast.packedGroup 6 0x1b486be77a46c77b29dee1b19eb12e2ca2e7e09669271c40a3f549b71bca32901acb8601a883d07ac16e07a48970648dba6e9487f115a44668948433149bba760857675547732bca0c9143ca6a29343f72f38c1e3208d7a35d93720fd837e05a88ed0fdcba22268a4e3008a6a216a2f60fd88ed0f7caf2853438b2e999e50dfc0c60e2435b2e9851e301429329f88c1060cbb21748ed9050c1821fa837e050a3e60608d6a2f2839a0a4906e42a8fba01180323538aca2ad8b061fb90160cda222429835a2989b4a26a9a163e58d1e33c8a4e225909d0a4c37e050a3e61138b4e116818235a8bca35382922708d0e3fe42932b982923ef87ee8198fb50a4c45a0af82925ca90c643287ee0d6901e12d8f990a4c2be41c89fe1fb9011050c37e0a481420608bca35a83de1faa5a2143a0664ef450f2b98ab60b2850e12da0664f0915e95893c5143e0664e143df06087ea0df82920bd81420608d6a2f283de1438d5635386a20df82f60608d6a2f2839a1fb877239b89b5143c7ee58e86da57e43df0f787ee4c643df3558d4e1a887ee4c587724c182ca14390d90a4c142336837e0608bca3538d5631282920f792fe4c6835a7f8914e18e88421a8930619f88167ad43df0f788431fa81810f7c2923128142336837e0608d6a2f2a0662b98d4e2ad93864f0835a45784b60ae83de26a429306087ea31281422f28d6a2b98d460a4a0ce3808eb6829a5a257f42933538d6a05082be3128cda0df81822f28ae63548d462ad8842959965a3358b7a0a49f968338e163e18d6e32a850e2e29cf1143cab62059f950a4c39a0a4867e1d7a0665728bf2143429396895f9050c1821fb8e360df81822ad829205093ae95893a90a4d7b695897b1050cd7606087ea3368d6a2f2839a3518ab60a4887e0508e1e3ae878214b89c689b85fe3eb9b7671649c776686121859d5e6dd9c490a4c1821fa8e363368d6a2f2839a3538d523518ab6109981e57890ae61ca1aa8888e1e61b8eba959965a29a878294a8cd62de852e0a48bf25dd89c538dccda0df818235a8bca3538d522ad87ea38d8e4656e930240695d6470863a21f881610b9ec22e387622de8bf255b4ea320585e9391cd6a0df8bca0608cda38d839a2b983de5ec925e4ea84b633ca2220ae985e299986d0f7cd721fa839a2b98d4e3548d462b28ab62c19f9629d881683c82962e38cd666d8b7a1a0a0f60c183de3878e063ae8f7e45c8d6e314834538dc39a61c97b657992624eb8cf27d99861336c18220481821fa881a33681821948e3538fc53e3178bb26ff4e370d18ad62b28ab62c18c525d49dbd336ce363538ab61a08e3e8728cd938fc5be3364e370df8d5635386a22ad9daa7539da21ad8e367e5981e1c7999e75a4e375a89821336ddbe3599dc531adb723599b6921fc87e5794c4b1fb81812edcca672f4aa787b8016899450f1439585280ce02280a551271c39a2b981423878e063df83ca35b817e31185e526dd5f63378f5524fc75a19f850d21fdf96578479f24f90591dccd06887931e0af9ef6744476b005a189169c2be1d9a599143c4a63a844b70e69b268c3437f0608d6a2f2850e16984b62a187ea3558d4e1a88772496904e2ada1f23548ace1da82ba813a46e0de8306291882e02188b281990ca62799b6669837e5f09aaa628898625647732a18ab687c87ee3538d5240d95fa40c99b65619e4a572476b4968a863478ab687c839a3538ace2b28b0681990ca433a39682099a662797c283d8bd60c19aaa628896606c83da4628e1d12dcbca06085a62ada1f21fb87ea12d45a735a8bca060850e1fa8d5635386a22ada1f22b587ee0e68ae63548ace35190aa57890ae60797b20c4a1aa3878e063ae83c60f287820ae817e14b82b661c904e2a1925a8e5a04e91b99b60de985e0c780866aa804e0df98660748179143cab687c87ee10687ea35d8816206850e2ada1f21fb8d4e3548d5642a95e242b925e5ec987218ea54644681b605f972271d99b68bda4b68d0450f3558d4e1a8850e19f977e57e97c218ea30e7b69ec23878c961af86ba2a9450f7ad8ca27c044b7591a06662a4183143887e12d818242e876a6244183143818221f84b635587ca2f28d4e1c686a21dc8a86347831a1c68d523558aca2c18d762ed85a51dccbca060850e819961d1a0e48e1dc450f060887e12d8d561f28d6a2f2879e2ada0b6355850e1a08e1e8c390261da88011e7cab6937a0b64728f9e819876a49a46832ada0b61438e1e1a0a066570476b2c189b51a0cab682d8a8627195f2251a28e8fd450f0e68ae63518e063ae8f7e837879e83a86ba35b8c961da418321f84b62a1833a35a8bca0e68ae63518ab6425908e4269092613a0b6937850e5779256606a1aa0c48e1e3898e063ae8f7e3c2a0de0f2a0721e0a52606181821a09f668a3984261181ba6aaa56e3068c6a1508e6a3798f4e9398c4a3368d6d12dce3e38d93f635a84b638d98921ffa5a25874e3721f8d561f28d6a2f2839a))) (q (q (ReplayFast.packedGroup 4 0x59d969255b81b65a987ea715a2f66fa8f4a36e8f677f882fd3d2e30e3898dda3d2a216037837a4cba3f25a59f665a74f4b25e969684b969d336cb32336a08a5be8f65336cf4a2ccddaa76886b61af86ba7719d4e9239c9d0e9c81219487de1f98f8e3368fb62cc9fe20bda5023359da23ee96aa51c93325ac8a5a0e94fbb19f933656994753eddf8e924a501336c7ee196865233696ed3e6e5028ca8f652cccb327684cdb0c69fe293da1f229e8aba7ba83fe0e18cda01f80b626281353e3c7ee19496a53e1cb568064f6776a9d4e1b39c9d3d3dd5276b86b67694f4b3d2a5027f7801e26d4f4b025a3522d18499045c41a04583793cdc31e9004e6f2b38d762594e2b2bc8a6a8144dbb56196ea5ad96c652096d236e96ee2a19fca38aa0665a74e2b5a1904e3358d4a0e48ae639b8e2a3ace52a3148eb63de8d6d39bc7c686aa136391cd4a0e4878214ba5262b9a1aa3878e063df936a35b817e31185ea2068e3776a871e75a4dbb5bb934a968a2225a7998e5b848d72bc88d535ac41a048865e9268ba614a4ccf1a8a492333a0f9336e4ca59c4c4b0e0837a0c68435301ca768a34bcb6f59df679d857670146d30bd9b961c346c71b186d27af86b677e46d3) (ReplayFast.packedGroup 3 0x4d34fbf1fa86525ac96e63eece4629d9fc93e6c7ea1fb946a2bb8f993eddfe259e96aa55d96c24cd976a5b2908651d4e4786a8e1e3ae8e061f1a0de9498e460aea3252cccf4a1f887ea1fb865a19491e247a91b647b83122cc91fd3e6e1f24d98b1a7e5896a562934e5b694aa5ae4f4b3d286522bb9f965bc4f8f03a957d3d2c6525bb4cdb0c8a1567df8c0d2cccaee84b8b1a47c89826aa91f50e9ccda0e987da20486525a78b323d28f9a940801e7464f4b2cc92b21bd8b468d6a089336c65220483a61f896a67f88aee8319f960bd8d0694043a70e98812196865233691e6)) (ReplayFast.packedGroup 2 0xf4b00b82ae8814cdb2f699a23364e9b528a34d2ccc0e61d88e990e9c3a63d287e21fa87ee1948db90e9cb323d287e21fa87ee1949fe29438fb60e995824bd958a88a943a3359a450e9c6523d283a61fb87ea1f88b329438fb67f88f9a3efa2224cc8fba))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(1,32140283086),(2,32140273314),(3,16247379822732),(4,7154040715702963204),(20,14524008960132),(24,14315832778760),(26,22279759104525),(27,24337795628),(28,43517250069),(38,66968787),(41,58550957),(51,4439367835568381575),(61,15418974875791),(62,8636626986706594),(64,13766481484425),(65,4402422316165802544),(69,13283433194117),(71,7611458537465989),(73,15836121473673),(74,8742041708470921),(79,13766483845257),(80,66975412),(81,6838640511356036),(83,13219555797548),(93,53303467),(96,31859231381),(101,16868411287202),(102,3500891359399975558),(106,6837678436326022),(114,2002345645007969798),(115,4492423457056567953),(122,14179201261190),(123,27690344591),(124,33346392261),(164,8775229331048584),(165,4439367833563511960),(172,16174088808091),(173,12252776573075),(179,4973807084423358980),(185,105667),(189,28501422229),(190,30115455534),(192,38267544605),(201,23932512403),(202,6838365632402564),(203,8740596324591768),(207,25412061740),(209,88108),(210,50419756),(212,3100011436192793),(214,33346380453),(215,62215821),(222,21515020424),(223,20304699018),(226,30922597029),(232,31870002859),(233,13286660980776),(234,15420056707601),(236,32140282028),(237,4439367835576783015),(239,38125447180),(243,5677775588994590737),(244,32125832847),(246,19657937923086),(247,16246439517836),(248,38394409998),(249,5022838170120),(253,4313794397668188303),(255,11016497343630),(256,17133874262673),(271,16246168177292),(273,21594305742362),(274,33340870793),(279,14525085540905),(281,31864998442),(282,29979929265),(283,20075359784997),(284,62216363),(285,24205678757),(291,12392635386500),(292,15692245061797),(293,15691170269828),(294,15692244011652),(295,15692245060228),(298,28367202957),(299,15421264708239),(300,10351839440555529),(301,1659403774809352209),(304,24471752326),(305,30917873831),(306,30914203270),(307,17141404632728),(308,30917873286),(316,33484271257),(323,4494255868762229910),(326,15691842407049),(333,16862759955090),(334,46485135),(335,32945591468),(336,10492233332577802),(337,10492234943714826),(340,25009673866),(341,31455795371),(342,31452124810),(343,16105367230090),(344,31455794826),(361,1659192255990739473),(391,10642110780560422),(403,16243075667108),(408,6626779710703756),(416,8636830850306213),(417,12942928595084),(418,5516420955713332775),(419,4294053624130067983),(420,7048439326118534),(421,16792828323893),(422,8316454741559341),(423,12806297577106),(424,16655125670067),(425,16654588274322),(426,16655125145234),(427,16655125669522),(433,8597242521872944),(436,4402985264509692548),(438,5849088813593),(439,5552520190062520852),(440,8386822111254031),(443,1163393298678892761524872),(445,32931145365),(459,1984368424414622225),(460,17556672978634),(461,7893130517954073),(474,24199113351),(475,8777844568199336),(476,17208512716442),(481,15418142515729),(485,8353980144252557),(487,1089945952003782355985),(488,17132664728712),(492,7826077127374507),(527,22278551144964),(528,8315216177731629),(529,22278554290692),(530,16246439515337),(532,32809272021),(533,29046941829),(534,15696547383940),(538,8670639898833543),(541,16451656322694),(543,605626866778567735608170122),(548,3176378529460014105),(549,196186399713845947398360068),(550,8670639496202902),(551,8670639498302102),(555,12186336434820),(565,16246436337803),(566,4241138670512977038),(567,27835835019),(571,8812409389681306),(572,31871060013),(580,53310635),(585,31730010252),(588,31869461163),(591,2199836282807144986),(592,11759150178276366),(593,38394411534),(598,16383207118022),(599,14321487285390),(600,4294759097229713034),(601,16383071587470),(618,4476100939863124116),(621,16860340898436),(625,17141390455444),(628,11970670340647492),(629,11970670340647444),(633,64072393),(634,7755433906367141),(635,17140733536921),(636,9575652813709838),(637,16797136145029),(639,1064788298824954388),(640,38275399197),(643,7261194129260047),(644,7642263195390348310),(653,30653899401),(654,33484291800),(658,8811584755963034),(665,55939732),(672,13833189533832),(675,469914741051359855680754820),(676,14592727393421),(677,32138447566),(681,14179335478925),(682,7516303143849202714),(687,44125830),(707,30256771280),(708,30255718048),(709,30256771232),(710,30256767136),(711,30255718560),(712,32124522121),(713,20493313791503),(714,7931968020),(715,13689750181400079),(716,1681685762941780505105),(717,33350339752),(718,7083676930625537058),(735,33348770472),(736,62215845),(738,1178151740606210692957338),(739,34290911969),(740,8315629300946988),(747,3970641079784511620),(749,7330603511896629),(752,11842739051140),(754,4257602202084890669),(759,13838566896273),(761,8142874722520726),(762,32123213453),(769,65389263),(771,65114280),(772,219929),(777,8354875116201114),(783,31853726349),(786,4042838305208869000),(794,16799277060104),(796,12885121757109291),(802,66707150),(803,32126883466),(804,4295285077714737711),(806,24199113355),(811,8530729333014690),(813,4041992300807139977),(815,8247808287675025),(819,8773714947696281),(820,17212950832818),(822,12598256681113),(824,6626775660256785),(828,2571693145469457),(831,33350342356),(833,33350330548),(834,16380514609172),(836,11757088458169870),(844,28491950096),(854,8847113526539938),(855,1088250721305268557792410),(858,3483440601131201169),(863,34291182830),(864,30793642197),(865,47011495),(866,7081983121665035268),(867,30253334161),(868,65391255),(869,12389946041485),(870,33480356023),(871,7472288143258133),(872,59093200),(874,7472301437368853),(875,203529),(876,207625),(878,7894105642318888),(880,207629),(881,199439),(882,17556802977334),(884,146193),(886,217873),(887,221969),(889,203541),(891,7050432593597062),(892,215833),(893,2784586084132881),(894,31585291913),(895,199475),(897,213789),(900,3176173414194881038),(901,221981),(902,5552520189927764500),(906,33484286660),(907,1206513730503194565161998),(909,12941583740467),(910,4584082117095671948),(911,8354801822292021),(913,1783377507554925755933),(914,34154073259),(916,44125833),(920,8600477307580562),(921,4476100595728869524),(923,17557209582734),(924,217901),(925,7049264363806857),(926,221999),(927,12393570708109),(928,44125839),(929,27690344069),(930,13654909810397200),(931,8812409389659277),(932,1025597568283200200196),(933,215861),(934,2356471858189852823719),(935,211767),(936,4258200749943112332),(937,215863),(939,160549),(940,2201844335442156058),(941,211771),(942,213819),(946,208751),(947,215881),(949,166669),(950,15693453019797),(951,33348215463),(952,17069324460689),(954,17141404625556),(955,24204365989),(956,38400704026),(957,219977),(958,17280321816716),(959,14538715437474318),(962,217935),(965,7982875949593),(966,4494221511301360290),(968,2236207379969595496098),(970,7448643595785505814),(971,4475326264253695640),(972,8316453934678061),(973,27017947271),(974,10492233063878159),(975,31858448555),(976,25010984589),(977,12806295212199),(978,1163827537165161588668051),(979,7330603515027509),(980,19523452548121),(981,7982875423769),(982,3176386031698072072),(983,6326360224276),(984,199467),(985,7928874739770500),(986,8108100512209573),(987,7568867561991580686),(988,603204246493442935081223322),(989,38394411545),(991,213885),(992,45656336921),(993,66709231),(994,7614145858209928),(995,1847706388204150333961),(996,28667437921305),(1001,4475042860834837140),(1002,11970670339854868),(1003,8385585190298159),(1004,6274247718627878),(1010,47270537),(1014,10068165572442649),(1015,3284957639704595996),(1022,16791486146613),(1025,99985),(1026,12253555608085),(1032,10281332988987913),(1034,4401786243832358924),(1035,8316799010820748),(1038,32945055924),(1039,6203878974492713),(1040,59081361),(1043,34290919577),(1045,4602202692574348450),(1046,10068163423644689),(1047,17139789556372),(1048,10033596720490504),(1050,7614214443188368),(1055,99886),(1064,30251778705),(1069,10281332988987908),(1070,17136962318902),(1072,4602448001866413081),(1081,33476151444),(1082,16243075664012),(1086,17556937981593),(1093,9998689913027089),(1094,4060769173009),(1095,3212767088512885805),(1096,4439649310554549415),(1097,919360823189293793603496977),(1100,13287058335790),(1101,12391691659922),(1114,7261744984531480),(1115,7084176679445128),(1116,1485445906190815136871965),(1129,46482063),(1134,16386960201740),(1139,30253596313),(1143,11422951961),(1150,8989156283858585),(1154,85641),(1155,2272956331818542517910),(1156,27691131023),(1157,7930734463761552),(1158,28395928567313),(1159,16450705760399),(1160,4440175010922441877),(1161,9856644067895313),(1162,19527747515417),(1167,19527753808410),(1174,34290911897),(1179,1984368422127414289),(1184,2125490676725077332118),(1189,3753620981390799401),(1197,8531073869922466),(1198,6626091412509193),(1203,6415673073930374),(1214,2820188411802129),(1225,17135753573012),(1237,1182643179314186465122948),(1239,10915272179083801),(1240,6556683961446549),(1242,38133316108),(1243,4087232486191633),(1244,62773983),(1247,4421283068725254309),(1280,11497396838026),(1295,305071053644831502460243746953),(1305,31869997224),(1314,4902736167321215502),(1315,27968486544),(1316,16798481492648),(1317,4476100042206569620),(1318,1588051654917759496),(1319,8811378325157022),(1369,32140267688),(1380,33476144821),(1382,2291546626202194481286),(1384,3392558813810020900),(1385,5639677412653593),(1386,8316454204688524),(1389,16861683075716),(1428,33484826837),(1429,12806297577127),(1431,739295472741445543944),(1432,4439367835569164935),(1433,6204153847115821),(1434,8777913827689634),(1435,9857472864203286),(1439,33484810933),(1440,15348109232169),(1469,207685),(1470,32932193941),(1471,33484292791),(1472,31856088719),(1473,25818641047),(1474,2356453985696663294626),(1475,1163910547654643625309334),(1477,27835048590),(1478,2887238926039522824),(1479,30256766624),(1481,50675246),(1483,8598273988844180),(1484,17066899288599),(1485,11772677398153),(1486,6803526734648457),(1487,32939009701),(1488,5848275627016),(1489,13011110677141),(1490,58553526),(1492,8353981491927194),(1494,15692245060237),(1495,19657938711054),(1496,38401752590),(1497,4602343361617167522),(1498,19661164658193),(1499,31856872077),(1500,16861685436581),(1501,7755433902166181),(1502,34145402991),(1504,5850967325210),(1505,63553731),(1506,114883),(1507,3897208610064773777),(1508,61981379),(1509,15904052192406),(1513,63822508),(1534,17070087217679),(1535,8951007966944271),(1626,20218434833935),(1627,24471752335),(1628,29976774697),(1630,32125833383),(1631,14818678721516040),(1634,17131724417160),(1635,34290903733),(1636,24471752329),(1637,19664385883674),(1638,32123213450),(1639,47796391),(1640,30914203273),(1641,8847939645572258),(1643,9291426235685385),(1645,8777570221380258),(1646,7365098001992836),(1647,16454611456137),(1648,29985414793),(1649,5279627789579062276),(1653,45173385),(1655,10068167183053329),(1658,15691170269837),(1660,23129574029),(1662,25009673869),(1664,46484109),(1669,30254925972),(1670,31049471626),(1671,4295746193206367394),(1674,4492459398247227913),(1676,8315629273374253),(1679,65391317),(1680,7258857692535430),(1681,7982883289625),(1685,66684558),(1686,4257602198841614893),(1688,4259644135578884772),(1689,8315613968881189),(1691,8315629272586789),(1698,2001149307240847881),(1700,13288137375889),(1703,64875188),(1706,2784589848002070),(1708,2272956331817456446089),(1714,15490522110117),(1715,13287198644896),(1716,13287197851793),(1717,13012050987653),(1718,59063953),(1721,26488166565),(1722,21243959945),(1725,147229),(1731,1533303605060973073),(1733,2134714048761793948804),(1734,2179820093677761491481),(1735,62773932),(1737,19734845469716),(1740,219935),(1742,6802217978109068),(1746,59091664),(1747,2092913033848825864),(1749,32808217236),(1751,4902736579635454472),(1757,47795855),(1758,14868010840724),(1759,66974951),(1760,62246572),(1761,6204153852401709),(1766,4295743298379766829),(1770,7367784510340240),(1771,8316453933619245),(1772,3176173276195987983),(1776,3068227619003849228),(1778,3212766672973224491),(1781,8315216172442157),(1788,4257602198841614381),(1791,16792832002101),(1800,32808217284),(1808,16792694106165),(1836,26213949583),(1837,8672224468618390),(1839,7330603511881781),(1841,66707173),(1856,32945579700),(1858,3212766661833941013),(1862,16860746704530),(1864,17556532975787),(1870,4258024827672092717),(1871,1078270508649607589013516),(1878,28359862925),(1906,22860613667),(1908,1626381703966952278029),(1909,4257672983957496877),(1921,8636623757608107),(1922,8315765930383413),(1923,14592727389828),(1925,34291142295),(1985,8597929985124405),(1990,12941583781929),(2001,16654588274325),(2002,8811378329066123),(2003,17137095488148),(2004,13838559029393),(2005,38400704029),(2006,33350339784),(2007,850136516596331980808),(2009,115401),(2011,54366862),(2012,30253355662),(2014,213845),(2015,13834129845384),(2016,8425243860378778),(2017,15147331818117),(2018,32138435755),(2019,12806297577109),(2020,30253354126),(2021,33479309472),(2022,16935246204054),(2023,9575172044759566),(2025,31858448015),(2027,4475677003494018184),(2028,8740317004098064),(2029,33348765896),(2030,211743),(2031,147217),(2032,10352115392204294),(2033,4313548934653516954),(2034,8989155071185063),(2036,150285),(2037,32125832838),(2038,26486067365),(2040,59091616),(2042,16860746438821),(2043,23801450149),(2044,4511425704497862283),(2045,28598060465678),(2046,28506688165),(2047,62248108),(2050,201515),(2052,4475924120346118292),(2053,11839114384521),(2055,605584162041997341865101466),(2056,215893),(2057,32130567823),(2058,26488164517),(2059,66707178),(2060,11056284545346074),(2061,199463),(2062,33348765864),(2063,33479303328),(2065,30254924441),(2066,32137908392),(2067,17132664728724),(2068,16797136956100),(2069,4439367835572841607),(2070,17280321822860),(2071,4439367835581754505),(2072,16455422280375),(2073,7933291039),(2074,32928516757),(2075,15137103976005),(2076,9998689912501265),(2077,33484286612),(2078,4294053608292111887),(2079,34289608370),(2080,8989294401258658),(2081,16655125145227),(2084,31998451398),(2085,33484288183),(2087,30654156967),(2088,566865534806481813436712090),(2089,11056284545346077),(2091,8989020060222626),(2092,7444104398663094806),(2093,30256742041),(2094,15487834337940),(2096,16452047937679),(2097,30256742553),(2098,17209452240538),(2099,9998691797842457),(2101,217903),(2102,65398935),(2103,38133316116),(2104,11979542804607061),(2107,17075375810732),(2108,34290919640),(2109,8671259586045078),(2110,33484826777),(2112,6058736368154),(2113,11546532117254664),(2114,168721),(2115,3176385745946169873),(2116,26146346693724),(2118,31734472388),(2119,1659296984070367240),(2121,14868009003144),(2122,30922592421),(2123,59085472),(2124,33479309520),(2127,8670227180917398),(2128,605607847986846455380395162),(2129,7613663612576392),(2130,7367300252774537),(2131,16247379041932),(2132,11757088458445326),(2133,17135753573000),(2134,32132126375),(2135,14321487286926),(2136,14818678719941640),(2137,14538715573292046),(2139,7047339814490758),(2140,17212682104501),(2141,11839786261130),(2143,31729980037),(2144,171807),(2145,1206513730503195102030862),(2149,6414433838246534),(2150,435270689236478630307857),(2151,65389216),(2152,10104240880494604),(2154,38401764895),(2155,14864923570824),(2156,33193800328),(2157,31858451115),(2158,26749511816),(2160,34291184366),(2161,11635106588817),(2162,16310720352421),(2163,3735817411837107844),(2164,16864778488452),(2165,16247379015308),(2166,33193800340),(2167,17133872687239),(2168,62496457),(2169,14868010840712),(2170,33350324423),(2171,11839114910340),(2173,8954112449541300),(2174,33350340276),(2175,33350324404),(2176,2291221944675339627037),(2177,1163827537165161588665478),(2178,38394411542),(2179,6626779440683053),(2180,38267547167),(2181,9575653082669576),(2182,31452124813),(2184,11416648217),(2185,8424486196027535),(2186,34290919649),(2187,11841933744778),(2191,33336401969),(2192,12186072199828),(2194,59064465),(2196,12528158519831),(2197,1016014860524095028762),(2199,6626916073285685),(2200,17280321822916),(2202,15147331820165),(2204,37730662932),(2205,12528190827145),(2206,15147331832453),(2207,1644936749329871821354),(2208,32126884011),(2210,16860476166309),(2211,59093199),(2213,28494080647),(2214,28494080651),(2215,7472373540659756),(2216,4404040798633028260),(2217,23128252557),(2218,7754469542797961),(2219,3393263744272378002),(2220,4259644135578883748),(2221,8316454739974189),(2222,33476143769),(2223,55675529),(2224,59060881),(2225,4085449005219357),(2226,14321487269511),(2230,32122162831),(2231,33065617046),(2232,6977933679333511),(2235,6380489240038536),(2238,11056284543244829),(2239,32126883471),(2240,4367838971611929250),(2241,3176491726038966925),(2242,122591),(2243,19661701529105),(2244,25280464532),(2245,17075377105061),(2246,1206513730503194565162001),(2247,2273371085609177016470),(2248,31998155911),(2250,16860475116164),(2251,17075360851621),(2252,15417604596241),(2253,10068163423646225),(2254,5921439236297348),(2255,33350342324),(2257,4476204769075349640),(2258,12942929381004),(2259,7825802244214951),(2261,10877042236038),(2263,31858448010),(2264,13288137380512),(2265,10877042234505),(2267,6415673073933960),(2268,4475608151957803158),(2271,4312736524929407112),(2273,33348242632),(2274,4402138084340427289),(2275,4602446780528421538),(2276,1442842864416726028),(2277,8989296944317602),(2278,30254925845),(2279,15489718126728),(2280,32139496142),(2282,16247378748044),(2286,19738879874074),(2288,1587346799245663240),(2291,19661703626254),(2292,31724748845),(2293,14588969297037),(2295,10281334062729737),(2296,30654161575),(2297,24201998485),(2299,3898442266671648901),(2300,4902736167184380433),(2302,28368792755),(2303,31998451342),(2305,4259294492765528204),(2306,28391902035473),(2309,4474619268979241481),(2310,16868814727348),(2311,15692245060245),(2312,24204364437),(2314,16868808157349),(2315,25816288912),(2316,34290916539),(2317,16866929109171),(2319,33468270233),(2320,5848679856665),(2321,32125048458),(2323,34290130107),(2324,17555458446986),(2325,32943220404),(2326,12390349482628),(2327,6329313540633),(2328,33737496747),(2330,9432437528205828),(2331,4422057950488651924),(2332,5444222416819343886),(2333,8742383027040916),(2334,3212407602299559465),(2337,8772543756709009),(2339,32927468181),(2340,16861284100275),(2341,28367202948),(2343,25009673871),(2344,4041570005367676455),(2345,24203315844),(2347,3588920376148969138697),(2348,13288003951264),(2352,23666706056),(2353,12803069782666),(2357,14175577119369),(2359,30256738961),(2362,11565311006345),(2363,6626778902712869),(2364,13766481745545),(2367,28506688132),(2369,28360124552),(2370,27019784839),(2371,59081369),(2373,316270632273547408446360994966),(2375,30922330279),(2376,4257778537478040204),(2377,42159858717),(2378,21585846884890),(2380,2199835731973388825),(2381,26146316539996),(2382,34154062479),(2383,17132664727699),(2387,30253593233),(2389,9998206727893516),(2390,15489718388876),(2391,33476143764),(2394,3392911073898684463),(2395,11759150042456590),(2397,8776741021372569),(2398,16861684124292),(2399,6626366317419021),(2400,11839114382980),(2401,3608941878620525188),(2402,6992122648472062980),(2403,32946117292),(2407,6058736369181),(2408,7121680921),(2409,9857678891561489),(2411,3392558813812118054)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27950,get4 s27950 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27950 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ae959d1bcc6f28cb54df090973529bca6e53755cf095a0c1571cb3e6c555bb05b97394d5ca3e4d552b72e692b5567c4ee92b52fb25c92f9445cae64454e133849bb20829719565ca661c089e5560dae66b2557f31b9f3533ed7fa57381be58c485333e885108cc0ea25c8231555cd8230042eb0ba8855179e26a89e85e5554dd7e17d9d69550c6560d1530f20c88364c3553314c9799548df167a3861671f53634d88f7112ec33212e8755542c1a60a254df0b88855536c8660a4543f26c943d2f9cbe6535c9b268f8af20b6cd5a85042b70b682b52cac67e2ca54af25782e552ac67e0af8b29528d8e660385325e754833098c5d511d4461c3547b0e4839a5834cb74c98cb6849547707f9c1d501c58e6ed49c3270940551bc4a6515da9a8d39e3d4d9d3664cb544f0c7810a0e15447838870950ac98282454272938be69474dd765f8dd524acaee17b892e24a89967fe5423316a3010c0c3024da411f0b7811d38bc1c2218896e38b531725b9315505c98285354070b290d14f6dc9e76d89ce77153d771da07a79c468f1a39c754f4c11a4b353bf1788daa17a53b700b831688153a72f28b914e8cca67b4539f227920d4d1e2b219352d72d592d54cee08287053372ae83fd4b9e4a260750c30e690c14b5cb62321512f076971544ac99e368501303a897208b4fcf0d499153d4c31e0e14e471069ad1262c98a2c743530d48e469438fcd0f3cae60e683ce94a4e4744a835294398da5548f5265687ee1fa904e58e98a63358e464044eb33528eb1391e2c60d19ace3918652667512b0d4841a34ca50e101963a636955265687ea60098a618e911a06da066205881a0d1986e71d9b763914f530d4a50e6554f0706f8ea10d4c3523d4a24a34ca19e7d9995e1fb8f053d4cfce65598da5088352554995a1fb963a3d4993229f87ea2ff98a65b8a0661d8986e83c9daa33587c68b183453d4cd4a554980294c92d60d1a5a234c865a6b3986d0d4d12e0d4912a30192e50d4d12e0d4912a2bb9f66109841634c92e61f88f514b9df6664d512f4b9835244a8c0644b52e70d4912a10587e2590912a2bb92e684c896a0d487e21098d3265292fa50a52e70d4912f1f8995d44ac3523f3c7e26564ce306e886225c8e2d0d4c3521098d321058ce27d98aee6578c063d4e13225a9339338c3521098d321059f663c18c063d4841658b842634c881620695c607b8ce13d4caee84c896a30182e63478a761098d327d98afe3d48fce4b993da50194160e4a40a21881ba3738e2e27c8aca3548d4e05083461fa93be39199b68d34f532bba13225a8c061098d321059f664cd842634c84160e4912a64aa40a06e8dce38089f23d4834661687c65fb81ee2068ce144ad2fa4b597f53c1d426555934658f4353636995665683521fb96393a8c97a218a56e8588f050d4d95a55483d610b835264c87ea29f8ea26295013819986d0d4c3d610b995a5548ae6352839a508912e44a8a5e4e798a60d4a1aa61b8f5e38782ba3ae877e19e8ea228790126518986824980231e8c7694c8f1a5cb8345404c30a6aa98013a8e1aa3878e064da817e3df8d4a404852e2b9a0f2335a2c635b83468a78c463a8539f1fa99594e0c3121e7537f14c90114d9cdd208c535b918a1c14d1d9364b598054ced42a64e994a4be96414cdd2e651595324be95414cbc39a81c53170708d114c3c9660b9530b23f85f145ccd4a45c53030af8df54b5c97a06da3f27ef975d4acc7c669847531d38752483528b68588fe6d24dab023a4a5367cdaa36792e149ad6ae1d7933947dd1f671c860e78f525773b9eca1b29eb147dc5f617e9c6547ccaba1ed4fb73ed9dd547bc41a87151eb6f2a27d3edc48e1ae8fb5420d6661b186b61af9081479dea61829c6d15add4e75f856a76451e320c883625682e5462c26a2084fbf3ef8345455c02201182f28c451473dd83923878e0695583c20af986d44ec39a58251337b79c3a15b9ea9419dec273c86ba7ad4fbf74e8fbe419856e70c50677a88fbf16285726fb4fb73ed8fbe4199cad438c60278e50736e1834527fc2be27f448f41c848d0dcc3729259ab1437d1324e050db00b80160bf4fbb3149db1123cfba77b4117123974604550d731490da4359d95436cc5276050d715a9d55434d7ae52b82c24e04bcb6f58bc9433c55292781720ff50c71629e6942fd0be7369e961b29e7d42fd0be73986ba7a250bf1b586be73550a779e9bf61629ead427d09e15b857e73d509f6e485726e8455f1579ad612750976969bf1423d37e8145087307a02d2f2cbca421858e77450876f1857a6f8507369b9071420dbda15b9de541cddda15c9e19419cfb615c9cc140dd0364199cee1b09eb1419c6ce1ad9ce940dddee7429cad407c03a00781ad406c01a7834fbf14b856a3ef455f2d08b46821855d404c39e8eea1a93b6cba63b64fe72ee97593f5c50a3bb4fbf3ee86ce734857a73d4fbb6999e6d3eddce2734858672a4f9b6d28aea2989f862658131) (ReplayFast.packedGroup 6 0x1b8959f4698db5530dc866e2858e71744c313084c600a9a194d6cd7e913a46144de4324d64daf36b9e5d3f7c19e7974de36cd9b6e1859af136fc6126cb450f26c850d36dd62e75a4daf6f7858e77345ef17b95a924ede261639c2d072c53a2f699a27219b6a02a893a08381c930bc81a8f446e31b89e6278e861671a46e330b86e21849c8930bdea61869c6d1d3de9e15e9e25067ddce15e9e39063c18e2bb983229d8b168a3912a3689f665e48c2e0679aa26a9869e5ca8bce2e9a04a142874e0b3a0823ef88ea2b683ea07b9c7695a94c130bc18e0679ed65ca864e7d98c362f38c2e29d8d678a38c8530bdf5a35942cf30d823f2f38c85063d72a2f3818e08f955a5ca8bce2e98c0a29f874e347819e6a89ed66a9869e3299ed25b988a62279b427b3805e36b8fbe0238daa1ac9ec283ca48e73c834226d8cea7ad82ce32b8de230b959e7859e4136bcbce2e98c0a25f9f8908fc19e6a89ed66a9972a19390ea4609f8a3299ed22529711063c19e3f785226d0850a790955a2fe8bfe13594c61d39ed61a7972a3299ed20638fbe95a823e889418f3299ed202b84427b08bce3478c367e297b662f9c022db985a0159ffa7b388263598f1a3329eb65ac9c7605281fe0638dbe36d8dae004959e66b829a73c833a44d4fdf5568bfa5ca8bce1d38d1e0679aa21a7864e77c91826088c367e287fa35587f61e998be6339eb62dba07e2a18f1a6069ec214586b63f79e411d3d72a3229cc60679aa27b59aa62f38e4a6358c0a21998d265e874e4a058d75ca8bce392864e0679ed614298d35338ca695aa53a7b458cf10c9d9162fcc7632b58a77b0871e790584b1389b41581d6067004d673599edd5afdec2790871e7ad423f5ed823e95a51930839c753cdd2f203a953d0ddc3760da8a4d1a7c44e115864d0cdcc367e288de158419f5ca8f3606798325af87e246083364648fbe06999f10cdd72a3cd98325af87e2460844e2f38d1e2c1819e142852220887ee1fa842610694c66128fbe30d9f8a8bfa282158828a11e802a00e8042253869e0cd99b681f89ba628cd3e29356bf067983254994bf29d9129487c26a6b44f375338f3618d94853cdd72a2f38e4a19394ce14285fa94e97f90dfccaa7c4419f067972a29c98a21f891820df8ba67d9a049067c37e6288a7260c972a53187e24608ba68128a7e4648fbe67c8daa83c870620887ee1fa842e65e8f3617e819e07851932e9a04a2f3844e1f88c367e2856200680428e3a4a5460c64e30d93450dfca7260c98a21f8972a2ff88221fb87ea608837e10896be142918246485fa83097f9464d18e52f92d232a80ea6da437f1138a721fa87ee1f88d1e8c2842e4968a865af850a4608fbe53185fa0569cb207b921e0dfa515460d7b68a0a2fe11e97564649182466a06646558a360c972a3228c0646a863a533586f00a801a04e43df0f79ff9616cce659458537f88d0d60cd55a60c972a2f38ba67d98c01612d7b608e85f9018c222018583360c952a60ed72a608d82219358335ca982f1938c3680b48bf020844e92996be22f8f1a83c582b7a785f6796582330d87e24d1581b2c1852a4b39e1681558071fda2fd600c56615557fb32a8cb27cb57f72e9a0395fbe3d20d157b716a8be9438c02a15645fb17e9c6e17d9c6917ec5fa4384223088821670b57af7179c7a1b09c455cdd7366d982126bc51e74799c555eac32a1d554c351094c2463542b50a8a1e8a340cf5c983f217f40c707980c6033540305b94014cdc40a4cd460b1829e621809c895e6c16e0df577f7999e562739ccd018dae208780615d5d7566b882026bc4fbf17a8fbd5d5c20a0859b895d1c2166db566304d813e2a19661031c0c6079573b1399b5913fc4fe79451e70829b1117fd1e617f85fa72255a31399e1113dd5a213d84da6cb460b181860a71a5737088820a720572b5ca9ed65cbcc967b6572b32a8ca27cd48b322c89255c8cc361a4571b09586695c5c176927971324187b11a4c59e88641eb149824602d816e8d981ea878869204d813e85f844a7d386715b0c0b65b056e722e96bd5b8c3f26ba56db2f88c362fa9a6213487f632056cb01e826266e48db2368ada39b8c81146cbb216f85195b0c24a04d56bf2f3852284a56bb472863a57056b762497e212996d15acc9527e256af5b486365f856ab4a6864a5b44a7352e863a467498b29c89894cdc31a4cd56a31d596fa0e04f8f3e3931203b92f53e3c0e63e34a0f5a88a0e06d81c24a456a3472961a06f95c1468d4c246881c246354c306d81ba530569b30a89127fc85610acc2b22b6569746781ba547553363895326024d6330e8d61501ddbe5019d4d59ec07a961567715987d159cd972509565b2f6a575590db265d754170698af28ea45c32bb85c6170941558fc2ba0b0a0760d453d3005847e4f44be726c8be558ec63691c562f770861275f48836d09ed22209ecd581db4207f9c7557dc5c20d153374cda0b5577c0ea03b9351576c58a6f0559f)) (q (ReplayFast.packedGroup 6 0x1359c8607f858e2f39f8a24d9dbe07f814a10e84360ce83d607199ad163dc867cd861a4904287040851e2a9852601c84d630b865e0a1824e76f42871599c3217b9b6a78a9f123be8bce392a282371877a1fe94c202b828610c833a66b87a6369858e80d8dfe1c786b67f086893bed92a371c27e76f4ca72069dbd2a9c10201c8aa60d186521679ea23299c86370d1a676f4ca718397e12a9c07230b88db0999dbd01cc102149851e01c834619486563298c9623685ee3d080ae03f8aa63be8c772f396b103fc5ee325810213593a2370843a10d833a0f580fe78b9c5e6f48bce7e2814a07f99ae24d81c70718dc636940ff2c2831a0ce84563258102135805a4088c763908db203f887a26991ba2f38c36392894e35e991e2a1a0fa0658a4d46ed1ba07f9c89370c83e75390223908dc20169c5691a9bb54e8cca6135820e7898c7622b833a10e4f4366099866d99b6e2f38e4a7e2894e6c4843a10d831a35e8a4e2a1991d236cc9604080720d186561948526147859e2368aa63138efb4699dc1313c65619489522698bfe6474aa746988ad236cca604084d623680ae24e8bce31388fe2a98efa68d9e227179dde0178b2e369874d3bec0ae016902238c8e4236c874e6788b2e0004c7701699c64084aa71359d7e7158aa67534c4f7a79c827898aa72cb8e32408493b1b897e1236db226bc9b366d98b2e23f8e3211b9b6120fdbb607f9c55083c20e70b81fe720420f086820e6e2474f8c2843a10d833a0fa80fe21e89a6252894e24188d901cc102147856601c85ee3298c9624e9b9a2f38e4a7e2a2821f8898619b407315981021478ca632580721d3972264a8b366b097151d3c5661d38aa615e4073040851e1498c9631d8c4e15984d63be84565c8816264a930e78b9f1609b88fe23a805a85d9f2a74b83421b3a3de39096f620f807221e9f3e2698b9e2598bd687aa1ba4ce94313bec1021478ca61d3826e30bcc2e3b5c56619b4c775c497226db4aa709b89522a9468f5fe8c7517ec5fa95a460b182868d139c0828ca44af76484ae71d410304096d25bb87e2138c7ea0dfc7ee36e4103040837e112de4232a9e5d0dfc44a139837d112c102138844a7b58c765b9972d31dd3a27b54a4334e8d3e290427b09e9df1290e05e59844ff15981ad138c10213884eb79084fe6cb41933b58191138c102136c4da13a9739136db4213b9ec1112c10209e95a277c427b13784da7b041eb13d984a77c410307a84e20408c7609e844a29085ee3be99d5290ca423d0444b5ba827b31d844a09e84e219699d664d444b31d81ea1388102112971a020a4a6663a2be1a489255c6c7e217b993665d85623238d52870444b31d995a11297f664a4c7707a84e20408c765c6865a0d196ea29098d15c6cc761388f4319a8efb20683a531dce9a1384a4334787e21969d2107ad6ee31d8efa09e81ea1a4c0825b988ba26981365b0a32107acc7604096ee3be827a65885ee3d088ba65d8a8626988ce290971a1a488ce07a89655c6d99a5c689653bed2ba3be8c9660c994625f8c894f6d3da0d456cb20696c960cde627c584ee6db56cb7c696ed3bede5e6da84ee7c44e9b2069f1938ec9662694c77138881a22b4c337978ca679649b76c49bb60869db91a4cbce38e45977539d6a1379da9138c1021a49922647867230c9fda16597e23a68bbe20b809e347843e2c184e231d992a6dfa04a22689b622b83ee10c49b7113970635789b683e4e9b266825665186e131dcab68164c3319c991e648869204089262ae899a651a1c12aecab63be48af76e8ca676f469319c96d26579935138caba875424709192b9040c1021678c323a688ae099825e1a48b4267a84e25bb48af0408c323a696ee04088ae01e8162167a22e4ae4c33040859e5c8867609b9929040c1020998c3219697ed30cc102097826630c85ba13896d130cd832040c66a16e867264c807a30c8102935a33a6ba897e10199360e94c3364c866a19c8c322c1807a16e881a0e9995a64d8d1e22e96ca04f9662269803265f904e31d819530ccc321b882f930cdcc666f8c3164cc66a19c85ba64c59a30349281003d97e229889e2ab800d65fe322269597722ea4f1659cd523538cad657c27e09e84e1656d93611292b9655cbe265e84ca00a87f6323594b83c8a7e651cba6812458f7bf9c121639e013d0d2ba04f88b322e88b13a6c7e23d04b376af8c966b14a432908bd61db48b71fa8e991d2cbda2af999e22d8b3603494261d29bfe1c3987564ec7ea65e59374a58ca678a9e5e1379f114a5d2967c34c332f38c8a3209cc630ca15e81244e375a9b121389d4d64cc81a4ae83a51a8e2a21a852bb4aea5ae79452bb64c84e24ae9e1164cdb221379b5964ad92a7cc8c967cb592b3278ca67cd58df233a2c936fdb3636f9b6d636de121389e5115ede2e15e9ea5635db666b882066bc58d32069bad60cc2665fb57b700099e21839a5d5c4db226da857a6cd474f1d39f2d58bdc366f786126fb55ab) (ReplayFast.packedGroup 6 0x72820a1a1843e5a144af08281ca5a183d25a1863a47f420b07295aa5a141cb072820a3288279072c4ae07244c395f9bb512bd2ba09c8595072c00e4ae845e08285960728c9e4a5446b0bd93d9072cb9a28d81ca22e99c203f94662f48375117da5e68d84de6ab444b93b9d4d110c0b602a427b09e9e4110fc5fa08e8db50f4de4279c86127b641eb07a84f6790435b24e820f56797e1072cb9a28d81c9082de6278b84de7c541cb22e88e638e40ff22ea14902fc23a0d64053072999d003c05200380be08280fe5ca868e1428ba6812898e083a15a3ef4343330a31509ad96e65e8395082c0be00380525ca868e03f850a65196d226399228568fbe65e826a33697e21ff863663340ff003972a02f90ea19381a62fa40bf003805202f8fbe43a80fe0f4414b1f887ea3d140ff5ca850a65540bf014820a14283d20d0800e014864e5b681628568c8e05280be03588ce1fe895e6089baa03f92990f4c0520d0820a00383d2142864d0f4cbe2392439717f93d5082c0520d0839665e87ea01483428b682090e5c0520d0800e65e99221ff84365aa9d910d6c0ca0fca3550d0c00e5ca420f67c921e36a41ff0fc9401071d6721179aa1064d7360719b41003c052144800d052d8060f4410320f9b1101ac20e635405b436a1dd003c052016814a014805a0409aba6af800e064865a130806a072cbda2af80d66684193014805a2af999e00aa452648400f0409aba6af80520169fee19a86721678bda14e8abe66780d603487ea4a0992a2e7800e65f874a288a095040c0520168102052cbe26558e49040c102014805a2af999e00aa452052865a648414b014805a6678abe00aa452034853a040859e7fb8c962cd992a6b0800e65f8d261d24103014805a13086662af802a1f6855101acb3e2d090e2132405b01a9aba6af805201685ee1418bda0d6838a29f810265e8abe34980d2509406b014805a17b85060728be28b6997a13280d6034834215984428c2838a0e5887a10f99e266c9ab601a814a07f80560644443014805a17b85060728be213280d2035997a2c8998666083972e992810d0c05201685ee14181ca2f884ca0058496199993a731426751d9c7d072c05a17b8052040c4522f68ba668785062af999e00580d6034a4a611a9281016c05a23680521448052040826619c41030169f367a881021599aba6af80522f6853a72186162af81ca66780d6034a3227cb92822698bf66024103014851219a405b014805a0408267144853a65e87ea082dcc63229f6e81241030168052144853a04083461968abe66780d21fa99623258b3664a8d266b0889e65f41036808c9615e405f005a581016c052144867209b826622b4053016844a016810201790ea148805a082805220883960d08102016820a0178fbe0a2972a2fc89867e24343016805e43a8102148805a014820a20883420e5c2521a34343016805e040820a3ef828a5ca8bce7eb898e7e2420b016805e43a8fbe014869e040820a208972a1a38bce30d85222fe96b232b8c820638d1a61687ea1f887ee323a28210b801a00e902e33382fe0d08caa7c49c867bf86021c792310d0dec27ad90661c7924d082c05a01790ea3ef81025ca868e2f385225ac818e4af419f5c991bd063d756581405f040805e1488052016972a608982d017c05201681020678822063869e135852a2e98bf22ff972a1a388fe09a890626983422c0895217e972610b833a12b856608284427b59b427b09e7271d9ece16380ae3058b2e3ce8156209805e2e188863aa8ed239a801221187760e5a10112be22e5d680420578b8a83ea06a3c6a5067e0419f06780520168102148983a658419f0678052016918a12b419f014805a040819e0d084ae5ca8bce7eb897e65887ee60281ee17e420b32a9ea26da9c860828b2e3a2458f02b9e727b39c760178b2e96244af016868d0d0c16216aa22d014c05a040805243a8522014805a3ef972a1a38bce5ac82ce261929a5d59b4270081fe12b41732b687b205c8c8d014c05a1a7810264780525ca868e1488bf22fe8bfe09889a61938b022528c362418cae26e87b2460405301680521a3826a06997ed02ac5fa5f84053647805a040972a1a38bfe2698b02253895214a808e4a680fe10e84362a1831a0e080aa83e8a4e1c180510a1c60272041c74649ed1067c102016852903fd1e676440ab347992101cc5ba88b405b040851e01c805a195834636b826675a405b01c80aa016819e03f8c7630c419f040807202a805a1479e5e067834603f8c4e30c40ff01c81c679740ab0408072794851e77385266cb9e5e13586520d18dae3f7816285d9cce0d086ce1dd8eae8f7405b040852601c9b2e71a80aa797851e01682860d1859e03f428704080720169e5e1478dae5c881c73259e61016c5266cb9c6a02a851e773805a6979e5e13585ee0679e3a42d8e323908f6236c8b267988bce30c874e75a407304080721499b6a1478aa617b9c320a18346194865637080ae))) (q (q (ReplayFast.packedGroup 6 0x2e688221fb8c5e159803a523811a14a8bce32188ce10b904e2a1836e0da81569158a4e02ba02617e82220d781722438219055e3123c640af1f887ea20880ae1fb842e0ce8cce0db90de0559cbd046c00e2e68076307813a0818c5e11e8b82175844e00e85661fa8bfe1f884d6148806201580af48d9232067a06648b403b0038b9a01d8c1e04e820631785661fa88221f88d1e13581fa10681a68d280ae14a86862f3800a046824224481723238af2243803a0bca2ae080821b05480670199c01054ccb20a19e5902bc00e2e68076307813a0818c5e11e8b82069a34a07e85663478bfe1358bce1488202015c13a347807600392b6087985a7909e726d09c027b49ffa054805602b88822254203069a34a208841a41f942261683520bd821a080422317e835e021421f32c9829086d0d227082c64b44217041977e17d9e9a73789ce7aa41732c18d7605c420700380763078bce32189520819f6e519420708180760038c1e2f38c86253894a254813a2c18e6e242890208586860e88171085c13a00380761f88b061138522002818e5a685fa490420701d800e3078bce2618c85080dcf232c9d25072d1a626d413b003908601d4087021821a08140b320c883652b40870809b8901dc00e01d81ca02187e27e980760038c2a07280b2115930e182813a2e6a0ae35f8d4e66d980904ec0b2182930e01d800e30a81ca02187e215585ae0268b061158b9a602a1c28e58d4e158968600a801a07a813a0878e46050408701d800e2e081ca00380760219fa6355a1c26474087072800e01d8c2a115930e021991e870821335399b5021d30e02c81ca0268b06003807630a84565b4991e07a8d1e8708b9a7ffa3962ad8ace82085b22f5896608482162f5828e248837602195c602e8139084d66202189a6248420771d82067b44203700821270b41cb01d800e2e0800e2e6807630a8456072992202c835e08895ba208930e6588bfe2fc99b60808276137420301d95ba4c3800e30a8456658966a20884de23989a62598a1e3508f1a332824a4b082520809875094dc023289c35092c36e39d420341982025eb4223072992202c822213680b213742230038076072992202c84de22e88e626994662f595ba259421f59a8b7a2f58bee04f8376208406777c9c767b3806611b9fd291a421b0878202720421709d8449072c0b214a80b207a96ed02dda366a8858266c40b30038b9a24c807502ac0aa02c9ed20889b6502cc21a0879b4102adc020889ae101dc00e01d80b202a81ca02da1c22b38ab614685223f28c3e66388228afa2aa1a48921083cbfe04c40b701d800e072851a02080aa148882208580b6090813622e84dd072c0b2083800e01d8bb20268b068708ab62b5948202a87ee1fa87e207282560a68db9083c0aa0928822083821609484dd085c5fa603420f0d684d60928076003820e15985d64b0821632884e90d8ca869258362293966a34e804a38a82fd083c24a02c835a2ff84d6003834614184de08389a624d92c21919e4279c9eda6d08bc612c8e563b28c710d6c24a0a696ed092c0aa01d851e5b242177909e727b69b426a29c0102ac0b200380762ec844e0d6821602080aa64884422c1809a8708ab62b38ad652085d61488fca13d824a47889228e5a2be27b813913de1c2020844e14881361a491e28e543d333aa0f9085c00e01d8bb202c99228708c220d68215095c47a05042176488d4e11382162fc8cad085c29a5b441cb16f8bb22c1809a8708ab62b5948102cc0b2072821660285fa09583d1085c0b260292be18e83d1072c0b20858546647882260285fa09481c9085c4f6151980a58b8dbe08592bd151c0b20f4980913dc0b200384f6602863a4af44f713d890a7b444eb5d19c35136c276208443f6e79c2a2739c390a6c4da13a40630189b42700821a7b442570908fad083c3d258b856e15a40b300380762ec844e16f843e0a68256478820e1978496005801a02c87ee07d88ce151420f083829910fc076147843d151c95a1cc886e5d9443f003807616f851a19d8e9a5ba429b1b89809033c0ce1a141cb13d843d01dc1ca151829a1a180768c18821033c1a6033456b78e86067a9454701d829a1a181ca02a823614a40cf15a834501dc29a1a181ca135800e03385461fb852a6ba890a2458075151c0ce151a1c2353800e308829a1a181ca441890a47899b5151c0ce0a68686003991e23d890a60285fa05687ee25840cf0a686860729922033980d01dc4f601d450724284df13784f73278cb27b644df7b4843f3289f31033c5fa0f48fae0339aea14a429b072800e0a6835a19484de10f959e60244df072835a194829a0268b0600386e2602a1c22ad8ad65d444af20684c110fe1c22e68c22317429b0a6959e603429b1b8980d055c97a5fc40b3567981101dc6e27729e5a7899e9e7cc9c827c89f0e2f18c1a65a80b2055882601d8b963938e928028b3a36286b21ad854632e829a7be877a1aa420b0fa8435072c4ae) (ReplayFast.packedGroup 6 0xe805614e800e00e8e82015406b1f89961003c03a145803a01580ca0038076020806a8db99221fd9fa61a187fe8d5408320881fe02f850a1a14077003805601aa36e01d87f67e9868608e80cd01dd922015803a003882202f806a8db86861f69fa501ac50a00e405700e8056394803a145805700e800e0158ede015806a02a803a6029962647814a0e5405701d806a4c380aa015803a003866a17285a216f80825bb980e4b08de202184fa099407701a930e02a805600e800e01d8083020a1c101dd80e01d92c101ac0aa0038b7e02a803a2f8997a0038c1e015806a818867102ac03a144800e02a835e03d8396602800e03d930e00e845202c800e02a835e03d839660340f700380aa015806a4af890a064406b00e800e01580f601a8d1e2f88c1e11487e22e688221fb87ea7f580362de89ba4488a8610b40f700e8be20038c1e32040b38708c2208440ab06380564a6800e00e818e01592c21f887ea2f6850a134868600aa35d01dc18e0d7839501ac056003929a064890a0634057003803a015807601a826e0978bda2e68abe3028ede03589160a4406b003805601d8c3e00e835e01a83965a1980a2f68b9a2af999e30280d23498a7e07140831148bda2e6a396302407701a805600e800e01d808202a991e870930e114a3962e6a3e102ac09a2c1865a1fa88b61318ab62b58b3e52040830209921021de2e7178616777408301d865a01a805600e800e2e68472020980e5bb8c5e5488b5237e84ca378801603580d213e849668d9a3a4a04083015999e00e4077015803a0038b9a482828a266a09d01ac03a2f8800e015800613289866374057015851200e406771b857671740636c89afa1b09b51015c0624c3805600e8452003806a6478bda019406b00e80560188bda1fa87e24c3803a114800e01984d2602802a8d78395019cb9a4ce406300e800e2f88c1e2e68c5e0698c8626185160a2405700e800e6958056648980e0e5882230a8b82361840e1068bda658803a114800e2e6966a2de985a648835265894320188f1a0bd8d0a0b182c253840636ff870e538a22257840571148c1e2f89cc63e18b7900ec06200e805619c800e018805600e96d20198c3e5aa8279019c07600380565598c1e2f3803a018929a647910604e806a3218952019406b02188ba063406300e80565b4800e01d8bce5599b1e01885be00182467db406301d800e0159566307803a0188bce5b497e23219f6e01a868607a94de112406b7db886644b8b9a2e0829a049824202c40673478c1e2f395660028c8629f895684f83f60a4979a0fe868652388bd015c00e01d8c1e01580661729ffd019c00e00e991e0158066242929a01d9b1e2ff85b25f883aa0204067015800e01d80630699b1d015c03a0038076015806205480664a6852607240670039702307865609383463178bb21304063015803a003807601880664a6852601a406730786567ff406301d813a00e8056003806224097e219b85a25ed88e62c18d762b6929a149820a040406330786560184057003807604e806600e991e34791062c18c1e2e68bce0028bfe321a02662f8b6e35380f601586865e6816e628887d015c0760039b1e159803a6478bfe5f8819e44184d62e0852202a805503dc13a0038b9a00e991e44180762f38c1e0198c8662f9b1e0678d1e2c181d203d86868bfa4461fd989214a96be0908cb276e40f72db8bfe809852211f847a8df985a873a4fe03d83620c59989067c0660038076054cc1e254823d019c00e01d9b1e080808604e803a44184d6003807630785664ad8bce5f88c8617e815223385ae019890e067420300380763079ffe003813a00e88e624080763078c5a5f885fa067823e4418c7a62f419f26e817104ac23693540b355498cd020d82a7b4403b003803a02c85ca5e980763078c5e2d2a58e020866a2d399b604e8c5e2ec97a61f887ea1a8a2a238f987102cc03a02080b219a800e16f881a04a40b3003803a19480763078c5e04e83462ec87e202c412b16583a502ce1b612b4083003807600e865a6c7406331789868e8403b01d800e081803a2df80622458c1e2088bce5598c867db89565b88291018c0621a1808200e820604e8b0601d800e2088d7a1f8a2fe323808647f81ea1179566228837693a4063003803a30f8082081813a01d8c1e1fb948e0188b7e2f388bd018c29a01891fd020c08200e820604e800e01d8c1e20887e210680b20699ffd02cc0761a1a2fe323828a61b8bce0cd408300e800e01d8b7e208813a1fa87e201d87ee0038bb200e844e0818c1e6528dba0a68082090849a02c8bce3c6411b888835102bd01e0ee403b081813a01d800e00e980a02b92be088811a14a95ba1fb9aea1a1411b0038c1e2ec8c5e175852202a40af02b852a2f3812902bcc1e2ec8c5e11e847e2e085fa1138b062088d7a35d841a0908bce0029fae32188ce32f8d060d482f6085882e22688ee0aba1cd00ec4d6081813a2c1800e01d8c1e3478bfe)) (q (ReplayFast.packedGroup 6 0x7f820202f907a2e38d462b2808206e83922bfa0825e59ff60f883063ae8e2649b877e1e084463c28c668548a8a20a88ca0f283c615081860a78e6a37980120b480e22959499080e22a335839261f83122b9912507fc3224e7875507cc1ea069819e7d9805694398b62bb8a7a2c3896a9028dce07ca0b620041f306e8a7a0c897d68c38c6e8858e260378f0a0e089420ae8a8a12d41eb2bb805682da50e9378a7a8a38b0e25a81c606781d27d996162008d1e29e84f20c88a0e5ae95c231ba56e3c38dde39e822e18880de12896a1074c19e2bb805682da50e7d998c663e962206e80be5f9419f07181a60158a7a8a38aee82da50e9379f6635581d24a391ca4a4929e0e48d1e06741d30718d561fd81a60158a7a8a382e62bb8b0e25aa0b6943a4de7d98afe074990a58698ee43d988e87083920c48a0e5f6879231883da18e8e268e4a0d6062963a0d296ce1f0984688a97822fc8f7264041d37d980569438aee82d8a7a8a381a60718d562c3896a9378afe0748d1e283879207a83920208ce28c6834a28289fa1f0a18661088c69678ada26c98f107ac1c635581d28708c621e48aee015a0b693781a69438a7a8a38a0e7d987f62c3896a2bf961657c95c295b8f0e3778e7a27c963a0d2957a1f08b8e88a8bf29159fc5074df66015a50e2bba0b629e81a60718d561fd8b0e25a98fa58898960e480829028312338834a3808d1634a87c21e78a562b98fce0f182ba91d41c7015a50e2bba0b62018aee015a50e93792a20158a7a8a3a50e64381a607183922bb805629e8b0e25aa50e7d981ba020834a1f0992607498fe2b9985662697820c4991a0f68e1e3898e063df8f0a0f1a56e85482ba3258a9e94d9b55074c05629ea28e0b98aee7d98afe13c8d260c8a43e1e48b9e91597964839cb60b641cb8609995071caee015a0b69439625069c05629ea28e2bb8b0e25aa50e9379f6606981c654a919e546951e5a58d1e072950602f94b9072c7f635594f20c48ce22a8a185071c056943952d069caee015a0b69439451067ce2e48e4057015a24a44a842629d93fa015912a29d899e6d28fce44a8a76892841210981c654a416f47091de47140bf4c5a1825d840572bb805629d8b1620580bd053d11637489f1033e0965648cd63c58351032c39206e905a7ef89f102fcaee0158a762c5842a02f80ca4599f664fa8a768a393ee2188af61fe93ce4b887fe4ee87ca66393f226b8a564e3863a03340cb1fe87ca66380ca34c919e430927d032c7fa1f2998e29d87fe8a39f6603280ea053816e62398ba640830e02c416f03a811a05b839a067830e04e97dd067c7fe5ef416f1fe97cd046c63a046414f5478a7252e811b31b872d032c7ca29d951a62d839a83c998e3358f5663c40bf4ff80ca1f28aee0158a762c5842a2c3896a8a39f6654b87f264392a263f989a61580be03a830e0af965d032d3fe2bb805629d8b1610a952e4a88ae629da28e7d980ca046990e63f989a05b991a2bd886229780ea0c3834e7d7967e37a8a9a3ca411b5649919032c0ca63f989a03a830e02c819e632818a05340cb34987f23508cd63d5839a63240572bb80ca01589822058b19015c0ca2bb9f660728056507940e45e94361fb931e0e489722b9811a05093ae1fa8ce25e093c634a83520c489aa41682ba6c9411b1f1937a020d1169028e01015c1ca03281d21fb805647581ea046405703281ea03281d21fb81ca7d9835201582c27d987ba51e922a3828df2020992e58c830a48940831ee947a48a8e027ee87c62b89f668cd962a020960e56c897206941eb2059fe1074d95207280ca7d981d24b19fe210581ea1ee87c651e964e5e891166bda33507ad64e61e930265041d34b181ca03283520b09f660748d060bd80561059ca6077ccde61e40570b08055074c3520b087c60d1818a0ef8e0e37699421918231015c0563e08f26385922a0ef839251e818a1ef95b1072d2ee0329f6654e91ae5528a5e03a897221895621fb945e0c281ba37d8f6e0ae8ece222883a68583520b189ca27394e61ee87c690295125298dce3de8d4a40482261628d6d069c64603d40cb2bb9f6664981a626088ce8a38b1a287842a7e487fa07787ce17080ca37b929e4fe98fa88f897a03a9b45069df66069842a7f88fce4fe952a0b0929e63e990a37d9621069d3fa64981a61ff952a7d9929e63198fa64298962b9897a0e68a5e03a88620c39f5e02c82ba3f39a1620e888a5f98ee606f8c6e3bf41a7069842a7f88fce54a93fa071e22258841a71fe9925030d9de7ef810102ec13202e80c27e6419f29682c241883bd05bc2ba0b08eea646415329682c20d3414b22aa39904eca5a48a82c2418410325d9b5d03dc18a4d940cf06f8c6e95b8f023c38f0a3ae8e7a94986221c9872a28440cb24785da24840bf615875e62640b329682c2418a0dd02ac52a12f9555021dc2214a88a62f681f1020d62a03a91d501dc2c289c966d015d262579986237d986900ed5de5b7400f) (ReplayFast.packedGroup 6 0x1c2424301d87d108fc0761f5423701d87c908cc076740422f01d84a9089ca8e0bb421f1c68b31086c0763e9421701d9445082c01224a420726f93b5080c07e0dc411701d811507cc9be3d241db74f95d9074cd2283d41cf01d9495071c07680441b32ba89a903dc64a4ca40bf07080bd01dc07600480f663987ba64840f701d80126488076004996201d801255787c65e780f644f914206c81c61de880d071df4e07397260ae83ce4b040f701d8012648801201d9962004807655780f65928ae601d801255794323d7a2220aea55e0d440f701d80126588076004955e2b987c65e794321f998ae071840e4b0932e3828df2074835203d959664f41d30c3801229682c296992265bb8bfe64f41c700480765578ae61f1979e3528c520718d6e335a0da1de80125e7980e52890ce18b881275c40f719180ea25e80f5071c076004955e1f1979e3de8eb68be980d06cc32213c8702069c816813413b3358cf66918351047c0126484077004807604787ba1f181b241387ee49687ea8ae87020d4813a582988254397d25d383922b88816204837a48281c60699285071d74e18b8c5247b81265b19b82074413b01d811e1f181b28ae835204e80121fb87ea4138cd60d181da51694c62b781c5076cae20e681da0e6801208182023ac9241076c0123ac95c9069df566bda07104ec07604787c606c904e1bf87024968d1e2a191ee7d4876e8129b824d682160d1411f00481a601d991e8ae99122b787f604e8d361f3811e07680120c8998a81384360428abe0c88d361d586ea83e411f004952658787f66308a86442832234da2de04781f25f882ba1c086e60b584b681f84ba1d5929a2fc99b6066804e144854e508a52107cca8632d41a707c80126478d1e01d8a8606996d244187c20d28c52190a0fa9138cea5ad86667f292b679141a7004991e01d813a5879892549839207c87c20d2820a4a681a63bc420b04880120e48ae63bc8e1e3898e063c283c60aea1ba3478bfa44197e24428bfe63d93166418986233895a0f4905507cc80204ec7fe01d81fe43e8a860c6801244197e2073813a19c96b65f8929a18e8d1e2c1999e6949d5e5e583f271881be641a13e1db413b01d831a00490fa44181ce4a6a2ba04e80763478bfa00491062fc8bfe63d8a5683e933a33a870231898be66299060378f05076c70283e413b004991101dc0761fa81da01d81f266383521ee813a08980125b193de620950e0879609076c0761fa807604e82261f181f26638352076801208293c24e4931a352937d082cd4a07c998e0d48ade00487c60768c520868cd66918d6e53f820a3de421b1f181f2663835207687ba83c8a7e086a2826c79946085421b07c87c687091360868d527ff41db00481da4dd42271fb8077004807664793f6089961e5498012888959264442271ff807704e81fe01d801258798924fd96d21d89526910998e644407700480761fe98c101dc13a07f8012089952662493f65b487620c3959601d9911089d5264fd98f65b480f229798921d8830e5ad96ae1408e5a3978e9e3048ef61ce835628182ba0b0888e644883a41742238a09135087c762910413b04e87ea04e80121fd991e441910a4fd98c22fc8bfe2fe933a82098f61ff821e5f8961e62f830a6aa9905087ccea85c413b04e81f2663835200487ee08790323ffa2223f4421f07c8bfa2fc998e0d487c60d187ba00499668709b1e8a0821a4f7950e8889609086c812004821a68c939104ec012647998e64493f604e961e888952504ec01264787fa6308bfe63d998e64498924fd813a549421b1f188160858fba31486fa6c642172058812435420b3528eb608294c651682130e7a529082ceb67eea2fa86a95c9076c0121cd95ad04ec7ce0e6830e004813a08280de03a99064a681da2618656542420b0e68d4a0b089ae297830e01da0de3808eb682c87221df41ff004991d06cc7c60d1801255687ba00498e235281f21f187ba0048c5207f92be1fb96461fa98aa004980a54c862e8be8ec23b18e728359b32164a3ce05f81b20709b3a65396ea26184a6187a3fd07fc0121fa98aa08081fd081d27244697c1080e21244541f3004955a1f1834607c87ba00498e20048d4a602a53207fc7ee59141f3004942d07adaf625141d31299e45071c39e3ac40834bc80825d041a76bd9115067c96a6d28351061c39259040e37288caa72440872299c21020d2f23cd80e62ff9485015e34602140132bb8056937819e943801249fa0b629ea28e7d9928e4a491ca48e8a0e02f40132bb8056069a50e29ea28e067801262ea0b65868082623a1aa3878f7e7de8e062be839a7d998ee64281c61f289ee2b98d4a4da990288a817e26b8a563358aaa274a06e35b4083015a50e29ea28e06780126429f6663b8aee82d961a13c83225f683e603783821c087c9004c19e07181a60158a7a8a382e62bb8b0e25aa50e0ce8afe0748d1e07a839206ea40a3808f7a07c8ce22b28d4605086b288a86ea)))) (q (q (q (ReplayFast.packedGroup 6 0x2068cd60049fca4db8f7696883523878aea6639b4a3818eba5dd80fe45c8f5a1d898150bec0120a291be47186361d89ec10a2e22a3358a760048f163dda5a20d48e1e2ba998e3818eba5dd9172494414b10584220a280e60be960e57f80b30e68ae6004830e1d880b205242fb039835a0e480e62b980121d8a442052c3526d6a11e6d2814a04f428b10591d649d924612982fa2bfa4420d48a622068636515426b0df80120e9821e1058422030826a29d9fca206828a03d84464c1938606d83e271d444710880120a280f6105844a11192fd112c422004828a03d83923bc8e1e3ae844a4e298a6949444b06d84a6112428b457828a456426b45e93c603d931e0e4881a3bc8e1e3ae93e29499ec21c79e4209a93950e9c21e0df84162bf80c20e98a761f8846e128876220684ae0b5849912bc4a21d891da910a5a212ac3520679265128d27a58080e605497c9126d5d20e4836a910835206797b911bca7610584222bf917e03d93224e681b64f284a6206844a65b99da8d3444b10880f61059c620f8cc0607b43a7087837e105842203087e250d964e0dcd2c60398152604435b05497c50a5d8da6d640c3087829610880c24bc835a20683710ddd4ce0f9953d0dcc41651891b203983721089f66301813e48491a26bb429755780c31fa835a0df821e1058422205881a29d9fca1128b060dc83a603987e20f88d1e0a582c67b087623fa944a53494b20f980c20dd94f50e9d1960e9918d112c3724b692d2111c4a679043e34b794ee52d83a71d8946d0dfc21e205800d0d6d5621fa955a087841610887e22c1881a46b92ee03995120dc9502532945e1d884a606d9456294a3c1067ccf659f8d2252441530c281b65d78e223898df23768152067a2150bec76249d42c71d99ec1087c2c608782fa0e988226b387e61fa80125a7934a521a5a256142fb08782c60be87da0df83e20d64443474a5a249743e31f9801250c92c201d98760daa5a244e435b0df821e0be82c61f9800e7f883522b8835a0b083e203984422bf8d2680f9f9629d96fe2ab8cd66d38306074889e1db4443888964d0f8e19e4b1437f0be821e0b1837e0f6c012557437f1f688221f986264bc91b251894ce54580e6557839e33c80c254f898a55342fb1fa821f087801211182fa087837e86798b10dfc2c608782fa0df835b86794350bec21e0b187ee1f89fe20d482fa2b8835a0b0837e0f680e60f88afe3479f9680f8a7688a8aae2ad8cd66df9b4e1db830622743e3621973202c43db88891c50dfc0121d89da90d6c35a86793c50d6c0121f887ee867917a4c793960c4a20a06d8e1e3ae93e211b996e71542fb00488221899fe20d487e21fb82fa894835a53b8fea3fb919651294b2039839e33c9742030950253d94d20dde38e53e435b1f882fa7f883521fb87620d684a66679d650d6d18e5109b0e52d42fb1fb914a4b792da4b292d20c4839e06d92ee0f69f963898ab6835a1c23189639087c21e5bb821e0e9a4b20df421f087835a62b421f0d682c650c83761d89d8e0be84a608792c10d6c2c61fb84424f0927257e97c203983e20d644430b183761fb87e20ef876276383e3204800d0efd3de0cd83bd0f2d8e2591a06661c42c70b183a611783ca1fa96ed0f2c2c60f287be36e87ee5bb43cb11182c70b1a19e11042c71108a860b183224c9a156349800e1efa09639492210b1c2c662b844200382c62a187be01d837660384a6204974a515875a61d42c70f2800e1ef80761108a8683c87ee7f282c692488120f8844a11cc47257e444b0dd8ae611297c2607927212d82ba40d444b112a06684397b1112d24291e925d0f2d55e110844a2a19fca00380762048cce0f294c653fa47a538444b1f8955d110c44a110849a82e82ba1f987ea55898ea2b9964e60484b64b1449b65887ea112e50e11296461fb996111cc39a5728d4a003893e01d95e1112c4420f5844a0e9845e36e446f38da525112e50e112445f0048821112c44255698e262a92be60284a62b9a06612d98720ae80760de999275a44470e98821110e50e01a440f2878a460e143fb35293924f0893e4ea43f762a89fe59143e34a1988284397d10f4e102280923d0f3c3920da983d0baca620ba43cb46694b684394ed0efd3aa81993190ddc63619292410dcc636192918d0aac2aa3d9436b2b985a50d6c63206d9b0a0d69c490d8c3520bda2010d7c8fa4c2435b93aa3650d5c63619292310d3dcb2695434b30785e90cdc076003431b09790550b6dd461ae9d490a1c63a76240a756480a626c8a6a68f8cf6279825e83697963da82850b5c63251b42d35be84f1085c45a11382150b1e48e13983790abc0ee8414227005802e089429f2888d2a399429b26c87710a4c98e536428f609a0ce622426b3d1826903dc63a03d428b129863679040af05780ad07ccac207c41db16281d90a1c0768a8427b01da2ad09dc07659d426701d9155097cd1a616425701d8711094c0761c5424b01d870d091c076) (ReplayFast.packedGroup 6 0x85b416f1949ace108847a09e801e00b865208392cd05ac0b2052805211e86526b38422086a2964b39f6685b414b02c80521948012208841602e814a05a880e0148652004882210884ce2ba8bf21058afe050a22a8708bfe781816e685a3e64d8416f6d2801223f834a05b416b02e814a02c805219480122088416108835205a818602093b288895e9061ccde02082569689a4647795ed05ac0520528bf202c8a76050a22a2e3a1c23438b62359414b02c80521948012208841602e880e02c81420528aea05a829e06c8d7e2d58b6205bca62359416b050801201486522088416108876a8659b4a26c8afe05aa1fa1348f9a14a959a0d0889d05acaea26c8afe6d59c2239882a62388ad9052c0b2014865200488221088352105814a05a94e5052c2f634183520d88cde8e292ed034c9b20048afe29989e6326a33e87da4c6158a01e69840bb02c805219487e202e845e10580d211e834e29d8bf20528da1034c0b202e80522fc865211784161f8834e034825e6d286521f88afe3019a3e0528c8a11394d65088d5a2de8ad21eb8c41034c35202c801201486521f880ba11784160d380d22fc842229d8c0636892120528fca061808205b818e499416f337819e0e4818e05b9321061c0ba02c8a7601486522fc87e211784160d38da205284821138d5a3018c8a2bb835203484222bf85d616a88ea3109a1e2b699b659a838e1ea8cd23358082061819f5e08f560f49311061d5ea3c593b1052caee0048afe2fe814a17c85de0e888e61ec414b2bb80122bf890a23a85e2115854a1eba0a1034c0ba2ff805102ec0b2034814a014847a1949f660618a622ba82ea5558bd22f680ba14a4187014865211e821a8a5a16e4b3416b4eba222579414b05aa1fe02c814a10580d21f88aee0548a622bf89b23989b56360a37200ba19505adf6602c41530d49562593a22250d414b02c80128d88051034c0d202c40d70438f51034c0120148652108882102cc0d21f980d602c80d2014865210b87ea6b38ae661d94329179649035c0d603d80d20148a86349800e13c88160c8a1e66de851648840d71f680d30cd80d603480b205287ee50c98ae63994aa61d40d703480b205280f67d387ee0ae98ae6398b2a61d40d305280b203d8052194815210b880e5d2814234788228708bfe05a80d217485ce3f28e1207b89520f78925034c16a10b8ae606192ce8db852a034876a0358e12595850e05f819e607a33240d419f0ef819e45195e1061c16a10b80de39d8186067821f57ea5a24f0419f56983bd061d7b206195e105ac44245d415305280f601486520038816067880e5d2844e11f85ce2fc8142413a1c23f2837a1e8831e0c582fe277949e0138f7205a8e12054419f01480f61948bfe02c814a2a1833a2038cce0508d1e413925a915981a037815206795fa5f083e6627419f067960a57895ca19f8285067cae60e48ef23878e060f182ba067a0661e19035067d0de061c3e6617415349c91d24a1a066497414b1ef800d03dc33665887ea03d996104ecae60b28cde3ea40ff62a98e261c83f60ef40f71f880cf1fb83ca62a408346c946253a92f20c2808102cd55e1fa955e1fb955e516955a0148bfe1f891aa531950e06d839e53f95360c4a3ce6aa8e1e5518eba02c8cf24ba40b33ff9002352904e4968bf24ce905633aa032538405302c8052087837e108841603380f65bf8cd61fa80fe06783524d4958e4db920503fcae64d4958e481968e5a981b60af818503dc0b201487ea5bc40cf02c80521fa9485030d6520d440b3014821e0df841603380c202c958e481833a5a381527d98039033c0c2087837e10580b201480f61f8a22a20680ce04e95720c280fd04ec0120c380fe55a957618e9ec204e875e55b40ff33580124dba20a96883523878aea33d825e3818eba5a4868245c40f7480968a56281527d9a415033c7e20a291b5030c21e0df841602c805251c943a461946a06d976a3898dda7e79f6651f40b3014821e02c842210591524bd93324ca976a7d98e264cf8f0a4c59342301934d02cc05208780b236e87e25bb40b31019349014c21e030837e02c87ea105842203d814a014964e47696125bf839a0da813a57a40531fa84220e483725bf8cd601480e60da936e0d4959203f40535bf8cd629d8d9a34980122bf80ce3c5a456499835201487662ba943e5dd8295052c7da02c40ff05497b903dd43645f93224e68a7603d81b61f693e68c38e263769f668a3941245a948902cc21e030837e0e980fe0528416108826a0b180e60a3961202c96010a3cae63dda2223878352381819e0a380e602c83cd0b1d1da968a22212a426b4b180e663a80b262c42572b993ca4c883920c4a20a3878e063ae8f7e4f98d4a819a0de4daa5261e093b20ae817e19e852e3efa112095414b108846e50d40ff0e9821e0df80c209a801210584220528a7688a881a0be80fe0b595ee0d5813a0b195d50b5c0e62bf876202c82d656f40ff039842229da22a)) (q (ReplayFast.packedGroup 6 0x19841532dc8b4e343403700d801242a816e0548036014844e011802200f8452116a4c206181ae35a82620bb9cbe32c9035061c44e01483462da84562d38c5e2f2416f05b815200d80520d1818605b90521fb87e2403a0664114187115844e114845a118875a5a0848e599911e77b9a2e19f862a1e5907505bc036014816e1f6824105bc03600490c9054c81200dc00e0548b721138b4e116803620698526ff40370148346115844e008803e00da20d054c15201483462da84561138b4e317869a17b881a09b90b280f90a9054d06e05b81521f7908905bcf9600f803240581e206d80520d18b6a2d38c5e05acc527214153014834614c8f9601483461158fe28a9818a6fb414b2cf8a9504bc02666d404b2ada261010c872075a2e100ac41a014865e47b812200a80424b384d22cfa41d00ac02600a8225010e42214a402700980522d98b4a31797925e2403741081ad009d10e40180420528fc60108fa20098ff60ae882e0b082be440905e426402700d8026052815204b80422d98b6e2dd8b5a2d2904a0398049054c14a009803608380422d98b6e2dd8b5a2d29a2a012ccae010814a0b9882e009804a133a39e0bc90f225e89826bf40432d280522d98c5e0548b4a0148b66010855a00981ae127807605a834e69583460fc9bad054cb6601480421568b4a3178052009804206b8346054816e207884105ac04201487e2154802606b8b662d28c5e054824205b851e19a415301483460098b4a3ef8bca01d849d052c15205a814a1089789052c14a10d416f2d9804215685ed052c14a0b9882e20da559052ca860b9802601081ae0148152052816b2db840a5e141532a182e62c49789052e28e10d413b2428da103fca560c382c286640d31f88241033caee5c740c31158f2102ce2b667e869902ae2b62f08699029dae6423403b00e9205020cb0a29a83ae2f9405302080aa01d801261d80aa0048082033805250c82be2b980d2029405302080aa004996202c80522f7832210680aa1ef80c1034c7e602c40c34c9a4863498322596922213c40b301480b202080aa1ef807600480ce658987662b98e65c9867e0e68d4a949893e3af96ee3a58ea610094321d782be4d786de34580c1033c0820f680a902cc0aa1ef880e020c7ea03380aa01d81421ef80120348d1e87087ee0208bfe02c80fe57890aa42b97b24ea9836607985e0c4a2226aa83522fe831a61940ff00480c208780121ef8ae60528d4a8298ebe3b08eb63a5a0223c28f7a35b80fe0af8e1903fcc4600480524c6940a4e4931604e941a505835102ccbfe05087ee870950e51680b253194fe3ff900254d83120d49aaa097970a55140c33358cde030408302a807603481421fba1c203387be00480521968dba65e80fe05497b24ea981e4b98081054cae6052839a11ca45e0fe414b4f7a45e58240ff543945a53194fe5388d4a0e7893d034c0ce1fb80aa1ef807600480fe55640cf02a80760508052196841a033a1c22a1925a41387ee2f381260de83860c58536034916e81240d32a183860c5837a51380765e385d2173847e8df82820bf88d607d40cf02a87be01d80121fa80cd02ac05202a842600340bb0e4a1a23dd40b3538950e4ba86da53f40ab6a48051029d4323d79649020c63622440570c59d19014c05219480b2029808202aa0466d2959211e8a6226c8afe0ba9f66214805602ea3720cca16d02ec9b20948a668d181320cca37102ac05202c80a61f980822ba8a6226c8afe1f6a04602a96fe2fc84ce0978bfe36680ba8f98c9a5be89e22dea4c63098d262bf8c06234875224b808a5ea40bb02a80b20208a620298d9a0148bfe097a0461338bf26d2865200487da68588fe8d28b7a004a34a6858d262ba8a6226c8afe301885650888e21d485ea1538c3a0ac97a902ac0b2020a046014865202987da1fa87e6298832e2ba8f2e6d289b202a848211f80ba326832a2bf9f668dc40bb29889b206c9b562d58d2e1bc84ba3e68afe7d9a28e1d49fad02ac0120618aea29880d239d80a9020c05219480b202980821f9847a02e80126b384221fa814a099834e0548bf233a816a091a29a9319422108805211e80122bf865240b85e27568d622448a4905ac05219480b200480a6020847a6b3842205280ba0548cea09987e61fa834e2fc835219e942240b817e05a83024f9a222584416b02c80ba02080520298012194847a6b3842205281521cfa2ee2ff87e61fa80de518837646c415301486526b3842211e8cfe4ac81c68a59f6685ba345052c25209286d21d187421cf807e1bb408302e835202980b2004805219487ea1f9882210882f605496fe29d8d9a3358d0e3e18cca020814a4ec9a4660f414b41982ca3289d2d02ec7da029c0b201480ba052816a6d2818e02980521949ace1059b4a29889b211e80122bf9f66214835e05b9c21063c47a0048652061c35e685416f11e86528dca2768d1416b014814a11e80ba02c86526b3842205a816e8a586524b38bfe) (ReplayFast.packedGroup 6 0x88142347a1c22ff8c8604b8196339981a87482ea261892511dc0760148bf208d80222d08b62343845211ccb061e4828111bc152004843608741830048181116c2522b642e30878151028c2e20284453004844b0149921011c04605444471e28755110c012549415301d8012054984d018c06208d443f2ec88f110bc29a08d44272ec83b1107d0a67b8857e70242d30b49f8d0a7c5660a741b315981b10ecc5660ec41af15981ad0d1d3d20d140c3030834502ac56602a41ab06a8345014c0520d142231598221106c56659e44071599b81100c566805405f159805d0fec5664d643f715999e902bc56602b43e715997a50f8c56690743df159a1750f6c56656043d31798345082c20a0d142870a183450f3c56652043cb4ef83450f1c5666b243bf1598ed90ebc5663f943ab159a22d0e9c56640743a31598eed0e7c56695e437f1599ae50ddc56611d4373159a2890dac56683b436315997590d7c566918417715981750d6c56614f43575e383450d3c5663cf419b06683450d2c566675434315999f10cec5668a04333159a1ed0cbc566872432b159a0690c9c5667f6431b1599fe90c4cc560d1430f17583450c2c5be0d1430311f83450bec56612742f316d83450bac5ce0d142e716e83450b6c54a0d142d716683450b2c56612442c715984950afc56619a42b315985510a9c566156423f159823d068c1a20d1429f85d822e4068af27d2429b1fe99210a5df66303410744c810610f856e73789ce7a6428f041843e1629d2a7c989ce7ce408330d8231009c02602040c300980c106ac02606a415700981550a2c0264ce428700994210a0c026535426f0099355066c026066426b00999a5051c02605142670099055098c0263c642570098f71094c026820424b0098d59090c02635742330098b79013c0260134117109845d00ac41a045865e014834600a8276208402b0458122197a4c2106882201d8029045e2c208c81165bb42331f8a2c204584e1034c0520348821089c78e1e28fb5083dade6ef84ee6f341f72858a320e141178b0800e2048115076ca8686c837a0e1a0fa0c58535045c41a045882104cc0528864117135805204580120d1803609087da1f8878e04c848e1d698ad02cc05202c834504aca46289a145029d26a1d687664ee404704a80260298baa01180760088ce60768c1e2f38b79076c036004992200da43208d40a7029803608f85d27108235011c03608d80461fe803608d878a00d801208f85c617480a601181f60838ffa08c8baa01da41a2d58d06346821e10d814208d87921fd81260e0a44e0c781d9087c21e40282d9083c0a600d823e174801208384320868d9e087dc9672686b6723421b1e28235083c04600d87fa08d41f7029803608f85d208d80767108d3e341412b00d81fd029c04600980a62f380760088b9a3078b7a00d8236356812a4b587921e2829a341a07d04ac0260298bce01d80222e68c1e2de8d2a04a81e1076d37223b8bce2e692d64b3a0ca30289023e2412b00980a62f380760088b9a3078b7a34a803608d8d5a4dc800a08f85d217180123328ce634f87fa1fd82f64b5879283288ee240812a89d81260dba31e3d381830ea929904ad81a3e28c09029c03608d80760299a9e9138045029c0a600d823600499221e2a07d029c02600d823e08d807600880125088bd2913992101ac7f66484047004992200dc812011806201a80525e9807600da41a29a8af202982322e68c5e30a8c2230781ae00487da1e48796603a0ca65c8c9204aa36e5bb404700d80525e98076906806a2e68c5e30a88122058a6a01d80522bc80a641c4037014806a2e681ae004980e07d806a83680522e68c5e30781ae04c834601d801208380363fe99d65db84763f5998a50c955e58f902a15b804500dc06a0148b9a3178c2a30881ae04c824206081da01d81e228b879201483463a3881200d420f014878a09041f701a81da0148b9a3178c2a30881ae04c800209087923a3878a014834642f88120608035078d65283e82f5076ca1a28e406b0048069075c78a0c941af0099b823178b6a3079339067c19e06b86ba0769cd106bd0c66f9419f427857215f86ba6fe406b01a8061063d09606786ba063418706181ae7bb86ca7c741b301d855d06bc1861b586ba7c2419f7ae9c1615b9e85063d09e738418774d9d0e1af9d1d054c0520d182761f8813301d801261d402b1f6802903ac7e2018c0520904047732861273e403742091e900cc07e8fb402300d844e1169106424801203a80220189bfe00d8ff240983923e790922dc844e00f8b4e11680323408ae642e8ef23878e060f1907a07882ba06d97ad008c03600490921138046008845a0bba25e018842903ac03644180ea00d91064248186107815103ad026018c0364248046008815210282ee004844e008845a00c84121028f9e3f09f6643b813203a8061061c0363fc90929688fc1054dfe2004844e011802211682fe0549f0505bc456113a34a))) (q (q (ReplayFast.packedGroup 6 0x4b58d0d001ca768a38d1e52f808e19c8a7600f809a870814a4b580ae3b580122c1800a1fe842a2ff8bf2081851e020800617b80c60c781a9031c01229d803e52f808e19c809a87087fa10a8bf20018d1e14792d6052808217b817e90b8bfe28387f64698c62149862688a998a1bd808a09082d2067838e2c380da25a885e031822a8e48dce8599619031d23a4a4928e38b91c9002cd1e88a94be023867202b8526002840a5c18802662a42e48840af29d8b1e2ff9069002c03e52f808e19c809a10a8aee002409b3538d5204b400b29d808e1ffa22a00f8d1e0048b0687083ee0fa814a4b5970e0b9a3fa9158082002824675685ed023caee02b80fa004808e19390ea0268a762c388ea05c40af03e8012023864e43a8162347a44e8708d52158408f88a8bba0269f9629d8b0e03e80ae52f803e34780122c181122fc8bfe0a2825205b8fbe05f808e7d2a28e23a8ada0e383ea07c80c610a804e87782ba2839c7629c96ba2b981ea0f0416f0b3894a05c4113044a22a2ee803e29d8b0e03e8d1e00486820dc83ca2d5828a1db82ce31d9f71044e22a00f8bba33a801229d94be02b80fa7e58b0e026870604482326df8d562f3816e2c1830a5e541132d48d520c8828a0fa96e60208fbe023842a09b8381026c0fa88a803e00489ba0268b9e06580829158216000806e044994503ecc0603e8a762bb9f962e680ae52f803e2c1822235582525e583ee0c2d70610a42236df800687040fb88a803e0268bce03e40af01480ae2e681ad02bc0521f8803e08887ee52fa22a0048b0602c8fbe00082762ee81b202b81662fc8aee116421730d8c1e193416f2c183ee4d197962e98289055cf8e6c08c966c1403f7d984561138a76004803e05b813a193403f29d803e44a8a761fb91fa8a390ee3f08f9e43d811a41e403f0088a76004803e3fc90ee2b994be3e7897a8a3830a055a2ba43f415743b8a563e7902643da40a3c4821500fc0222da8456113803e2d78b4e347805283c81ae1db815617b865e0f7430b3e790f64098fc24be90ed084d17e08487ee45942130c2914e45987e245691620848ec66cc87ea4529f56457430b01491650b9c32e0b980760dd83090cbc32e2ab8a162c3800d0cbc3360cb82e60c2827e3b54337206832f2ab8a162c5800d0b9cac62ab89b20449ffa680892d044df6604482e60cda0290b9c32e2ff82e50cbc112014837e01d9f6600342e77d9991d044c1120d282e60c3cba60d842e70d281120c389962b18aae24b832e0dd8bfe0b98036647434b0c389960cd42e711999b215b9aa1044cac62ab811224b844e26e8286014830e2658bee64741130c38996266844e26f8a3206a834a0448a820ba82e626c89be2a4806e01496aa6a8434b0ba80520c38996266843a684430f2b18a2a2ab8a162478922230834a0c3406707b82d6019409f1a1805227d809e02581060d4435b6eb80510d5cf3201440670199b890d1cbb202582c508dc236014417705d87b20acc1760d79ff20ac434330a82fd0cfc07a02283790c8cd5211c42af25b82ad085c216008430325b8d1106cc34201440831158081042c1b20cf404304280410bfc2a6014415701d81550b5ccfa4aa91d607092450b4cab647c40030009aa215c9ab909dcfbe0ea864d09cdf4a0ea42370048f31086da366ae85866a8419f05187b5063c32a01d819e086973e90a8b620eb81520d68272063421b08680760df832a439421b08d80760e78d0608f827629b87e21f681520048219067c2722ee8c4608d832a05480760eb819e0df86f2439a435086c21a50c423701d83ae08d909609cc78e09d425b1fe8e8508dc32a01d837e01d82360f990e690640832f3808108dc0768cf8359086c75e62a4203204823d060c0520608235066c2720968b9105ec04601d8022066804e2e4824e05e41831fd8451038dd1a1bda53d030e5a24fd406b67d9a0e1ad9a05015c06a011815201d80120148bf22ff80c20e2954257d82d6144852606080e2015a1560768fb23d399225f898922aea1c211e95ce1839c521c79c4d038cbfe03095420048bf20e2806a57d804605480e20d1821e27789e290140e30148219030c05208680c1015cd3a34f807601586f60b483228798516111405734fa04e6de8055030c06a01d805203080e20dea1c63f2846d038c06a34f80c203584762fc8bfa01d8022004805208083020388ce62778236648812e092814611c420301a8d3e03080d611d8bfe2fc8d3a2fe80760088152004805208d99220928b061fda1c26068356080818221d894e3d340e30c08fca0bf82a21e840c311d8bf234f8bfa0118076008801201480e20bd8ce6277823604b824a03083d2916992211ccb067e0a1c1038c0120148bf201a804601d80220388ce608d8472648447b75d871e75e40e30548d9e03844772fe8076915434705480760bd821d01ac052004834601a8235016c05a2fc84d10d1c052004992211d8076014801210c8bf210d95420d181222a18046) (ReplayFast.packedGroup 6 0x318b9e00b80623559b7e0498026302802a08f8076913805e093807e7db800901fc04a34780623559b7e01d8022031878e1e4a44e2c1802e0ad825621a8ab205e405f01d9f7e0768129012c02e00a811d00bc02e01780ea2a1802601480ae86c838628fa15607d83b6364840e0de8076031837200d80220048062076807e0cf833213f829e0598cc609280b20128bee38e407f0148152004955e5bb92c20628462083405f00b80c60098a860048c4a923806204787fa1fd86727f2843640f96d100bc02e0148076031802613980120178062004829a11b405f648807e0d980c600980762c18b9e9158a4100bc23e009803602b807603184e600482e201780ca00ba50a4368536277a405032c02600d805e01f88b204d405f009807601e83a6017840204d81662a488ba21240c7009815201d8012031805200a904e0e880ca03592c218f88121b140d7031a0fa346a0da01484f201d9f4602ba04d032c02641380125bb40c72a1801283c9921009ca8600980ca83ca0fa876801203140cb00480ca08f842e01540cb00980ca207a241032c052009818e016c05205480620118225009c02620480ca018801208f8059032c0262a1801283ca0da14987a22079921009c02634680763499f4634780ca34e8122054801214886c64b0863a60340cb0098d1e004a1b2031c0ae11240272a18012350806200980ae03140270098bfa2a18d4201d80d6855a1ae01583e24b34027009804601880763f2878e4e9402701d802201880462a18d4202280260db810e0d98fca05180ca058815a0ff90d601540cb0098a86350806204880120f780c7014805b0a68055009cbfa01d80222fc80622a18d4200982323398a920c587a202b82ea015852a1fc8059009c08a2fe80760088bf2018824a2a18d422d8903a277826e1e880ae0ba8056009852902ccb9e09a409b05d8051021df3a78c85867b7404f063815202680861e68109010c05207f40332378866263802200c82ee010804d026c186026858a0319255021c18e054909602180b1026c09a40a40c703186d61ae9ebd031dcfe1af9ce902cc41e1b5909e73440af205823d026c09a70686ba709409b1b586ca7034087063815202180ae42785720269c3d02bc18e02181524299b8e026c6d64254087054856e1628085023c03608f40877ab80860ef9ce1021c6d67a4406f648806e4a894be649406f01b93fe6498a767d9a28e63f809a643406f01b80732bba0b501bd92629d8086646808e01c8bf22fe91122b896260e480ae63f897a295806e0ae82de2168aee8a3990e06e814e02c96fe83e989a345938102cc1ba335826227588d20c48f123c7892e4868dda05f8ca208a406f021991a58980ae63f8a566498a7601b80de02ca28e64340b325e81ba3a88ca2375810101bd92601ca1de58980ae63f897a29d8086646808e2fc9112849998a0c18316836826233aa28e234990e032806e0a181aa08282da09e40af01c8bfe649407364996d602c89c658980ae07e8072021991a6498a7603140b307e96d601c8086646808e6498a760b780b25899f6663f80c729580ee8a3990e0aba10a04040b329d840a473933686b96c229d840a47388ba86b408f615808e02bdf6663f408f2958aee82da59e58940876498a7644a992629da28e7f8992602380ae589840a4ff92a2643808602698fd021db4a023808502bdfe20f5842a13c8809023caea023a4de4a8a0b66498a7600496268a3990e06e8c8a07b977a722408f7d9992633d98562b993fe7f8808e104a45e589408f63f808e64393fe4a8809b04697e9023cc066494083365928901cc64a4a840674a692a2001929d00ec03a01992a60399411019c03a57780f208440031fb805200180120008a2234a8d3601c808204e8da28a388fa1f8834e02380662ea8aee0c6832a0f181ce91b408f02080520008a228a387e20d38aee2c58da223e8006943813a01c8a2e1fb80122c19c220d4808e2ec83ce20681068a6a4c5023c06601440830008a222bb8b1601c8a2e01480122c187e20ac881a35c8fbe7d28275000c00201cc11642880063b8400300080822d080ae026881a08d8002206809a00480822d080ae0149bae9438082000881a7f887ea2d187e201482e60018b0601c83a62bb86ae7d2808e050400302680120208b4202b8b461f880520018b06208864e3ef80021fa84222ee83aa2ef83a61ab9c220238aee0509f4902bc7e26008051026cb9a020c7e201480122c1809a020811620887ea10880b202b833a35d8fbe00082762bb9f4902bc0060048d7e0fe8ab635381423ef82760e986ae031808f8a681cd020c052026808e0209a0202b408335d8081031ca626d288fe27a408302380520b98aee020809a0048b06206a24a01482720d640af7d98d7e2068aba7f89ff9023c082014809a004808e17b409b23c83b23548d7d023caee1fb80520018012206a24a2c6898224281ee0b58169020c7e2014833a0fe4007023800600fc81a867400b)) (q (ReplayFast.packedGroup 6 0xb952a00996220e4a54e4fe80323e48e1d00cc0023dd952900bc0026458002007929e00589926d24027000801e4a78d8e647401f004800254a806e000801e5889f66003401f000952a5f9801e0068c6e00983927d9800a89580be63187f6625401f00081fa0079216000952a01b801e00383f27dc402725e80237d98009007c01e0338019007c00207e97e62bba12e88fa0c60028c6e1cb93f9006c0026424017000991d003c002004800654a800200480060058fce00693fa0038ae60e6800a6b6806603f8dc9006c07200440170048aea82d800200480064fe80020048006298a28e7f88412019800a5f9811a642400f1fe80026308006631400b000801200a800663e40030049042004800a000800e00c881a0028002009800f2bf800a0008aee0038afe014881a05d8a162c5400f014805a05d400b000800a0048afe2bb800e01484067d9803e8e1400f014805e0268035002c012000890a2468052007a50e84c9b4a07183a68f5400300280020148ba60b1801a0d0800d002c01200e802200080522ec81ae0b1801a005842600b841650a81e6206800900ec00206c802e2068039008c02e014800203d842200880f601480020c983c60d48042015832600e83460da804d010c002014832603d83c600b84222e0881a0d480520c980420148bba33f82c60068049015c81a00b404b0bf8039010c04a00e80968a682c62d082fd00bc05200082be00b40230fd8bba30f80227d9813e015400300480020148afe007848a0ea815e2bb800e01a8139000c51e0008052004801e0039f66121802e01884164848c8a002cb820028042492400b01d864600281b65ff40774769636191800a06f97fd000c002004406b28583cd018caee8a389822338a622eb400b0029c75017c00a02d405b0028219015c00a31a404f0028105012c00a0a34043002839500ec00a3ef4037002868500cc00a193402f0028821009c00a0d5400f0148c52002800e0009042009800a003924a00b8c8a55f92ad00bdf6650a8c067319fb5009c00a01486463299ed5008e50e0009f6600e4013003800b004800a6488036008805200b802600883be013400b03a803207f800a0048442012961d00cc7fa0184027204802208f82f1008c02200c80420148076054811e34781e27108061008c0320148012647800a00c805201d802205480120478b060508d1e87080621e287921fd87fa10c805608780260bd876a8659a0a276825e33b89de099970d00cc06208f8032002820201a4033080807600c823e016808a08b8d9639f82f691682a2017806b00480ae0349961017c152017881601a405f0978a6a01d80220748281016c23e080805900cc032080808e4e940270548026029404b054801203040331e3806100bc05201d830d00ac06e54b401f007a19e00b805200c83760079fe23418012007802a2bb8b1a23ea50e7f8846900ac0120078052501804a014802a0d8801e0049bfe1a5808a0aa404b0079fe234140472bb8b1900cc45e007c05200783da00a8012012804600c881a1a140470078aea01483da2989042004881a011404b007842241080520e98081011c0aa89a90e9007c4220bd801e011804a00a80520be801a40e82fd012c02a01482ca0be801a0d8837e0d4801214780520d0828d011c02a014801e0be83620048aee0dd809e3ef903a10f401f206802a0148012011804a0119f66007813a29da1fd011c01e410805200480aa193801a40e82a5007c4164108052004804602a90ea021801601e80922bba11a690801e84c81927ec401f014904200490ea2bb80aa007801a193821a1058afe23a805e30e8ada1eb83b9017c01243a8132193404700a80520048046242804b00c8685011df662bb84224108052004a132011868610682963008bda14a4047014803330a88f100acba62e6802900bc00261e402b2d18b422cf800241080520048ba22e79c220d4802a10584220bd802e05f83a67d9a11a1068c7e00c96fe2fe86a67c194ea4ec82c249981562b882c202e40330d48002410964e50d92c655881de4db402f004802a20690e900acaee2c58a1601480122bf809a3cc400b002802701881821f6823d002c0c600980760029d1a007a32a924879a00b802a08f804674683161bd8a86038819a0e0402f03180760029d1a0c586f606980c601d800a00b801210d80e100bc0c601d800a00b9d1a1bd81d6924402f1fc8061002c02e012806200a80c62e7807600987f66678d566df878e3028126002a02a5dc95b60a4825a05480125f898925b484a61d691f678d400b0128d1e0318b9e00b80623559b7e0498026302802a08f804601d878e913800a4e981a2017823a01f903a7db8c85002c04a34780c62e7802e0188d566df81260098c0a00a823e01d87f6667a44e2a195f602c801e028800a03280320de40a321380a1032c02e09f80b2007804a34780623559b7e0318b9e0098c0a01180761fd999e9138a86054800a00c8bb678240b30128d1e) (ReplayFast.packedGroup 2 0x8029002c002007929e008800a588991e268800e649400b000802600697e654a8392008801e4a78016268800a0729315008c002007929e00b801600896221048045008c0025f9952a4fe80260068fda3898f0a07080160c0802100bc012000801e8b0929d009c002007929e0058992))))) (ReplayFast.packedGroup 0 0xa0048006))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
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
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z581:=zu 11 0 [9,27,43] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1062:=zu 20 0 [28,4,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1375:=zu 26 0 [24,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1665:=zu 31 1 [29,23,15] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1918:=zu 36 1 [37,38,44] (by decide)
  have Z1924:=zu 36 1 [37,44,52] (by decide)
  have Z1925:=zu 36 1 [37,44,4] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2172:=zu 41 0 [45,33,57] (by decide)
  have Z2173:=zu 41 0 [45,33,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2357:=zu 45 1 [44,47,37] (by decide)
  have Z2360:=zu 45 1 [44,41,37] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2747:=zu 53 0 [55,49,21] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3172:=zu 61 0 [63,53,45] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3508:=zb 19 0 (by decide)
  have Z3514:=zb 19 4 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3543:=zb 22 5 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3593:=zb 28 2 (by decide)
  have Z3594:=zb 28 3 (by decide)
  have Z3595:=zb 28 4 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3637:=zb 33 3 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3658:=zb 35 4 (by decide)
  have Z3660:=zb 35 5 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3688:=zb 38 5 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3713:=zb 41 4 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3721:=zb 42 3 (by decide)
  have Z3722:=zb 42 4 (by decide)
  have Z3724:=zb 42 5 (by decide)
  have Z3735:=zb 44 1 (by decide)
  intro h16 h30 h56 h62 h64 h78 h87 h92 h95 h102 h116 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u31 := (R u95 (m.sepC 30 (by decide)) 95)
  have u38 := (R u102 (m.sepC 37 (by decide)) 102)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u52 := (R u116 (m.sepC 51 (by decide)) 116)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have u63 := (R u64 (R u62 (R u56 (zu 63 0 [62,61,55] (by decide)) 56) 62) 64)
  have u60 := (R u64 (R u62 (R u56 (zu 63 0 [61,59,55] (by decide)) 56) 62) 64)
  have u48 := (R u64 (R u62 (R u56 (zu 63 0 [61,55,47] (by decide)) 56) 62) 64)
  have u32 := (R u64 (R u62 (R u56 (zu 63 0 [61,55,31] (by decide)) 56) 62) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s27950 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (R (zp true [13,47] [32] 0 1 (by decide)) u48 48) u78 78),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z808,(zp true [11,35,38] [] 0 0 (by decide)),Z808,Z808⟩,⟨(R u95 (R Z1619 u87 87) 95),(R (R (zp true [22,41,47] [] 0 0 (by decide)) u48 48) u87 87),(R u95 (R Z1619 u87 87) 95),(R u95 (R Z1619 u87 87) 95)⟩,⟨(R (R u116 Z2675 116) u120 120),(R (zp false [5,23,29] [] 0 0 (by decide)) u30 30),(R (R u116 Z2675 116) u120 120),(R (R u116 Z2675 116) u120 120)⟩⟩,⟨⟨Z166,(R (zp true [31,41] [32] 0 1 (by decide)) u32 32),Z166,Z166⟩,⟨(R Z1014 u52 52),(R (R (zp true [13,26,59] [] 0 0 (by decide)) u60 60) u78 78),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u102 Z1983 102),(R (zp true [31,38,41] [] 0 0 (by decide)) u32 32),(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨(R Z2994 u126 126),(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z356,(R (zp true [7,19,59] [] 0 0 (by decide)) u60 60),Z356,Z356⟩,⟨Z1154,(R (zp true [14,26,62] [] 0 0 (by decide)) u63 63),Z1154,Z1154⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3451,(R (zp false [17,24,29] [] 0 0 (by decide)) u30 30),Z3451,Z3451⟩⟩,⟨⟨(R Z511 u78 78),(zp true [11,14,25] [] 0 0 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1352,(R (R (zp true [21,22,31] [] 0 0 (by decide)) u32 32) u87 87),Z1352,Z1352⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,9,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3682,(R (zp false [24,29,54] [] 0 0 (by decide)) u30 30),Z3682,Z3682⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R (zp true [19,22] [32] 0 1 (by decide)) u87 87),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [13,14,22] [] 0 0 (by decide)) u78 78) u87 87),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1755,(R (zp true [25,31,35] [] 0 0 (by decide)) u32 32),Z1755,Z1755⟩,⟨Z2731,(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),Z2731,Z2731⟩⟩,⟨⟨Z193,(R (R (zp true [47,62] [32] 0 1 (by decide)) u48 48) u63 63),Z193,Z193⟩,⟨Z1065,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1065,Z1065⟩,⟨Z2020,(R (R (zp true [35,59,62] [] 0 0 (by decide)) u60 60) u63 63),Z2020,Z2020⟩,⟨(R (R Z3101 u92 92) u128 128),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z384,(R (R (zp true [7,22,47] [] 0 0 (by decide)) u48 48) u87 87),Z384,Z384⟩,⟨(R u56 Z1214 56),(R (zp true [14,41,62] [] 0 0 (by decide)) u63 63),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨bk107.1.2.1.2.2.2,(zp false [17,53] [46] 0 1 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3495,(R (zp false [18,23,29] [] 0 0 (by decide)) u30 30),Z3495,Z3495⟩⟩,⟨⟨Z579,(zp true [11,19,38] [] 0 0 (by decide)),Z579,Z579⟩,⟨(R u95 Z1398 95),(R (zp true [21,28,31] [] 0 0 (by decide)) u32 32),(R u95 Z1398 95),(R u95 Z1398 95)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [3,23,29] [] 0 0 (by decide)) u30 30),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (R (zp true [22,47] [32] 0 1 (by decide)) u48 48) u87 87),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z922,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u48 48) u78 78),Z922,Z922⟩,⟨Z1850,(R (zp true [26,28,47] [] 0 0 (by decide)) u48 48),Z1850,Z1850⟩,⟨(R (R Z2835 u87 87) u120 120),(R (zp false [6,29,39] [] 0 0 (by decide)) u30 30),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z249,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z249,Z249⟩,⟨Z1107,(zp true [14,19,41] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨(R u102 Z2077 102),(R (zp false [3,29] [40] 1 0 (by decide)) u30 30),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z3317,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z3317,Z3317⟩⟩,⟨⟨Z400,(zp true [7,28,41] [] 0 0 (by decide)),Z400,Z400⟩,⟨Z1267,(R (zp true [19,22,38] [] 0 0 (by decide)) u87 87),Z1267,Z1267⟩,⟨bk107.2.1.1.2.2.1,(zp false [20,39] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3546,(R (zp false [20,24,29] [] 0 0 (by decide)) u30 30),Z3546,Z3546⟩⟩,⟨⟨(R Z615 u92 92),(R (zp true [11,22,25] [] 0 0 (by decide)) u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1490 u30 30) u31 31),(R (zp true [21,38,47] [] 0 0 (by decide)) u48 48),(R (R Z1490 u30 30) u31 31),(R (R Z1490 u30 30) u31 31)⟩,⟨bk49.1.2.2.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(m.conC 7 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [26,38] [32] 0 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R Z983 u87 87),(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1885,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u32 32) u48 48),Z1885,Z1885⟩,⟨bk113.2.2.2.1.2.2,(zp false [9,17,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z320,(zp true [7,14,25] [] 0 0 (by decide)),Z320,Z320⟩,⟨Z1135,(R (R (zp true [14,22,31] [] 0 0 (by decide)) u32 32) u87 87),Z1135,Z1135⟩,⟨Z2155,(zp false [5,54] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨Z3378,(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u30 30),Z3378,Z3378⟩⟩,⟨⟨Z472,(R (R (zp true [7,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z472,Z472⟩,⟨Z1315,(zp true [19,28,41] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨bk109.2.1.1.1.2,(R (zp false [29,54] [40] 1 0 (by decide)) u30 30),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3594,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z3594,Z3594⟩⟩,⟨⟨(R Z693 u16 16),(R (zp true [11,26,47] [] 0 0 (by decide)) u48 48),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1550,(R (R (zp true [22,26,47] [] 0 0 (by decide)) u48 48) u87 87),Z1550,Z1550⟩,⟨Z2575,(zp false [5,17,20] [] 0 0 (by decide)),Z2575,Z2575⟩,(R (zp true [11,31] [16] 1 0 (by decide)) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (zp true [14,22] [16] 1 0 (by decide)) u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z812,(R (zp true [11,35,62] [] 0 0 (by decide)) u63 63),Z812,Z812⟩,⟨(R u95 Z1653 95),(R (R (R (zp true [22,59,62] [] 0 0 (by decide)) u60 60) u63 63) u87 87),(R u95 Z1653 95),(R u95 Z1653 95)⟩,⟨(R (R u116 Z2680 116) u120 120),(R (zp false [5,24,29] [] 0 0 (by decide)) u30 30),(R (R u116 Z2680 116) u120 120),(R (R u116 Z2680 116) u120 120)⟩⟩,⟨⟨Z176,(R (R (zp true [31,62] [16] 1 0 (by decide)) u32 32) u63 63),Z176,Z176⟩,⟨(R u116 Z1022 116),(R (R (zp true [13,28,59] [] 0 0 (by decide)) u60 60) u78 78),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u102 Z1987 102),(R (R (zp true [31,41,47] [] 0 0 (by decide)) u32 32) u48 48),(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨(R Z2998 u126 126),(zp false [9,24,57] [] 0 0 (by decide)),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z363,(zp true [7,21,26] [] 0 0 (by decide)),Z363,Z363⟩,⟨Z1161,(R (zp true [14,28,62] [] 0 0 (by decide)) u63 63),Z1161,Z1161⟩,⟨(R u43 Z2225 43),(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3456,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z3456,Z3456⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [11,14,35] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R Z1356 u92 92),(R (R (zp true [21,22,59] [] 0 0 (by decide)) u60 60) u87 87),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2483,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u30 30),Z2483,Z2483⟩,⟨Z3707,(R (R (zp false [27,29,53] [] 0 0 (by decide)) u30 30) u92 92),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z35,(R (zp true [19,62] [16] 1 0 (by decide)) u63 63),Z35,Z35⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [13,14,31] [] 0 0 (by decide)) u32 32) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u102 Z1774 102),(R (R (zp true [25,31,59] [] 0 0 (by decide)) u32 32) u60 60),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [7,11,19] [] 0 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R Z1089 u87 87),(R (R (zp true [13,41,47] [] 0 0 (by decide)) u48 48) u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2032,(R (R (zp true [38,59,62] [] 0 0 (by decide)) u60 60) u63 63),Z2032,Z2032⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z388,(zp true [7,25,28] [] 0 0 (by decide)),Z388,Z388⟩,⟨Z1238,(R (zp true [19,21,22] [] 0 0 (by decide)) u87 87),Z1238,Z1238⟩,⟨Z2242,(zp false [18,23] [40] 1 0 (by decide)),Z2242,Z2242⟩,⟨Z3501,(R (R (zp false [18,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z3501,Z3501⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [11,19,62] [] 0 0 (by decide)) u63 63),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u95 Z1404 95),(R (zp true [21,28,59] [] 0 0 (by decide)) u60 60),(R u95 Z1404 95),(R u95 Z1404 95)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [3,24,29] [] 0 0 (by decide)) u30 30),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (zp true [25,31] [16] 1 0 (by decide)) u32 32),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z931,(R (R (zp true [13,21,31] [] 0 0 (by decide)) u32 32) u78 78),Z931,Z931⟩,⟨(R Z1862 u52 52),(R (R (zp true [26,31,47] [] 0 0 (by decide)) u32 32) u48 48),(R Z1862 u52 52),(R Z1862 u52 52)⟩,⟨(R Z2839 u87 87),(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z270 u38 38),(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1119 u30 30),(R (zp true [14,21,22] [] 0 0 (by decide)) u87 87),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2084,(zp false [3,53] [46] 0 1 (by decide)),Z2084,Z2084⟩,⟨Z3321,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u30 30),Z3321,Z3321⟩⟩,⟨⟨Z404,(R (zp true [7,31,38] [] 0 0 (by decide)) u32 32),Z404,Z404⟩,⟨Z1281,(zp true [19,25,28] [] 0 0 (by decide)),Z1281,Z1281⟩,⟨bk45.1.2.2.1.2.2,(zp false [20,54] [46] 0 1 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3557,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z3557,Z3557⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [11,22,47] [] 0 0 (by decide)) u48 48) u87 87),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R u95 Z1495 95),(R (zp true [21,41,59] [] 0 0 (by decide)) u60 60),(R u95 Z1495 95),(R u95 Z1495 95)⟩,⟨bk49.1.2.2.2.2.1,(zp false [5,9,23] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [28,31] [16] 1 0 (by decide)) u32 32),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R Z988 u87 87),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (zp true [28,35,59] [] 0 0 (by decide)) u60 60),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2942,(zp false [9,20,23] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z330,(R (zp true [7,14,47] [] 0 0 (by decide)) u48 48),Z330,Z330⟩,⟨Z1139,(R (R (zp true [14,22,62] [] 0 0 (by decide)) u63 63) u87 87),Z1139,Z1139⟩,⟨Z2176,(zp false [6,20] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨Z3393,(zp false [17,20,23] [] 0 0 (by decide)),Z3393,Z3393⟩⟩,⟨⟨Z483,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u78 78) u87 87),Z483,Z483⟩,⟨Z1322,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u32 32) u48 48),Z1322,Z1322⟩,⟨bk109.1.2.1.1.2,(zp false [53,54] [46] 0 1 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3632,(R (zp false [23,29,39] [] 0 0 (by decide)) u30 30),Z3632,Z3632⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(zp true [11,28,35] [] 0 0 (by decide)),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R Z1570 u78 78) u126 126),(R (R (zp true [22,28,47] [] 0 0 (by decide)) u48 48) u87 87),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u116 bk113.2.1.2.2.1 116),(R (zp false [5,17,29] [] 0 0 (by decide)) u30 30),(R u116 bk113.2.1.2.2.1 116),(R u116 bk113.2.1.2.2.1 116)⟩,(R (zp true [11,47] [16] 1 0 (by decide)) u48 48)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zp true [14,28] [32] 0 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z822,(R (zp true [11,41,47] [] 0 0 (by decide)) u48 48),Z822,Z822⟩,⟨(R (R Z1677 u92 92) u128 128),(R (zp true [25,26,59] [] 0 0 (by decide)) u60 60),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z184,(R (zp true [38,59] [32] 0 1 (by decide)) u60 60),Z184,Z184⟩,⟨(R u116 Z1031 116),(R (R (zp true [13,31,41] [] 0 0 (by decide)) u32 32) u78 78),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u102 Z1991 102),(R (R (R (zp true [31,47,62] [] 0 0 (by decide)) u32 32) u48 48) u63 63),(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z372,(R (zp true [7,21,47] [] 0 0 (by decide)) u48 48),Z372,Z372⟩,⟨(R Z1173 u31 31),(R (R (zp true [14,31,59] [] 0 0 (by decide)) u32 32) u60 60),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨bk107.2.1.1.1.1,(zp false [17,20] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3463,(R (zp false [17,29,33] [] 0 0 (by decide)) u30 30),Z3463,Z3463⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [11,14,62] [] 0 0 (by decide)) u63 63),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1364,(R (zp true [21,25,47] [] 0 0 (by decide)) u48 48),Z1364,Z1364⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [3,17,29] [] 0 0 (by decide)) u30 30),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3713,(R (zp false [29,33,39] [] 0 0 (by decide)) u30 30),Z3713,Z3713⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (zp true [21,47] [16] 1 0 (by decide)) u48 48),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z894,(R (R (zp true [13,14,62] [] 0 0 (by decide)) u63 63) u78 78),Z894,Z894⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [25,35,59] [] 0 0 (by decide)) u60 60),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2787,(zp false [6,18,23] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [7,11,28] [] 0 0 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R Z1094 u87 87),(R (R (R (zp true [13,59,62] [] 0 0 (by decide)) u60 60) u63 63) u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2046,(R (R (R (zp true [47,59,62] [] 0 0 (by decide)) u48 48) u60 60) u63 63),Z2046,Z2046⟩,⟨(R Z3153 u126 126),(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z392,(R (zp true [7,25,59] [] 0 0 (by decide)) u60 60),Z392,Z392⟩,⟨(R Z1248 u87 87),(R (zp true [19,21,31] [] 0 0 (by decide)) u32 32),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [18,29] [46] 0 1 (by decide)) u30 30),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3517,(R (zp false [18,29,54] [] 0 0 (by decide)) u30 30),Z3517,Z3517⟩⟩,⟨⟨Z592,(zp true [11,21,28] [] 0 0 (by decide)),Z592,Z592⟩,⟨Z1421,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u32 32) u48 48),Z1421,Z1421⟩,⟨bk113.1.2.1.1.1,(R (zp false [3,29,33] [] 0 0 (by decide)) u30 30),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 57 0 (by decide))⟩⟩,⟨⟨⟨Z87,(zp true [25,38] [32] 0 1 (by decide)),Z87,Z87⟩,⟨Z936,(R (R (zp true [13,21,47] [] 0 0 (by decide)) u48 48) u78 78),Z936,Z936⟩,⟨(R u116 Z1873 116),(R (zp true [26,38,47] [] 0 0 (by decide)) u48 48),(R u116 Z1873 116),(R u116 Z1873 116)⟩,⟨(R u64 (R u56 Z2849 56) 64),(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z285,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z285,Z285⟩,⟨Z1125,(zp true [14,21,35] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨Z2093,(zp false [5,17] [46] 0 1 (by decide)),Z2093,Z2093⟩,⟨Z3339,(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u30 30),Z3339,Z3339⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [7,31,62] [] 0 0 (by decide)) u32 32) u63 63),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1302,(R (zp true [19,25,59] [] 0 0 (by decide)) u60 60),Z1302,Z1302⟩,⟨bk45.1.2.1.2.1,(R (zp false [23,29] [40] 1 0 (by decide)) u30 30),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3574,(R (zp false [20,29,53] [] 0 0 (by decide)) u30 30),Z3574,Z3574⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(R (zp true [11,25,31] [] 0 0 (by decide)) u32 32),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1501,(R (R (zp true [21,59,62] [] 0 0 (by decide)) u60 60) u63 63),Z1501,Z1501⟩,⟨(R u116 bk113.1.2.1.2.2.2 116),(zp false [5,9,53] [] 0 0 (by decide)),(R u116 bk113.1.2.1.2.2.2 116),(R u116 bk113.1.2.1.2.2.2 116)⟩,(R (zp true [7,31] [32] 0 1 (by decide)) u32 32)⟩⟩,⟨⟨⟨Z148,(R (zp true [28,47] [32] 0 1 (by decide)) u48 48),Z148,Z148⟩,⟨Z992,(R (R (zp true [13,25,47] [] 0 0 (by decide)) u48 48) u78 78),Z992,Z992⟩,⟨(R u102 Z1970 102),(R (R (zp true [28,47,59] [] 0 0 (by decide)) u48 48) u60 60),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2970 u60 60),(zp false [9,20,53] [] 0 0 (by decide)),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z347 u87 87),(R (zp true [7,19,22] [] 0 0 (by decide)) u87 87),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1143,(R (zp true [14,25,47] [] 0 0 (by decide)) u48 48),Z1143,Z1143⟩,⟨Z2201,(R (zp false [6,29] [40] 1 0 (by decide)) u30 30),Z2201,Z2201⟩,⟨Z3412,(zp false [17,20,53] [] 0 0 (by decide)),Z3412,Z3412⟩⟩,⟨⟨Z500,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u32 32) u78 78),Z500,Z500⟩,⟨Z1338,(R (zp true [19,41,47] [] 0 0 (by decide)) u48 48),Z1338,Z1338⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [3,5,29] [] 0 0 (by decide)) u30 30),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3641,(zp false [23,53,57] [] 0 0 (by decide)),Z3641,Z3641⟩⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R (zp true [11,28,59] [] 0 0 (by decide)) u60 60),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u95 Z1602 95),(R (R (R (zp true [22,31,47] [] 0 0 (by decide)) u32 32) u48 48) u87 87),(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨bk113.2.1.1.1.2.2,(zp false [5,20,23] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (zp true [14,47] [16] 1 0 (by decide)) u48 48),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R Z826 u78 78),(R (R (zp true [11,47,62] [] 0 0 (by decide)) u48 48) u63 63),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [25,28,38] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [5,29,53] [] 0 0 (by decide)) u30 30),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z189,(R (zp true [41,59] [32] 0 1 (by decide)) u60 60),Z189,Z189⟩,⟨Z1044,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1044,Z1044⟩,⟨(R u102 Z1995 102),(R (zp true [35,41,47] [] 0 0 (by decide)) u48 48),(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [9,29,57] [] 0 0 (by decide)) u30 30),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R Z379 u16 16),(R (zp true [7,22,26] [] 0 0 (by decide)) u87 87),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1207,(R (zp true [14,38,59] [] 0 0 (by decide)) u60 60),Z1207,Z1207⟩,⟨bk107.1.2.2.1.1,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3488,(R (zp false [17,29,57] [] 0 0 (by decide)) u30 30),Z3488,Z3488⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [11,19,26] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R Z1382 u31 31),(zp true [21,26,41] [] 0 0 (by decide)),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3721,(R (zp false [29,39,54] [] 0 0 (by decide)) u30 30),Z3721,Z3721⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [22,26] [16] 1 0 (by decide)) u87 87),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z907,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z907,Z907⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u48 48) u60 60),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R Z2813 u63 63),(R (zp false [6,23,27] [] 0 0 (by decide)) u92 92),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [7,11,41] [] 0 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1099,(zp true [14,19,26] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z2056,(zp false [3,17] [46] 0 1 (by decide)),Z2056,Z2056⟩,⟨(R u95 Z3250 95),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),(R u95 Z3250 95),(R u95 Z3250 95)⟩⟩,⟨⟨Z396,(R (zp true [7,26,47] [] 0 0 (by decide)) u48 48),Z396,Z396⟩,⟨(R (R Z1252 u87 87) u120 120),(R (zp true [19,21,62] [] 0 0 (by decide)) u63 63),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨bk107.2.1.2.2.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3531,(R (zp false [20,23,29] [] 0 0 (by decide)) u30 30),Z3531,Z3531⟩⟩,⟨⟨Z606,(zp true [11,21,41] [] 0 0 (by decide)),Z606,Z606⟩,⟨(R Z1437 u60 60),(R (zp true [21,35,47] [] 0 0 (by decide)) u48 48),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [3,29,57] [] 0 0 (by decide)) u30 30),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [25,59] [16] 1 0 (by decide)) u60 60),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z959,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),Z959,Z959⟩,⟨(R u116 Z1879 116),(R (R (zp true [26,59,62] [] 0 0 (by decide)) u60 60) u63 63),(R u116 Z1879 116),(R u116 Z1879 116)⟩,⟨(R u64 (R u56 Z2860 56) 64),(zp false [9,17,24] [] 0 0 (by decide)),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z300,(R (R (zp true [7,13,62] [] 0 0 (by decide)) u63 63) u78 78),Z300,Z300⟩,⟨Z1131,(R (zp true [14,21,59] [] 0 0 (by decide)) u60 60),Z1131,Z1131⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [5,29] [40] 1 0 (by decide)) u30 30),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z3357,(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),Z3357,Z3357⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [7,41,47] [] 0 0 (by decide)) u48 48),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1307,(zp true [19,26,41] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨bk109.1.2.2.2.1,(R (R (zp false [27,29] [46] 0 1 (by decide)) u30 30) u92 92),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3585,(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),Z3585,Z3585⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [11,25,62] [] 0 0 (by decide)) u63 63),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u95 Z1507 95),(R (R (zp true [22,25,47] [] 0 0 (by decide)) u48 48) u87 87),(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(R (zp true [7,62] [32] 0 1 (by decide)) u63 63)⟩⟩,⟨⟨⟨Z161,(R (zp true [31,35] [32] 0 1 (by decide)) u32 32),Z161,Z161⟩,⟨Z1000,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u32 32) u78 78),Z1000,Z1000⟩,⟨(R u102 Z1976 102),(R (zp true [31,35,41] [] 0 0 (by decide)) u32 32),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2987,(R (zp false [9,23,29] [] 0 0 (by decide)) u30 30),Z2987,Z2987⟩⟩,⟨⟨(R Z351 u87 87),(zp true [7,19,35] [] 0 0 (by decide)),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1147,(R (zp true [14,26,31] [] 0 0 (by decide)) u32 32),Z1147,Z1147⟩,⟨Z2205,(zp false [9,53] [46] 0 1 (by decide)),Z2205,Z2205⟩,⟨Z3434,(R (zp false [17,23,29] [] 0 0 (by decide)) u30 30),Z3434,Z3434⟩⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [11,13,62] [] 0 0 (by decide)) u63 63) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1342,(R (R (zp true [19,59,62] [] 0 0 (by decide)) u60 60) u63 63),Z1342,Z1342⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (zp false [3,6,29] [] 0 0 (by decide)) u30 30),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3656,(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),Z3656,Z3656⟩⟩,⟨⟨(R u95 Z758 95),(R (zp true [11,31,41] [] 0 0 (by decide)) u32 32),(R u95 Z758 95),(R u95 Z758 95)⟩,⟨(R u95 Z1610 95),(R (R (zp true [22,35,47] [] 0 0 (by decide)) u48 48) u87 87),(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R u116 Z2663 116),(zp false [5,20,53] [] 0 0 (by decide)),(R u116 Z2663 116),(R u116 Z2663 116)⟩,(R (R (zp true [13,31] [16] 1 0 (by decide)) u32 32) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (R (zp true [13,59] [32] 0 1 (by decide)) u60 60) u78 78),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z809,(zp true [11,35,41] [] 0 0 (by decide)),Z809,Z809⟩,⟨(R u95 (R Z1622 u87 87) 95),(R (R (zp true [22,41,59] [] 0 0 (by decide)) u60 60) u87 87),(R u95 (R Z1622 u87 87) 95),(R u95 (R Z1622 u87 87) 95)⟩,⟨(R (R u116 Z2676 116) u120 120),(zp false [5,23,53] [] 0 0 (by decide)),(R (R u116 Z2676 116) u120 120),(R (R u116 Z2676 116) u120 120)⟩⟩,⟨⟨Z167,(R (R (zp true [31,47] [16] 1 0 (by decide)) u32 32) u48 48),Z167,Z167⟩,⟨Z1016,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u32 32) u78 78),Z1016,Z1016⟩,⟨(R u102 Z1984 102),(R (R (zp true [31,38,47] [] 0 0 (by decide)) u32 32) u48 48),(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨(R Z2995 u126 126),(R (zp false [9,24,29] [] 0 0 (by decide)) u30 30),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z357,(R (zp true [7,19,62] [] 0 0 (by decide)) u63 63),Z357,Z357⟩,⟨Z1155,(R (zp true [14,28,31] [] 0 0 (by decide)) u32 32),Z1155,Z1155⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3452,(zp false [17,24,39] [] 0 0 (by decide)),Z3452,Z3452⟩⟩,⟨⟨Z512,(zp true [11,14,26] [] 0 0 (by decide)),Z512,Z512⟩,⟨Z1353,(R (zp true [21,22,35] [] 0 0 (by decide)) u87 87),Z1353,Z1353⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,9,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3683,(R (zp false [24,29,57] [] 0 0 (by decide)) u30 30),Z3683,Z3683⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zp true [19,28] [16] 1 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R Z1756 u38 38),(R (zp true [25,31,38] [] 0 0 (by decide)) u32 32),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2734,(R (zp false [6,9,29] [] 0 0 (by decide)) u30 30),Z2734,Z2734⟩⟩,⟨⟨Z194,(R (R (zp true [59,62] [32] 0 1 (by decide)) u60 60) u63 63),Z194,Z194⟩,⟨Z1068,(R (R (zp true [13,38,47] [] 0 0 (by decide)) u48 48) u78 78),Z1068,Z1068⟩,⟨Z2021,(R (zp true [38,41,47] [] 0 0 (by decide)) u48 48),Z2021,Z2021⟩,⟨Z3105,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z3105,Z3105⟩⟩,⟨⟨Z385,(R (R (zp true [7,22,59] [] 0 0 (by decide)) u60 60) u87 87),Z385,Z385⟩,⟨(R u56 Z1217 56),(R (R (zp true [14,47,59] [] 0 0 (by decide)) u48 48) u60 60),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨bk107.1.2.1.2.2.1,(zp false [17,54] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3496,(zp false [18,23,53] [] 0 0 (by decide)),Z3496,Z3496⟩⟩,⟨⟨Z581,(zp true [11,19,41] [] 0 0 (by decide)),Z581,Z581⟩,⟨(R u95 Z1399 95),(zp true [21,28,35] [] 0 0 (by decide)),(R u95 Z1399 95),(R u95 Z1399 95)⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,23,39] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (R (zp true [22,62] [32] 0 1 (by decide)) u63 63) u87 87),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z923,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u63 63) u78 78),Z923,Z923⟩,⟨Z1852,(R (zp true [26,28,59] [] 0 0 (by decide)) u60 60),Z1852,Z1852⟩,⟨(R (R Z2836 u87 87) u120 120),(R (zp false [6,29,53] [] 0 0 (by decide)) u30 30),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z258,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),Z258,Z258⟩,⟨Z1108,(R (zp true [14,19,47] [] 0 0 (by decide)) u48 48),Z1108,Z1108⟩,⟨(R u102 Z2079 102),(R (zp false [3,29] [46] 0 1 (by decide)) u30 30),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z3318,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),Z3318,Z3318⟩⟩,⟨⟨Z401,(R (zp true [7,28,47] [] 0 0 (by decide)) u48 48),Z401,Z401⟩,⟨Z1275,(R (R (zp true [19,22,47] [] 0 0 (by decide)) u48 48) u87 87),Z1275,Z1275⟩,⟨bk107.2.2.1.1.1,(zp false [20,53] [40] 1 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3547,(zp false [20,24,53] [] 0 0 (by decide)),Z3547,Z3547⟩⟩,⟨⟨(R Z616 u92 92),(R (zp true [11,22,26] [] 0 0 (by decide)) u87 87),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1492 u31 31),(R (zp true [21,38,59] [] 0 0 (by decide)) u60 60),(R Z1492 u31 31),(R Z1492 u31 31)⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 61 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [26,41] [16] 1 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R Z984 u87 87),(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u48 48) u78 78) u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1890,(R (R (zp true [28,31,59] [] 0 0 (by decide)) u32 32) u60 60),Z1890,Z1890⟩,⟨bk113.2.2.2.2.1.1,(zp false [9,17,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z322,(zp true [7,14,26] [] 0 0 (by decide)),Z322,Z322⟩,⟨Z1136,(R (zp true [14,22,41] [] 0 0 (by decide)) u87 87),Z1136,Z1136⟩,⟨Z2172,(zp false [5,57] [46] 0 1 (by decide)),Z2172,Z2172⟩,⟨Z3382,(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u30 30),Z3382,Z3382⟩⟩,⟨⟨Z475,(R (R (zp true [7,59,62] [] 0 0 (by decide)) u60 60) u63 63),Z475,Z475⟩,⟨Z1316,(R (zp true [19,28,47] [] 0 0 (by decide)) u48 48),Z1316,Z1316⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [29,54] [46] 0 1 (by decide)) u30 30),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3595,(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),Z3595,Z3595⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (zp true [11,26,59] [] 0 0 (by decide)) u60 60),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1556,(R (R (zp true [22,26,59] [] 0 0 (by decide)) u60 60) u87 87),Z1556,Z1556⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,17,23] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(R (zp true [11,31] [32] 0 1 (by decide)) u32 32)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zp true [14,25] [16] 1 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z813,(zp true [11,38,41] [] 0 0 (by decide)),Z813,Z813⟩,⟨(R u95 Z1654 95),(zp true [25,26,28] [] 0 0 (by decide)),(R u95 Z1654 95),(R u95 Z1654 95)⟩,⟨bk49.2.1.2.2.2.2,(zp false [5,24,53] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z178,(R (R (zp true [31,62] [32] 0 1 (by decide)) u32 32) u63 63),Z178,Z178⟩,⟨(R u116 Z1025 116),(R (R (zp true [13,28,62] [] 0 0 (by decide)) u63 63) u78 78),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u102 Z1988 102),(R (R (zp true [31,41,59] [] 0 0 (by decide)) u32 32) u60 60),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2999,(R (R (zp false [9,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z2999,Z2999⟩⟩,⟨⟨Z365,(zp true [7,21,28] [] 0 0 (by decide)),Z365,Z365⟩,⟨Z1164,(R (zp true [14,31,35] [] 0 0 (by decide)) u32 32),Z1164,Z1164⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u30 30),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3458,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),Z3458,Z3458⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [11,14,41] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R Z1359 u92 92),(R (zp true [21,25,31] [] 0 0 (by decide)) u32 32),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2484 u128 128),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3708,(R (R (zp false [27,29,54] [] 0 0 (by decide)) u30 30) u92 92),Z3708,Z3708⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (zp true [21,31] [16] 1 0 (by decide)) u32 32),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u102 Z1775 102),(R (R (zp true [25,31,62] [] 0 0 (by decide)) u32 32) u63 63),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u102 Z2770 102),(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u30 30),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [7,11,21] [] 0 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R Z1090 u87 87),(R (R (zp true [13,41,59] [] 0 0 (by decide)) u60 60) u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2041,(R (R (zp true [41,47,59] [] 0 0 (by decide)) u48 48) u60 60),Z2041,Z2041⟩,⟨bk109.2.2.2.2.1,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z389,(R (zp true [7,25,31] [] 0 0 (by decide)) u32 32),Z389,Z389⟩,⟨Z1239,(zp true [19,21,25] [] 0 0 (by decide)),Z1239,Z1239⟩,⟨bk43.2.1.2.1.2.1,(zp false [18,23] [46] 0 1 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3506,(R (zp false [18,29,33] [] 0 0 (by decide)) u30 30),Z3506,Z3506⟩⟩,⟨⟨Z589,(R (zp true [11,21,22] [] 0 0 (by decide)) u87 87),Z589,Z589⟩,⟨(R Z1410 u92 92),(R (zp true [21,31,35] [] 0 0 (by decide)) u32 32),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk113.1.1.2.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 54 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zp true [25,31] [32] 0 0 (by decide)) u32 32),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z932,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),Z932,Z932⟩,⟨Z1864,(R (R (zp true [26,31,59] [] 0 0 (by decide)) u32 32) u60 60),Z1864,Z1864⟩,⟨(R u64 (R u56 Z2842 56) 64),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R Z273 u38 38),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1122,(zp true [14,21,25] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨(R u102 Z2086 102),(zp false [3,54] [46] 0 1 (by decide)),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z3322,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),Z3322,Z3322⟩⟩,⟨⟨Z405,(R (zp true [7,31,41] [] 0 0 (by decide)) u32 32),Z405,Z405⟩,⟨Z1284,(zp true [19,25,35] [] 0 0 (by decide)),Z1284,Z1284⟩,⟨bk45.1.2.2.1.1,(zp false [20,57] [40] 1 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3566,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),Z3566,Z3566⟩⟩,⟨⟨bk45.1.1.1.2.1,(R (R (zp true [11,22,59] [] 0 0 (by decide)) u60 60) u87 87),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨(R u95 Z1496 95),(R (zp true [21,41,62] [] 0 0 (by decide)) u63 63),(R u95 Z1496 95),(R u95 Z1496 95)⟩,⟨bk49.1.2.1.1.2.2,(zp false [5,9,24] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zp true [7,25] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [28,31] [32] 0 1 (by decide)) u32 32),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z989,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Z989,Z989⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (zp true [28,38,59] [] 0 0 (by decide)) u60 60),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2946,(zp false [9,20,24] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z333,(R (zp true [7,14,59] [] 0 0 (by decide)) u60 60),Z333,Z333⟩,⟨Z1140,(zp true [14,25,26] [] 0 0 (by decide)),Z1140,Z1140⟩,⟨Z2178,(zp false [6,20] [46] 0 1 (by decide)),Z2178,Z2178⟩,⟨Z3394,(zp false [17,20,24] [] 0 0 (by decide)),Z3394,Z3394⟩⟩,⟨⟨Z488,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z488,Z488⟩,⟨Z1323,(R (R (zp true [19,31,62] [] 0 0 (by decide)) u32 32) u63 63),Z1323,Z1323⟩,⟨bk109.2.1.2.1.1,(zp false [53,57] [46] 0 1 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3635,(R (zp false [23,29,53] [] 0 0 (by decide)) u30 30),Z3635,Z3635⟩⟩,⟨⟨Z724,(zp true [11,28,38] [] 0 0 (by decide)),Z724,Z724⟩,⟨(R (R Z1571 u78 78) u126 126),(R (R (zp true [22,31,35] [] 0 0 (by decide)) u32 32) u87 87),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u116 bk113.2.1.2.1.2.1 116),(zp false [5,17,53] [] 0 0 (by decide)),(R u116 bk113.2.1.2.1.2.1 116),(R u116 bk113.2.1.2.1.2.1 116)⟩,(R (zp true [11,47] [32] 0 1 (by decide)) u48 48)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zp true [14,31] [16] 1 0 (by decide)) u32 32),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z823,(R (zp true [11,41,59] [] 0 0 (by decide)) u60 60),Z823,Z823⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [25,26,62] [] 0 0 (by decide)) u63 63),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z185,(R (zp true [38,62] [32] 0 1 (by decide)) u63 63),Z185,Z185⟩,⟨(R u116 Z1034 116),(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u32 32) u48 48) u78 78),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u102 Z1992 102),(R (R (R (zp true [31,59,62] [] 0 0 (by decide)) u32 32) u60 60) u63 63),(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [9,29,39] [] 0 0 (by decide)) u30 30),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R Z375 u16 16),(R (zp true [7,21,59] [] 0 0 (by decide)) u60 60),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1201,(R (R (zp true [14,31,62] [] 0 0 (by decide)) u32 32) u63 63),Z1201,Z1201⟩,⟨bk107.1.2.2.2.1.1,(zp false [17,20] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3464,(R (zp false [17,29,39] [] 0 0 (by decide)) u30 30),Z3464,Z3464⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [11,19,21] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1374,(R (zp true [21,25,62] [] 0 0 (by decide)) u63 63),Z1374,Z1374⟩,⟨bk49.1.1.1.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3715,(R (zp false [29,33,53] [] 0 0 (by decide)) u30 30),Z3715,Z3715⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (zp true [21,47] [32] 0 1 (by decide)) u48 48),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z904,(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),Z904,Z904⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [25,38,47] [] 0 0 (by decide)) u48 48),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u56 Z2790 56),(R (zp false [6,18,27] [] 0 0 (by decide)) u92 92),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [7,11,31] [] 0 0 (by decide)) u32 32),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1095,(zp true [14,19,21] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z2048,(zp false [20] [40,46] 1 0 (by decide)),Z2048,Z2048⟩,⟨(R u64 (R u62 Z3169 62) 64),(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨Z393,(R (zp true [7,25,62] [] 0 0 (by decide)) u63 63),Z393,Z393⟩,⟨(R (R Z1249 u87 87) u120 120),(zp true [19,21,41] [] 0 0 (by decide)),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨bk107.2.1.2.1.2.1,(zp false [18,54] [46] 0 1 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3519,(R (zp false [18,29,57] [] 0 0 (by decide)) u30 30),Z3519,Z3519⟩⟩,⟨⟨Z593,(R (zp true [11,21,31] [] 0 0 (by decide)) u32 32),Z593,Z593⟩,⟨Z1427,(R (R (zp true [21,31,59] [] 0 0 (by decide)) u32 32) u60 60),Z1427,Z1427⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [3,29,39] [] 0 0 (by decide)) u30 30),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 57 3 (by decide))⟩⟩,⟨⟨⟨Z88,(zp true [25,41] [16] 1 0 (by decide)),Z88,Z88⟩,⟨Z941,(R (R (zp true [13,21,59] [] 0 0 (by decide)) u60 60) u78 78),Z941,Z941⟩,⟨(R u116 Z1875 116),(R (zp true [26,41,47] [] 0 0 (by decide)) u48 48),(R u116 Z1875 116),(R u116 Z1875 116)⟩,⟨(R u64 (R u56 Z2854 56) 64),(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R u102 Z289 102),(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1126,(zp true [14,21,38] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨(R Z2100 u120 120),(zp false [5,18] [46] 0 1 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z3351,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),Z3351,Z3351⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [7,35,62] [] 0 0 (by decide)) u63 63),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1304,(R (zp true [19,25,62] [] 0 0 (by decide)) u63 63),Z1304,Z1304⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [23,29] [46] 0 1 (by decide)) u30 30),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3575,(R (zp false [20,29,54] [] 0 0 (by decide)) u30 30),Z3575,Z3575⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [11,25,41] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u95 Z1503 95),(R (zp true [22,25,26] [] 0 0 (by decide)) u87 87),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u116 bk113.1.2.1.2.2.1 116),(zp false [5,9,57] [] 0 0 (by decide)),(R u116 bk113.1.2.1.2.2.1 116),(R u116 bk113.1.2.1.2.2.1 116)⟩,(zp true [7,38] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z158,(R (zp true [28,59] [32] 0 1 (by decide)) u60 60),Z158,Z158⟩,⟨Z994,(R (R (zp true [13,25,59] [] 0 0 (by decide)) u60 60) u78 78),Z994,Z994⟩,⟨(R u102 Z1972 102),(R (R (zp true [28,47,62] [] 0 0 (by decide)) u48 48) u63 63),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2975,(zp false [9,20,57] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨Z348,(zp true [7,19,25] [] 0 0 (by decide)),Z348,Z348⟩,⟨Z1144,(R (zp true [14,25,59] [] 0 0 (by decide)) u60 60),Z1144,Z1144⟩,⟨Z2202,(zp false [6,53] [46] 0 1 (by decide)),Z2202,Z2202⟩,⟨Z3415,(zp false [17,20,57] [] 0 0 (by decide)),Z3415,Z3415⟩⟩,⟨⟨Z501,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z501,Z501⟩,⟨Z1339,(R (zp true [19,41,59] [] 0 0 (by decide)) u60 60),Z1339,Z1339⟩,⟨(R u62 bk45.2.2.1.2.1 62),(zp false [3,5,39] [] 0 0 (by decide)),(R u62 bk45.2.2.1.2.1 62),(R u62 bk45.2.2.1.2.1 62)⟩,⟨Z3652,(R (R (zp false [24,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z3652,Z3652⟩⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R (zp true [11,28,62] [] 0 0 (by decide)) u63 63),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R u95 Z1604 95),(R (R (R (zp true [22,31,59] [] 0 0 (by decide)) u32 32) u60 60) u87 87),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨bk113.2.1.1.2.2.2,(zp false [5,20,24] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(R (zp true [13,25] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (zp true [14,47] [32] 0 1 (by decide)) u48 48),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R Z827 u78 78),(R (R (zp true [11,59,62] [] 0 0 (by decide)) u60 60) u63 63),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [25,28,47] [] 0 0 (by decide)) u48 48),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [5,29,54] [] 0 0 (by decide)) u30 30),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z190,(R (zp true [41,62] [32] 0 1 (by decide)) u63 63),Z190,Z190⟩,⟨Z1062,(R (R (zp true [13,35,47] [] 0 0 (by decide)) u48 48) u78 78),Z1062,Z1062⟩,⟨Z1996,(R (zp true [35,41,59] [] 0 0 (by decide)) u60 60),Z1996,Z1996⟩,⟨bk107.2.2.2.2.2.1,(zp false [9,53,57] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z380,(R (zp true [7,22,28] [] 0 0 (by decide)) u87 87),Z380,Z380⟩,⟨(R u56 Z1208 56),(R (zp true [14,38,62] [] 0 0 (by decide)) u63 63),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [17,29] [40] 1 0 (by decide)) u30 30),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3489,(R (zp false [18,20,27] [] 0 0 (by decide)) u92 92),Z3489,Z3489⟩⟩,⟨⟨Z559,(zp true [11,19,28] [] 0 0 (by decide)),Z559,Z559⟩,⟨(R Z1383 u31 31),(R (zp true [21,26,47] [] 0 0 (by decide)) u48 48),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [3,20,29] [] 0 0 (by decide)) u30 30),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3722,(R (zp false [29,53,54] [] 0 0 (by decide)) u30 30),Z3722,Z3722⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [22,28] [16] 1 0 (by decide)) u87 87),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z908,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z908,Z908⟩,⟨Z1833,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z1833,Z1833⟩,⟨Z2827,(R (zp false [6,23,29] [] 0 0 (by decide)) u30 30),Z2827,Z2827⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [7,11,47] [] 0 0 (by decide)) u48 48),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1101,(zp true [14,19,28] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨(R u56 Z2059 56),(zp false [3,20] [40] 1 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u95 Z3252 95),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),(R u95 Z3252 95),(R u95 Z3252 95)⟩⟩,⟨⟨Z397,(R (zp true [7,26,59] [] 0 0 (by decide)) u60 60),Z397,Z397⟩,⟨(R Z1253 u120 120),(R (zp true [19,22,25] [] 0 0 (by decide)) u87 87),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3540,(zp false [20,23,53] [] 0 0 (by decide)),Z3540,Z3540⟩⟩,⟨⟨Z609,(R (zp true [11,21,47] [] 0 0 (by decide)) u48 48),Z609,Z609⟩,⟨(R (R Z1439 u32 32) u60 60),(R (zp true [21,35,59] [] 0 0 (by decide)) u60 60),(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨bk113.1.1.1.1.1,(zp false [3,33,39] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [25,62] [32] 0 1 (by decide)) u63 63),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z960,(R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u87 87),Z960,Z960⟩,⟨(R u116 Z1880 116),(R (zp true [28,31,35] [] 0 0 (by decide)) u32 32),(R u116 Z1880 116),(R u116 Z1880 116)⟩,⟨(R u56 (R Z2863 u52 52) 56),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),(R u56 (R Z2863 u52 52) 56),(R u56 (R Z2863 u52 52) 56)⟩⟩,⟨⟨Z308,(zp true [7,14,19] [] 0 0 (by decide)),Z308,Z308⟩,⟨Z1132,(R (zp true [14,21,62] [] 0 0 (by decide)) u63 63),Z1132,Z1132⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [5,29] [46] 0 1 (by decide)) u30 30),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3372,(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u30 30),Z3372,Z3372⟩⟩,⟨⟨Z455,(R (zp true [7,41,59] [] 0 0 (by decide)) u60 60),Z455,Z455⟩,⟨Z1309,(R (zp true [19,26,47] [] 0 0 (by decide)) u48 48),Z1309,Z1309⟩,⟨bk109.2.1.1.1.1,(R (zp false [29,33] [40] 1 0 (by decide)) u30 30),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3589,(R (zp false [23,24,29] [] 0 0 (by decide)) u30 30),Z3589,Z3589⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [11,26,28] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1517,(R (R (zp true [22,25,59] [] 0 0 (by decide)) u60 60) u87 87),Z1517,Z1517⟩,⟨bk113.2.1.1.1.1,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u30 30),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zp true [11,14] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z162,(R (zp true [31,38] [16] 1 0 (by decide)) u32 32),Z162,Z162⟩,⟨Z1001,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1001,Z1001⟩,⟨(R u102 Z1979 102),(R (R (zp true [31,35,47] [] 0 0 (by decide)) u32 32) u48 48),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z2988,(zp false [9,23,53] [] 0 0 (by decide)),Z2988,Z2988⟩⟩,⟨⟨(R Z352 u87 87),(zp true [7,19,38] [] 0 0 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1149,(zp true [14,26,41] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z2206,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z2206,Z2206⟩,⟨Z3436,(zp false [17,23,53] [] 0 0 (by decide)),Z3436,Z3436⟩⟩,⟨⟨(R Z508 u78 78),(zp true [11,14,19] [] 0 0 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1343,(R (zp true [21,22,25] [] 0 0 (by decide)) u87 87),Z1343,Z1343⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,6,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3658,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z3658,Z3658⟩⟩,⟨⟨(R u95 Z764 95),(R (R (zp true [11,31,47] [] 0 0 (by decide)) u32 32) u48 48),(R u95 Z764 95),(R u95 Z764 95)⟩,⟨(R u95 Z1611 95),(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u116 Z2668 116),(zp false [5,20,57] [] 0 0 (by decide)),(R u116 Z2668 116),(R u116 Z2668 116)⟩,(R (R (zp true [13,31] [32] 0 1 (by decide)) u32 32) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R (R (zp true [13,62] [32] 0 1 (by decide)) u63 63) u78 78),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z810,(R (zp true [11,35,47] [] 0 0 (by decide)) u48 48),Z810,Z810⟩,⟨(R u95 (R Z1623 u87 87) 95),(R (R (R (zp true [22,47,59] [] 0 0 (by decide)) u48 48) u60 60) u87 87),(R u95 (R Z1623 u87 87) 95),(R u95 (R Z1623 u87 87) 95)⟩,⟨(R (R u116 Z2677 116) u120 120),(zp false [5,23,57] [] 0 0 (by decide)),(R (R u116 Z2677 116) u120 120),(R (R u116 Z2677 116) u120 120)⟩⟩,⟨⟨Z172,(R (R (zp true [31,47] [32] 0 1 (by decide)) u32 32) u48 48),Z172,Z172⟩,⟨(R u116 Z1019 116),(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u102 Z1985 102),(R (R (zp true [31,38,59] [] 0 0 (by decide)) u32 32) u60 60),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2996,(zp false [9,24,39] [] 0 0 (by decide)),Z2996,Z2996⟩⟩,⟨⟨Z359,(R (zp true [7,21,22] [] 0 0 (by decide)) u87 87),Z359,Z359⟩,⟨Z1158,(R (zp true [14,28,47] [] 0 0 (by decide)) u48 48),Z1158,Z1158⟩,⟨bk43.1.2.1.2.2.1,(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u92 92),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3454,(zp false [17,24,53] [] 0 0 (by decide)),Z3454,Z3454⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [11,14,28] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R Z1354 u92 92),(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3684,(zp false [24,53,57] [] 0 0 (by decide)),Z3684,Z3684⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (zp true [19,31] [32] 0 1 (by decide)) u32 32),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u102 Z1768 102),(R (zp true [25,31,41] [] 0 0 (by decide)) u32 32),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1077,(R (R (zp true [13,38,59] [] 0 0 (by decide)) u60 60) u78 78),Z1077,Z1077⟩,⟨Z2025,(R (zp true [38,41,62] [] 0 0 (by decide)) u63 63),Z2025,Z2025⟩,⟨(R u62 bk45.2.2.2.1.1 62),(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),(R u62 bk45.2.2.2.1.1 62),(R u62 bk45.2.2.2.1.1 62)⟩⟩,⟨⟨Z386,(R (R (zp true [7,22,62] [] 0 0 (by decide)) u63 63) u87 87),Z386,Z386⟩,⟨(R u56 Z1220 56),(R (R (zp true [14,47,62] [] 0 0 (by decide)) u48 48) u63 63),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨bk107.2.1.1.2.1.2,(zp false [18,20] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3498,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),Z3498,Z3498⟩⟩,⟨⟨(R Z586 u16 16),(R (zp true [11,19,47] [] 0 0 (by decide)) u48 48),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1401,(zp true [21,28,41] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,23,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 48 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zp true [25,28] [16] 1 0 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z924,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z924,Z924⟩,⟨Z1859,(R (zp true [26,28,62] [] 0 0 (by decide)) u63 63),Z1859,Z1859⟩,⟨(R (R Z2837 u87 87) u120 120),(R (zp false [6,29,54] [] 0 0 (by decide)) u30 30),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z261,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),Z261,Z261⟩,⟨Z1111,(R (zp true [14,19,59] [] 0 0 (by decide)) u60 60),Z1111,Z1111⟩,⟨Z2080,(zp false [3,39] [40] 1 0 (by decide)),Z2080,Z2080⟩,⟨Z3319,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),Z3319,Z3319⟩⟩,⟨⟨Z402,(R (zp true [7,28,59] [] 0 0 (by decide)) u60 60),Z402,Z402⟩,⟨Z1276,(R (R (zp true [19,22,59] [] 0 0 (by decide)) u60 60) u87 87),Z1276,Z1276⟩,⟨bk45.1.2.2.2.1,(zp false [20,53] [46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3553,(zp false [20,24,57] [] 0 0 (by decide)),Z3553,Z3553⟩⟩,⟨⟨(R Z617 u92 92),(R (zp true [11,22,28] [] 0 0 (by decide)) u87 87),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u95 Z1493 95),(R (zp true [21,38,62] [] 0 0 (by decide)) u63 63),(R u95 Z1493 95),(R u95 Z1493 95)⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [5,6,29] [] 0 0 (by decide)) u30 30),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(m.conC 6 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [26,47] [16] 1 0 (by decide)) u48 48),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z985 u87 87),(R (R (R (zp true [13,22,59] [] 0 0 (by decide)) u60 60) u78 78) u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨bk45.1.2.1.1.1,(R (R (zp true [28,31,62] [] 0 0 (by decide)) u32 32) u63 63),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨bk113.2.2.2.1.2.1,(zp false [9,18,23] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z323,(R (zp true [7,14,31] [] 0 0 (by decide)) u32 32),Z323,Z323⟩,⟨Z1137,(R (R (zp true [14,22,47] [] 0 0 (by decide)) u48 48) u87 87),Z1137,Z1137⟩,⟨Z2173,(zp false [6,17] [46] 0 1 (by decide)),Z2173,Z2173⟩,⟨Z3388,(zp false [17,18,20] [] 0 0 (by decide)),Z3388,Z3388⟩⟩,⟨⟨Z478,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z478,Z478⟩,⟨Z1317,(R (zp true [19,28,59] [] 0 0 (by decide)) u60 60),Z1317,Z1317⟩,⟨bk109.1.2.2.1.1,(zp false [33,53] [46] 0 1 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3613,(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),Z3613,Z3613⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (zp true [11,26,62] [] 0 0 (by decide)) u63 63),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R Z1568 u78 78) u126 126),(R (R (zp true [22,26,62] [] 0 0 (by decide)) u63 63) u87 87),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨bk49.2.1.1.2.2.1,(zp false [5,17,24] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,(zp true [11,38] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zp true [14,25] [32] 0 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z820,(R (zp true [11,38,47] [] 0 0 (by decide)) u48 48),Z820,Z820⟩,⟨(R u95 Z1659 95),(R (zp true [25,26,31] [] 0 0 (by decide)) u32 32),(R u95 Z1659 95),(R u95 Z1659 95)⟩,⟨bk49.2.2.1.2.1,(zp false [5,24,57] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z179,(zp true [38,41] [32] 0 1 (by decide)),Z179,Z179⟩,⟨Z1027,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u32 32) u78 78),Z1027,Z1027⟩,⟨(R u102 Z1989 102),(R (R (zp true [31,41,62] [] 0 0 (by decide)) u32 32) u63 63),(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z366,(R (zp true [7,21,31] [] 0 0 (by decide)) u32 32),Z366,Z366⟩,⟨Z1167,(R (zp true [14,31,38] [] 0 0 (by decide)) u32 32),Z1167,Z1167⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3460,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z3460,Z3460⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [11,14,47] [] 0 0 (by decide)) u48 48),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1360,(zp true [21,25,35] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨(R Z2485 u128 128),(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3710,(R (R (zp false [27,29,57] [] 0 0 (by decide)) u30 30) u92 92),Z3710,Z3710⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zp true [21,31] [32] 0 1 (by decide)) u32 32),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [13,14,47] [] 0 0 (by decide)) u48 48) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1781,(zp true [25,35,41] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨(R u102 Z2779 102),(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [7,11,22] [] 0 0 (by decide)) u87 87),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R Z1091 u87 87),(R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u48 48) u60 60) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2043,(R (R (zp true [41,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z2043,Z2043⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z390,(zp true [7,25,41] [] 0 0 (by decide)),Z390,Z390⟩,⟨Z1241,(zp true [19,21,26] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨bk43.2.1.2.1.1,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3508,(R (zp false [18,29,39] [] 0 0 (by decide)) u30 30),Z3508,Z3508⟩⟩,⟨⟨(R Z590 u16 16),(zp true [11,21,25] [] 0 0 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1415,(R (zp true [21,31,38] [] 0 0 (by decide)) u32 32),Z1415,Z1415⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u30 30) u92 92),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 55 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [25,31] [32] 0 1 (by decide)) u32 32),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z933,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z933,Z933⟩,⟨(R u116 Z1866 116),(R (R (zp true [26,31,62] [] 0 0 (by decide)) u32 32) u63 63),(R u116 Z1866 116),(R u116 Z1866 116)⟩,⟨(R u56 Z2844 56),(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z276,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z276,Z276⟩,⟨Z1123,(zp true [14,21,28] [] 0 0 (by decide)),Z1123,Z1123⟩,⟨(R u102 Z2088 102),(zp false [5,6] [46] 0 1 (by decide)),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨Z3324,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),Z3324,Z3324⟩⟩,⟨⟨Z406,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u32 32) u48 48),Z406,Z406⟩,⟨Z1287,(zp true [19,25,41] [] 0 0 (by decide)),Z1287,Z1287⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3569,(R (zp false [20,29,33] [] 0 0 (by decide)) u30 30),Z3569,Z3569⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (zp true [11,22,62] [] 0 0 (by decide)) u63 63) u87 87),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1497,(R (R (zp true [21,47,59] [] 0 0 (by decide)) u48 48) u60 60),Z1497,Z1497⟩,⟨(R u116 bk113.1.2.2.1.1 116),(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),(R u116 bk113.1.2.2.1.1 116),(R u116 bk113.1.2.2.1.1 116)⟩,(zp true [7,26] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [28,38] [32] 0 1 (by decide)),Z139,Z139⟩,⟨Z990,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u32 32) u78 78),Z990,Z990⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [28,41,47] [] 0 0 (by decide)) u48 48),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u62 Z2963 62),(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z335,(R (zp true [7,14,62] [] 0 0 (by decide)) u63 63),Z335,Z335⟩,⟨Z1141,(zp true [14,25,28] [] 0 0 (by decide)),Z1141,Z1141⟩,⟨Z2197,(zp false [6,23] [40] 1 0 (by decide)),Z2197,Z2197⟩,⟨Z3395,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z3395,Z3395⟩⟩,⟨⟨Z489,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z489,Z489⟩,⟨Z1327,(R (zp true [19,35,59] [] 0 0 (by decide)) u60 60),Z1327,Z1327⟩,⟨(R u109 Z2328 109),(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3637,(R (zp false [23,29,54] [] 0 0 (by decide)) u30 30),Z3637,Z3637⟩⟩,⟨⟨(R Z746 u16 16),(zp true [11,28,41] [] 0 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u95 Z1599 95),(R (R (zp true [22,31,38] [] 0 0 (by decide)) u32 32) u87 87),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R u116 bk113.2.1.2.1.1 116),(zp false [5,17,57] [] 0 0 (by decide)),(R u116 bk113.2.1.2.1.1 116),(R u116 bk113.2.1.2.1.1 116)⟩,(R (zp true [11,59] [32] 0 1 (by decide)) u60 60)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (zp true [14,31] [32] 0 1 (by decide)) u32 32),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R Z824 u78 78),(R (zp true [11,41,62] [] 0 0 (by decide)) u63 63),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp true [25,28,31] [] 0 0 (by decide)) u32 32),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk113.2.2.1.1.1,(R (zp false [5,29,33] [] 0 0 (by decide)) u30 30),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z186,(R (zp true [41,47] [16] 1 0 (by decide)) u48 48),Z186,Z186⟩,⟨(R Z1036 u92 92),(R (R (R (zp true [13,31,59] [] 0 0 (by decide)) u32 32) u60 60) u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u102 Z1993 102),(zp true [35,38,41] [] 0 0 (by decide)),(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨bk107.2.2.2.1.1,(R (zp false [9,29,53] [] 0 0 (by decide)) u30 30),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R Z377 u16 16),(R (zp true [7,21,62] [] 0 0 (by decide)) u63 63),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1202,(R (zp true [14,35,59] [] 0 0 (by decide)) u60 60),Z1202,Z1202⟩,⟨bk107.1.2.2.1.2.1,(zp false [17,23] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3465,(R (zp false [17,29,53] [] 0 0 (by decide)) u30 30),Z3465,Z3465⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [11,19,22] [] 0 0 (by decide)) u87 87),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1375,(zp true [21,26,28] [] 0 0 (by decide)),Z1375,Z1375⟩,⟨bk49.1.1.1.1.2.1,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,⟨Z3716,(R (zp false [29,33,54] [] 0 0 (by decide)) u30 30),Z3716,Z3716⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (zp true [21,62] [32] 0 1 (by decide)) u63 63),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z905,(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u87 87),Z905,Z905⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [25,38,59] [] 0 0 (by decide)) u60 60),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u56 Z2793 56),(R (zp false [6,18,29] [] 0 0 (by decide)) u30 30),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [7,11,35] [] 0 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1096,(R (zp true [14,19,22] [] 0 0 (by decide)) u87 87),Z1096,Z1096⟩,⟨Z2049,(zp false [3,5] [46] 0 1 (by decide)),Z2049,Z2049⟩,⟨(R u64 (R u62 Z3172 62) 64),(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u30 30),(R u64 (R u62 Z3172 62) 64),(R u64 (R u62 Z3172 62) 64)⟩⟩,⟨⟨Z394,(R (zp true [7,26,31] [] 0 0 (by decide)) u32 32),Z394,Z394⟩,⟨(R (R Z1250 u87 87) u120 120),(R (zp true [19,21,47] [] 0 0 (by decide)) u48 48),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨bk107.2.1.2.2.1.1,(zp false [20,23] [40] 1 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3521,(zp false [20,23,24] [] 0 0 (by decide)),Z3521,Z3521⟩⟩,⟨⟨Z596,(zp true [11,21,35] [] 0 0 (by decide)),Z596,Z596⟩,⟨(R Z1434 u32 32),(R (R (zp true [21,31,62] [] 0 0 (by decide)) u32 32) u63 63),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u30 30),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [25,47] [16] 1 0 (by decide)) u48 48),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z957,(R (R (zp true [13,21,62] [] 0 0 (by decide)) u63 63) u78 78),Z957,Z957⟩,⟨Z1876,(R (R (zp true [26,47,59] [] 0 0 (by decide)) u48 48) u60 60),Z1876,Z1876⟩,⟨(R u64 (R u56 Z2855 56) 64),(zp false [9,17,20] [] 0 0 (by decide)),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨(R u102 Z292 102),(R (R (zp true [7,13,47] [] 0 0 (by decide)) u48 48) u78 78),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1127,(zp true [14,21,41] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨Z2102,(zp false [5,20] [40] 1 0 (by decide)),Z2102,Z2102⟩,⟨Z3352,(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u30 30) u92 92),Z3352,Z3352⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [7,38,59] [] 0 0 (by decide)) u60 60),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1305,(zp true [19,26,28] [] 0 0 (by decide)),Z1305,Z1305⟩,⟨(R u45 Z2312 45),(zp false [23,54] [46] 0 1 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3581,(R (zp false [20,29,57] [] 0 0 (by decide)) u30 30),Z3581,Z3581⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [11,25,47] [] 0 0 (by decide)) u48 48),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u95 Z1504 95),(R (R (zp true [22,25,31] [] 0 0 (by decide)) u32 32) u87 87),(R u95 Z1504 95),(R u95 Z1504 95)⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(R (zp true [7,47] [32] 0 1 (by decide)) u48 48)⟩⟩,⟨⟨⟨Z159,(R (zp true [28,62] [32] 0 1 (by decide)) u63 63),Z159,Z159⟩,⟨Z995,(R (R (zp true [13,25,62] [] 0 0 (by decide)) u63 63) u78 78),Z995,Z995⟩,⟨(R u102 Z1973 102),(R (R (zp true [28,59,62] [] 0 0 (by decide)) u60 60) u63 63),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2976,(zp false [9,23,24] [] 0 0 (by decide)),Z2976,Z2976⟩⟩,⟨⟨(R Z349 u87 87),(zp true [7,19,26] [] 0 0 (by decide)),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1145,(R (zp true [14,25,62] [] 0 0 (by decide)) u63 63),Z1145,Z1145⟩,⟨Z2203,(zp false [6,54] [46] 0 1 (by decide)),Z2203,Z2203⟩,⟨Z3432,(zp false [17,23,24] [] 0 0 (by decide)),Z3432,Z3432⟩⟩,⟨⟨Z505,(R (R (zp true [11,13,47] [] 0 0 (by decide)) u48 48) u78 78),Z505,Z505⟩,⟨Z1340,(R (R (zp true [19,47,59] [] 0 0 (by decide)) u48 48) u60 60),Z1340,Z1340⟩,⟨bk109.2.2.1.1.1,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3653,(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),Z3653,Z3653⟩⟩,⟨⟨(R u95 Z753 95),(R (zp true [11,31,35] [] 0 0 (by decide)) u32 32),(R u95 Z753 95),(R u95 Z753 95)⟩,⟨(R u95 Z1605 95),(R (R (R (zp true [22,31,62] [] 0 0 (by decide)) u32 32) u63 63) u87 87),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (zp true [14,59] [32] 0 1 (by decide)) u60 60),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R Z829 u78 78),(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1731,(R (zp true [25,28,59] [] 0 0 (by decide)) u60 60),Z1731,Z1731⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [5,29,57] [] 0 0 (by decide)) u30 30),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z191,(R (R (zp true [47,59] [32] 0 1 (by decide)) u48 48) u60 60),Z191,Z191⟩,⟨Z1063,(R (R (zp true [13,35,59] [] 0 0 (by decide)) u60 60) u78 78),Z1063,Z1063⟩,⟨Z2006,(R (zp true [35,41,62] [] 0 0 (by decide)) u63 63),Z2006,Z2006⟩,⟨(R u116 Z3080 116),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z381,(R (R (zp true [7,22,31] [] 0 0 (by decide)) u32 32) u87 87),Z381,Z381⟩,⟨(R u56 Z1211 56),(R (zp true [14,41,47] [] 0 0 (by decide)) u48 48),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [17,29] [46] 0 1 (by decide)) u30 30),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3491,(R (zp false [18,20,29] [] 0 0 (by decide)) u30 30),Z3491,Z3491⟩⟩,⟨⟨Z565,(R (zp true [11,19,31] [] 0 0 (by decide)) u32 32),Z565,Z565⟩,⟨(R Z1385 u31 31),(R (zp true [21,26,59] [] 0 0 (by decide)) u60 60),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u49 Z2505 49),(zp false [3,20,39] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3724,(R (zp false [29,53,57] [] 0 0 (by decide)) u30 30),Z3724,Z3724⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (R (zp true [22,31] [16] 1 0 (by decide)) u32 32) u87 87),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z920,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u32 32) u78 78),Z920,Z920⟩,⟨Z1837,(R (R (zp true [25,59,62] [] 0 0 (by decide)) u60 60) u63 63),Z1837,Z1837⟩,⟨Z2830,(R (zp false [6,24,29] [] 0 0 (by decide)) u30 30),Z2830,Z2830⟩⟩,⟨⟨Z244,(R (zp true [7,11,59] [] 0 0 (by decide)) u60 60),Z244,Z244⟩,⟨Z1102,(R (zp true [14,19,31] [] 0 0 (by decide)) u32 32),Z1102,Z1102⟩,⟨(R u56 Z2068 56),(zp false [3,23] [46] 0 1 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u95 Z3255 95),(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨Z398,(R (zp true [7,26,62] [] 0 0 (by decide)) u63 63),Z398,Z398⟩,⟨Z1254,(R (zp true [19,22,28] [] 0 0 (by decide)) u87 87),Z1254,Z1254⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [20,29] [40] 1 0 (by decide)) u30 30),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3543,(zp false [20,23,57] [] 0 0 (by decide)),Z3543,Z3543⟩⟩,⟨⟨(R Z612 u92 92),(R (zp true [11,21,59] [] 0 0 (by decide)) u60 60),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1466,(R (zp true [21,35,62] [] 0 0 (by decide)) u63 63),Z1466,Z1466⟩,⟨(R u113 Z2521 113),(zp false [3,39,53] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 61 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (zp true [26,31] [16] 1 0 (by decide)) u32 32),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z970,(R (R (R (zp true [13,22,31] [] 0 0 (by decide)) u32 32) u78 78) u87 87),Z970,Z970⟩,⟨(R u116 Z1882 116),(R (zp true [28,31,38] [] 0 0 (by decide)) u32 32),(R u116 Z1882 116),(R u116 Z1882 116)⟩,⟨Z2893,(R (zp false [9,17,29] [] 0 0 (by decide)) u30 30),Z2893,Z2893⟩⟩,⟨⟨Z309,(zp true [7,14,21] [] 0 0 (by decide)),Z309,Z309⟩,⟨Z1133,(R (zp true [14,22,25] [] 0 0 (by decide)) u87 87),Z1133,Z1133⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [5,33] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z3373,(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u30 30),Z3373,Z3373⟩⟩,⟨⟨Z459,(R (zp true [7,41,62] [] 0 0 (by decide)) u63 63),Z459,Z459⟩,⟨Z1310,(R (zp true [19,26,59] [] 0 0 (by decide)) u60 60),Z1310,Z1310⟩,⟨bk109.1.2.2.1.2,(R (zp false [29,53] [40] 1 0 (by decide)) u30 30),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3591,(zp false [23,24,53] [] 0 0 (by decide)),Z3591,Z3591⟩⟩,⟨⟨(R Z665 u78 78),(R (zp true [11,26,31] [] 0 0 (by decide)) u32 32),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1546,(R (R (zp true [22,25,62] [] 0 0 (by decide)) u63 63) u87 87),Z1546,Z1546⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zp true [11,25] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z164,(R (zp true [31,38] [32] 0 1 (by decide)) u32 32),Z164,Z164⟩,⟨Z1003,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1003,Z1003⟩,⟨(R u102 Z1981 102),(R (R (zp true [31,35,59] [] 0 0 (by decide)) u32 32) u60 60),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2992,(zp false [9,23,54] [] 0 0 (by decide)),Z2992,Z2992⟩⟩,⟨⟨Z353,(zp true [7,19,41] [] 0 0 (by decide)),Z353,Z353⟩,⟨Z1151,(R (zp true [14,26,47] [] 0 0 (by decide)) u48 48),Z1151,Z1151⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3437,(zp false [17,23,57] [] 0 0 (by decide)),Z3437,Z3437⟩⟩,⟨⟨Z509,(zp true [11,14,21] [] 0 0 (by decide)),Z509,Z509⟩,⟨Z1350,(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),Z1350,Z1350⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [3,9,29] [] 0 0 (by decide)) u30 30),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3660,(R (zp false [24,29,39] [] 0 0 (by decide)) u30 30),Z3660,Z3660⟩⟩,⟨⟨(R u95 Z767 95),(R (R (zp true [11,31,59] [] 0 0 (by decide)) u32 32) u60 60),(R u95 Z767 95),(R u95 Z767 95)⟩,⟨(R u95 Z1614 95),(R (R (zp true [22,38,59] [] 0 0 (by decide)) u60 60) u87 87),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R u116 Z2669 116),(zp false [5,23,24] [] 0 0 (by decide)),(R u116 Z2669 116),(R u116 Z2669 116)⟩,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zp true [14,19] [16] 1 0 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z811,(R (zp true [11,35,59] [] 0 0 (by decide)) u60 60),Z811,Z811⟩,⟨(R u95 (R Z1624 u87 87) 95),(R (R (R (zp true [22,47,62] [] 0 0 (by decide)) u48 48) u63 63) u87 87),(R u95 (R Z1624 u87 87) 95),(R u95 (R Z1624 u87 87) 95)⟩,⟨(R (R u116 Z2679 116) u120 120),(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),(R (R u116 Z2679 116) u120 120),(R (R u116 Z2679 116) u120 120)⟩⟩,⟨⟨Z175,(R (R (zp true [31,59] [32] 0 1 (by decide)) u32 32) u60 60),Z175,Z175⟩,⟨Z1021,(R (R (zp true [13,28,47] [] 0 0 (by decide)) u48 48) u78 78),Z1021,Z1021⟩,⟨(R u102 Z1986 102),(R (R (zp true [31,38,62] [] 0 0 (by decide)) u32 32) u63 63),(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R Z2997 u126 126),(zp false [9,24,53] [] 0 0 (by decide)),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z360,(zp true [7,21,25] [] 0 0 (by decide)),Z360,Z360⟩,⟨Z1160,(R (zp true [14,28,59] [] 0 0 (by decide)) u60 60),Z1160,Z1160⟩,⟨bk43.2.1.1.2.1.2,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3455,(zp false [17,24,57] [] 0 0 (by decide)),Z3455,Z3455⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [11,14,31] [] 0 0 (by decide)) u32 32),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R Z1355 u92 92),(R (R (zp true [21,22,47] [] 0 0 (by decide)) u48 48) u87 87),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2482 u128 128),(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3688,(R (R (zp false [27,29,39] [] 0 0 (by decide)) u30 30) u92 92),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (zp true [19,47] [32] 0 1 (by decide)) u48 48),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1772,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u32 32) u48 48),Z1772,Z1772⟩,⟨(R u56 Z2747 56),(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨bk1.2.2.1.1.2.1,(zp true [7,11,14] [] 0 0 (by decide)),bk1.2.2.1.1.2.1,bk1.2.2.1.1.2.1⟩,⟨Z1078,(R (R (zp true [13,38,62] [] 0 0 (by decide)) u63 63) u78 78),Z1078,Z1078⟩,⟨Z2028,(R (R (zp true [38,47,59] [] 0 0 (by decide)) u48 48) u60 60),Z2028,Z2028⟩,⟨bk109.2.2.2.2.2.2,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u30 30),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z387,(zp true [7,25,26] [] 0 0 (by decide)),Z387,Z387⟩,⟨(R Z1222 u32 32),(R (R (zp true [14,59,62] [] 0 0 (by decide)) u60 60) u63 63),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨(R u107 Z2241 107),(zp false [18,20] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3500,(R (zp false [18,24,29] [] 0 0 (by decide)) u30 30),Z3500,Z3500⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [11,19,59] [] 0 0 (by decide)) u60 60),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u95 Z1403 95),(R (zp true [21,28,47] [] 0 0 (by decide)) u48 48),(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,23,54] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 48 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (zp true [25,31] [16] 0 0 (by decide)) u32 32),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z930,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z930,Z930⟩,⟨(R Z1861 u52 52),(R (zp true [26,31,38] [] 0 0 (by decide)) u32 32),(R Z1861 u52 52),(R Z1861 u52 52)⟩,⟨(R (R Z2838 u87 87) u120 120),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R Z269 u38 38),(R (R (zp true [7,13,22] [] 0 0 (by decide)) u78 78) u87 87),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1114,(R (zp true [14,19,62] [] 0 0 (by decide)) u63 63),Z1114,Z1114⟩,⟨Z2082,(zp false [3,39] [46] 0 1 (by decide)),Z2082,Z2082⟩,⟨Z3320,(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z403,(R (zp true [7,31,35] [] 0 0 (by decide)) u32 32),Z403,Z403⟩,⟨Z1278,(R (R (zp true [19,22,62] [] 0 0 (by decide)) u63 63) u87 87),Z1278,Z1278⟩,⟨bk45.2.1.1.1.1,(zp false [20,54] [40] 1 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3555,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z3555,Z3555⟩⟩,⟨⟨Z618,(R (R (zp true [11,22,31] [] 0 0 (by decide)) u32 32) u87 87),Z618,Z618⟩,⟨(R u95 Z1494 95),(R (zp true [21,41,47] [] 0 0 (by decide)) u48 48),(R u95 Z1494 95),(R u95 Z1494 95)⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,9,20] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zp true [7,11] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (zp true [26,47] [32] 0 1 (by decide)) u48 48),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z986,(R (R (R (zp true [13,22,62] [] 0 0 (by decide)) u63 63) u78 78) u87 87),Z986,Z986⟩,⟨(R u109 (R u102 Z1918 102) 109),(R (zp true [28,35,47] [] 0 0 (by decide)) u48 48),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [9,18,29] [] 0 0 (by decide)) u30 30),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z328,(zp true [7,14,41] [] 0 0 (by decide)),Z328,Z328⟩,⟨Z1138,(R (R (zp true [14,22,59] [] 0 0 (by decide)) u60 60) u87 87),Z1138,Z1138⟩,⟨Z2175,(zp false [6,18] [46] 0 1 (by decide)),Z2175,Z2175⟩,⟨Z3392,(R (zp false [17,18,29] [] 0 0 (by decide)) u30 30),Z3392,Z3392⟩⟩,⟨⟨Z480,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z480,Z480⟩,⟨Z1321,(R (zp true [19,31,38] [] 0 0 (by decide)) u32 32),Z1321,Z1321⟩,⟨bk109.1.2.1.2.1,(zp false [39,54] [46] 0 1 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3620,(R (zp false [23,29,33] [] 0 0 (by decide)) u30 30),Z3620,Z3620⟩⟩,⟨⟨(R Z696 u30 30),(R (zp true [11,28,31] [] 0 0 (by decide)) u32 32),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R Z1569 u78 78) u126 126),(R (R (zp true [22,28,31] [] 0 0 (by decide)) u32 32) u87 87),(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨(R u116 bk113.2.1.2.1.2.2 116),(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),(R u116 bk113.2.1.2.1.2.2 116),(R u116 bk113.2.1.2.1.2.2 116)⟩,(zp true [11,41] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zp true [14,26] [16] 1 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z821,(R (zp true [11,38,59] [] 0 0 (by decide)) u60 60),Z821,Z821⟩,⟨Z1665,(R (zp true [25,26,47] [] 0 0 (by decide)) u48 48),Z1665,Z1665⟩,⟨bk113.2.2.1.2.1,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u30 30) u92 92),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z181,(R (zp true [38,47] [32] 0 1 (by decide)) u48 48),Z181,Z181⟩,⟨(R u116 Z1028 116),(R (R (zp true [13,31,38] [] 0 0 (by decide)) u32 32) u78 78),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u102 Z1990 102),(R (R (R (zp true [31,47,59] [] 0 0 (by decide)) u32 32) u48 48) u60 60),(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z369,(zp true [7,21,41] [] 0 0 (by decide)),Z369,Z369⟩,⟨(R Z1170 u31 31),(R (R (zp true [14,31,47] [] 0 0 (by decide)) u32 32) u48 48),(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨bk107.1.2.2.2.1.2,(zp false [17,18] [46] 0 1 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3462,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z3462,Z3462⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [11,14,59] [] 0 0 (by decide)) u60 60),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1362,(zp true [21,25,38] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨(R Z2486 u128 128),(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3712,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z3712,Z3712⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [21,38] [32] 0 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z883,(R (R (zp true [13,14,59] [] 0 0 (by decide)) u60 60) u78 78),Z883,Z883⟩,⟨Z1784,(R (zp true [25,35,47] [] 0 0 (by decide)) u48 48),Z1784,Z1784⟩,⟨(R (R Z2782 u120 120) u126 126),(R (zp false [6,17,29] [] 0 0 (by decide)) u30 30),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [7,11,26] [] 0 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1093,(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u48 48) u63 63) u78 78),Z1093,Z1093⟩,⟨Z2044,(R (R (zp true [41,59,62] [] 0 0 (by decide)) u60 60) u63 63),Z2044,Z2044⟩,⟨bk109.2.2.1.2.1,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z391,(R (zp true [7,25,47] [] 0 0 (by decide)) u48 48),Z391,Z391⟩,⟨Z1244,(zp true [19,21,28] [] 0 0 (by decide)),Z1244,Z1244⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [18,29] [40] 1 0 (by decide)) u30 30),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3514,(R (zp false [18,29,53] [] 0 0 (by decide)) u30 30),Z3514,Z3514⟩⟩,⟨⟨(R Z591 u16 16),(zp true [11,21,26] [] 0 0 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1416,(R (zp true [21,31,41] [] 0 0 (by decide)) u32 32),Z1416,Z1416⟩,⟨bk113.1.1.2.1.1,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [25,35] [16] 1 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z934,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z934,Z934⟩,⟨(R u116 Z1869 116),(R (zp true [26,35,47] [] 0 0 (by decide)) u48 48),(R u116 Z1869 116),(R u116 Z1869 116)⟩,⟨(R u64 (R u56 Z2848 56) 64),(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u30 30),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R u102 Z283 102),(R (R (zp true [7,13,31] [] 0 0 (by decide)) u32 32) u78 78),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1124,(R (zp true [14,21,31] [] 0 0 (by decide)) u32 32),Z1124,Z1124⟩,⟨(R u102 Z2090 102),(zp false [5,9] [46] 0 1 (by decide)),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z3325,(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),Z3325,Z3325⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [7,31,59] [] 0 0 (by decide)) u32 32) u60 60),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1301,(R (zp true [19,25,47] [] 0 0 (by decide)) u48 48),Z1301,Z1301⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3572,(R (zp false [20,29,39] [] 0 0 (by decide)) u30 30),Z3572,Z3572⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [11,25,28] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1500,(R (R (zp true [21,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z1500,Z1500⟩,⟨(R u116 bk113.1.2.2.1.2.1 116),(R (zp false [5,9,29] [] 0 0 (by decide)) u30 30),(R u116 bk113.1.2.2.1.2.1 116),(R u116 bk113.1.2.2.1.2.1 116)⟩,(R (zp true [7,31] [16] 1 0 (by decide)) u32 32)⟩⟩,⟨⟨⟨Z141,(R (zp true [28,47] [16] 1 0 (by decide)) u48 48),Z141,Z141⟩,⟨Z991,(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),Z991,Z991⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [28,41,59] [] 0 0 (by decide)) u60 60),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u62 Z2965 62),(R (zp false [9,20,29] [] 0 0 (by decide)) u30 30),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z344,(zp true [7,19,21] [] 0 0 (by decide)),Z344,Z344⟩,⟨Z1142,(R (zp true [14,25,31] [] 0 0 (by decide)) u32 32),Z1142,Z1142⟩,⟨Z2200,(zp false [6,23] [46] 0 1 (by decide)),Z2200,Z2200⟩,⟨Z3399,(R (zp false [17,20,29] [] 0 0 (by decide)) u30 30),Z3399,Z3399⟩⟩,⟨⟨Z499,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z499,Z499⟩,⟨(R Z1330 u30 30),(R (zp true [19,35,62] [] 0 0 (by decide)) u63 63),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(zp false [3,5,17] [] 0 0 (by decide)),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩,⟨Z3639,(R (zp false [23,29,57] [] 0 0 (by decide)) u30 30),Z3639,Z3639⟩⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R (zp true [11,28,47] [] 0 0 (by decide)) u48 48),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u95 Z1601 95),(R (R (zp true [22,31,41] [] 0 0 (by decide)) u32 32) u87 87),(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨bk113.2.1.1.2.1,(R (zp false [5,18,29] [] 0 0 (by decide)) u30 30),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(R (zp true [11,62] [32] 0 1 (by decide)) u63 63)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zp true [14,38] [32] 0 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z825 u78 78),(R (R (zp true [11,47,59] [] 0 0 (by decide)) u48 48) u60 60),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [25,28,35] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.2.2.1.1,(R (zp false [5,29,39] [] 0 0 (by decide)) u30 30),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z188,(R (zp true [41,47] [32] 0 1 (by decide)) u48 48),Z188,Z188⟩,⟨Z1042,(R (R (R (zp true [13,31,62] [] 0 0 (by decide)) u32 32) u63 63) u78 78),Z1042,Z1042⟩,⟨(R u102 Z1994 102),(R (zp true [35,38,59] [] 0 0 (by decide)) u60 60),(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [9,29,54] [] 0 0 (by decide)) u30 30),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R Z378 u16 16),(R (zp true [7,22,25] [] 0 0 (by decide)) u87 87),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u56 Z1205 56),(zp true [14,38,41] [] 0 0 (by decide)),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3467,(R (zp false [17,29,54] [] 0 0 (by decide)) u30 30),Z3467,Z3467⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [11,19,25] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R Z1381 u31 31),(zp true [21,26,35] [] 0 0 (by decide)),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u30 30),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3719,(R (zp false [29,39,53] [] 0 0 (by decide)) u30 30),Z3719,Z3719⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zp true [22,25] [16] 1 0 (by decide)) u87 87),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z906,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z906,Z906⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [25,41,47] [] 0 0 (by decide)) u48 48),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u56 Z2797 56),(R (zp false [6,20,29] [] 0 0 (by decide)) u30 30),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [7,11,38] [] 0 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1098,(zp true [14,19,25] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨(R u56 Z2055 56),(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u62 (R Z3183 u30 30) 62),(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),(R u62 (R Z3183 u30 30) 62),(R u62 (R Z3183 u30 30) 62)⟩⟩,⟨⟨Z395,(zp true [7,26,41] [] 0 0 (by decide)),Z395,Z395⟩,⟨(R (R Z1251 u87 87) u120 120),(R (zp true [19,21,59] [] 0 0 (by decide)) u60 60),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨bk107.2.1.2.1.1,(zp false [20,23] [46] 0 1 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3524,(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),Z3524,Z3524⟩⟩,⟨⟨Z602,(zp true [11,21,38] [] 0 0 (by decide)),Z602,Z602⟩,⟨(R (R Z1435 u32 32) u60 60),(zp true [21,35,41] [] 0 0 (by decide)),(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [3,29,54] [] 0 0 (by decide)) u30 30),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(m.conC 8 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [25,47] [32] 0 1 (by decide)) u48 48),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z958,(R (R (zp true [13,22,25] [] 0 0 (by decide)) u78 78) u87 87),Z958,Z958⟩,⟨(R u116 Z1877 116),(R (R (zp true [26,47,62] [] 0 0 (by decide)) u48 48) u63 63),(R u116 Z1877 116),(R u116 Z1877 116)⟩,⟨(R u56 Z2856 56),(zp false [9,17,23] [] 0 0 (by decide)),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z294 u78 78),(R (R (zp true [7,13,59] [] 0 0 (by decide)) u60 60) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1128,(R (zp true [14,21,47] [] 0 0 (by decide)) u48 48),Z1128,Z1128⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [5,20] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3353,(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92),Z3353,Z3353⟩⟩,⟨⟨bk65.2.2.2.1.2.2,(R (zp true [7,38,62] [] 0 0 (by decide)) u63 63),bk65.2.2.2.1.2.2,bk65.2.2.2.1.2.2⟩,⟨Z1306,(R (zp true [19,26,31] [] 0 0 (by decide)) u32 32),Z1306,Z1306⟩,⟨bk109.1.2.2.2.2.1,(R (R (zp false [27,29] [40] 1 0 (by decide)) u30 30) u92 92),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3582,(zp false [20,53,57] [] 0 0 (by decide)),Z3582,Z3582⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [11,25,59] [] 0 0 (by decide)) u60 60),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u95 Z1506 95),(R (zp true [22,25,41] [] 0 0 (by decide)) u87 87),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨bk113.1.2.2.2.1,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(R (zp true [7,59] [32] 0 1 (by decide)) u60 60)⟩⟩,⟨⟨⟨Z160,(R (zp true [31,35] [16] 1 0 (by decide)) u32 32),Z160,Z160⟩,⟨Z997,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z997,Z997⟩,⟨(R u102 Z1975 102),(R (zp true [31,35,38] [] 0 0 (by decide)) u32 32),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2986,(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),Z2986,Z2986⟩⟩,⟨⟨(R Z350 u87 87),(zp true [7,19,28] [] 0 0 (by decide)),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1146,(zp true [14,26,28] [] 0 0 (by decide)),Z1146,Z1146⟩,⟨Z2204,(zp false [9,20] [40] 1 0 (by decide)),Z2204,Z2204⟩,⟨Z3433,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),Z3433,Z3433⟩⟩,⟨⟨(R Z506 u78 78),(R (R (zp true [11,13,59] [] 0 0 (by decide)) u60 60) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1341,(R (R (zp true [19,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z1341,Z1341⟩,⟨(R u109 (R u102 Z2357 102) 109),(zp false [3,6,23] [] 0 0 (by decide)),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3654,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),Z3654,Z3654⟩⟩,⟨⟨(R u95 Z756 95),(R (zp true [11,31,38] [] 0 0 (by decide)) u32 32),(R u95 Z756 95),(R u95 Z756 95)⟩,⟨(R u95 Z1608 95),(R (zp true [22,35,41] [] 0 0 (by decide)) u87 87),(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R u116 Z2662 116),(R (zp false [5,20,29] [] 0 0 (by decide)) u30 30),(R u116 Z2662 116),(R u116 Z2662 116)⟩,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(R (zp true [14,62] [32] 0 1 (by decide)) u63 63),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1754 u38 38),(R (zp true [25,28,62] [] 0 0 (by decide)) u63 63),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨bk113.2.1.2.2.2.1,(zp false [5,53,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z192,(R (R (zp true [47,62] [16] 1 0 (by decide)) u48 48) u63 63),Z192,Z192⟩,⟨Z1064,(R (R (zp true [13,35,62] [] 0 0 (by decide)) u63 63) u78 78),Z1064,Z1064⟩,⟨Z2018,(R (R (zp true [35,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z2018,Z2018⟩,⟨(R u116 Z3092 116),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z383,(R (zp true [7,22,41] [] 0 0 (by decide)) u87 87),Z383,Z383⟩,⟨Z1213,(R (zp true [14,41,59] [] 0 0 (by decide)) u60 60),Z1213,Z1213⟩,⟨bk107.2.1.1.1.2.1,(zp false [17,39] [46] 0 1 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3493,(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),Z3493,Z3493⟩⟩,⟨⟨Z573,(zp true [11,19,35] [] 0 0 (by decide)),Z573,Z573⟩,⟨(R u95 Z1397 95),(R (zp true [21,26,62] [] 0 0 (by decide)) u63 63),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨bk113.1.1.1.2.1,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3735,(R (zp false [29,54,57] [] 0 0 (by decide)) u30 30),Z3735,Z3735⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (R (zp true [22,31] [32] 0 1 (by decide)) u32 32) u87 87),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z921,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z921,Z921⟩,⟨Z1841,(R (zp true [26,28,31] [] 0 0 (by decide)) u32 32),Z1841,Z1841⟩,⟨(R Z2834 u120 120),(R (R (zp false [6,27,29] [] 0 0 (by decide)) u30 30) u92 92),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z247,(R (zp true [7,11,62] [] 0 0 (by decide)) u63 63),Z247,Z247⟩,⟨Z1105,(zp true [14,19,35] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨(R u102 Z2076 102),(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R Z3258 u128 128),(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u30 30),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z399,(R (zp true [7,28,31] [] 0 0 (by decide)) u32 32),Z399,Z399⟩,⟨Z1255,(R (R (zp true [19,22,31] [] 0 0 (by decide)) u32 32) u87 87),Z1255,Z1255⟩,⟨bk107.2.1.1.2.2.2,(zp false [20,33] [40] 1 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3545,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),Z3545,Z3545⟩⟩,⟨⟨(R Z614 u92 92),(R (zp true [11,21,62] [] 0 0 (by decide)) u63 63),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R Z1489 u30 30) u31 31),(zp true [21,38,41] [] 0 0 (by decide)),(R (R Z1489 u30 30) u31 31),(R (R Z1489 u30 30) u31 31)⟩,⟨Z2522,(zp false [3,39,54] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 61 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (zp true [26,31] [32] 0 1 (by decide)) u32 32),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z971,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u78 78) u87 87),Z971,Z971⟩,⟨(R u116 Z1883 116),(R (zp true [28,31,41] [] 0 0 (by decide)) u32 32),(R u116 Z1883 116),(R u116 Z1883 116)⟩,⟨bk49.2.2.2.1.1,(zp false [9,17,39] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z310,(R (zp true [7,14,22] [] 0 0 (by decide)) u87 87),Z310,Z310⟩,⟨Z1134,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),Z1134,Z1134⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [5,53] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z3375,(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u30 30),Z3375,Z3375⟩⟩,⟨⟨Z471,(R (R (zp true [7,47,59] [] 0 0 (by decide)) u48 48) u60 60),Z471,Z471⟩,⟨Z1311,(R (zp true [19,28,31] [] 0 0 (by decide)) u32 32),Z1311,Z1311⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [29,53] [46] 0 1 (by decide)) u30 30),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3593,(zp false [23,24,57] [] 0 0 (by decide)),Z3593,Z3593⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(zp true [11,26,41] [] 0 0 (by decide)),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1547,(R (R (zp true [22,26,31] [] 0 0 (by decide)) u32 32) u87 87),Z1547,Z1547⟩,⟨bk113.1.2.1.2.1,(zp false [5,17,18] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zp true [11,26] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z165,(R (zp true [31,41] [16] 1 0 (by decide)) u32 32),Z165,Z165⟩,⟨Z1006,(R (R (zp true [13,26,47] [] 0 0 (by decide)) u48 48) u78 78),Z1006,Z1006⟩,⟨(R u102 Z1982 102),(R (R (zp true [31,35,62] [] 0 0 (by decide)) u32 32) u63 63),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R Z2993 u126 126),(zp false [9,23,57] [] 0 0 (by decide)),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z354,(R (zp true [7,19,47] [] 0 0 (by decide)) u48 48),Z354,Z354⟩,⟨Z1152,(R (zp true [14,26,59] [] 0 0 (by decide)) u60 60),Z1152,Z1152⟩,⟨bk43.2.1.1.1.1,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3439,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z3439,Z3439⟩⟩,⟨⟨(R Z510 u78 78),(R (zp true [11,14,22] [] 0 0 (by decide)) u87 87),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1351,(R (zp true [21,22,28] [] 0 0 (by decide)) u87 87),Z1351,Z1351⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,9,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3680,(R (zp false [24,29,53] [] 0 0 (by decide)) u30 30),Z3680,Z3680⟩⟩,⟨⟨Z772,(R (R (zp true [11,31,62] [] 0 0 (by decide)) u32 32) u63 63),Z772,Z772⟩,⟨(R u95 Z1617 95),(R (R (zp true [22,38,62] [] 0 0 (by decide)) u63 63) u87 87),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u116 Z2674 116),(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),(R u116 Z2674 116),(R u116 Z2674 116)⟩,(R (R (zp true [13,47] [16] 1 0 (by decide)) u48 48) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
