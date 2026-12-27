import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1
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
private def s40814 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309873) (lf 103365502009386) (lf 57349)) (node (lf 127555698213028) (lf 9150449830861283524624) (lf 127555698213028) (lf 127555698213028)) (node (lf 1695947) (lf 1004406080392364044) (lf 1695947) (lf 1695947)) (node (lf 16175145191) (lf 6936741460621285212172) (lf 16175145191) (lf 16175145191))) (node (node (lf 9731907717) (lf 3309933) (lf 7674728338052042227762) (lf 9731907717)) (node (lf 35737416605713) (lf 1135020364117164060) (lf 35737416605713) (lf 35737416605713)) (node (lf 132505178595473) (lf 116009482977316) (lf 132505178595473) (lf 132505178595473)) (node (lf 9372026984762366017742) (lf 6936777490517815869454) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10035389090457605750796) (lf 123156241842204) (lf 134156391448686) (lf 10035389090457605750796)) (node (lf 8120639541) (lf 8855337974269622157364) (lf 8120639541) (lf 8120639541)) (node (lf 15101272265) (lf 1062965523153518652) (lf 15101272265) (lf 15101272265)) (node (lf 9298276040562678857908) (lf 8707800032884510294036) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 972878685320429716) (lf 1135020368882270286) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 175926223011888) (lf 9372026963314640552008) (lf 175926223011888) (lf 175926223011888)) (node (lf 876611) (lf 7674611221371986198536) (lf 876611) (lf 876611)) (node (lf 9335178535360133824700) (lf 6567806592340562624548) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1335443) (lf 3350935) (lf 846774590507466800) (lf 1335443)) (node (lf 33538124898341) (lf 8855446040869469945872) (lf 33538124898341) (lf 33538124898341)) (node (lf 15906513037) (lf 950360685974847502) (lf 15906513037) (lf 15906513037)) (node (lf 7315742795) (lf 6789203536828359393292) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624270987) (lf 3506553) (lf 1062953978012991544) (lf 13624270987)) (node (lf 64325255864371) (lf 1144052852273938460) (lf 64325255864371) (lf 64325255864371)) (node (lf 1990867) (lf 950360687585460262) (lf 1990867) (lf 1990867)) (node (lf 62129454063665) (lf 127552879132686) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 936836693155233932) (lf 1008913530458210348) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 16845889725) (lf 9150593965840568942644) (lf 16845889725) (lf 16845889725)) (node (lf 12765696388744587329562) (lf 1062972121565462608) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 13872496543863466164280) (lf 11007164452) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 85837127663780156267462668) (lf 1135030259721961539) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1613893) (lf 9150593983432754987092) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 855785093397413896) (lf 1990819) (lf 1990819)) (node (lf 3285391) (lf 8707664933691781955620) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074084997) (lf 3490127) (lf 936852081955274800) (lf 11074084997)) (node (lf 90673421238059478307602444) (lf 1080958476085461020) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12322920481182758518798) (lf 950360686377500692) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 110016824881924623630630956) (lf 12751831052) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11610988683) (lf 3539327) (lf 107764756545596) (lf 11610988683)) (node (lf 64324987297813) (lf 9371810775139363586092) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 116011093688368) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846332147) (lf 9002749779680795328532) (lf 16846332147) (lf 16846332147))) (node (node (lf 46731190509573) (lf 1116999922052169780) (lf 46731190509573) (lf 46731190509573)) (node (lf 1126003272882405530) (lf 7822347334334842257472) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 6510321749) (lf 15839518828) (lf 6510321749) (lf 6510321749)) (node (lf 8523849851) (lf 127554087092272) (lf 8523849851) (lf 8523849851))) (node (node (lf 1368227) (lf 864770297587531792) (lf 1368227) (lf 1368227)) (node (lf 13893181639) (lf 9372063014101892137072) (lf 13893181639) (lf 13893181639)) (node (lf 15638241445) (lf 7674485122781442850828) (lf 15638241445) (lf 15638241445)) (node (lf 3522833) (lf 130852890460196) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 1062977062656868400) (lf 11208351879)) (node (lf 1062952877763625100) (lf 1008911876090232860) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750412305) (lf 14966587440) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104127590573) (lf 1044923084010487822) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 927820697673220230) (lf 1135014318145765392) (lf 129755526299716) (lf 927820697673220230)) (node (lf 103915996881045) (lf 9371954890327439704108) (lf 103915996881045) (lf 103915996881045)) (node (lf 1826967) (lf 14161428530) (lf 1826967) (lf 1826967)) (node (lf 134706483601589) (lf 1098959680723877908) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12416376981) (lf 1080971125838446656) (lf 12416376981) (lf 12416376981)) (node (lf 12953559213) (lf 9298239982621621616704) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401323098192) (lf 855762003652886536) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 68726792364093) (lf 1062952876890751036) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8412526040113556504708) (lf 9297933711458680799248) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135164195684672269221896) (lf 1062965519663857672) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577847527) (lf 936836692819181580) (lf 16577847527) (lf 16577847527)) (node (lf 3490079) (lf 1044928579018031146) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1106053) (lf 3309875) (lf 8560172049193664806954) (lf 1106053)) (node (lf 127555698196616) (lf 8855337954478412857360) (lf 127555698196616) (lf 127555698196616)) (node (lf 13893197963) (lf 1071979316256817164) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803301) (lf 9002776796880513089548) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13490069641) (lf 3408241) (lf 8707908135768241799218) (lf 13490069641)) (node (lf 11216124835161333661712) (lf 1117009263874179100) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16175079633) (lf 1004406082002976804) (lf 16175079633) (lf 16175079633)) (node (lf 1144046262788341966) (lf 855785093800067086) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 88520417992845) (lf 136350381572124) (lf 88520417992845) (lf 88520417992845)) (node (lf 12953526453) (lf 7822347327737772490804) (lf 12953526453) (lf 12953526453)) (node (lf 1777865) (lf 12617146428) (lf 1777865) (lf 1777865)) (node (lf 8523800691) (lf 9003074038853966594068) (lf 8523800691) (lf 8523800691))) (node (node (lf 1269787) (lf 1080980471888609364) (lf 1269787) (lf 1269787)) (node (lf 106115691421857) (lf 8265096221399022469198) (lf 106115691421857) (lf 106115691421857)) (node (lf 1925349) (lf 801715503818473480) (lf 1925349) (lf 1925349)) (node (lf 210015244730486) (lf 9002776810074652622884) (lf 210015244730486) (lf 210015244730486)))) (node (node (node (lf 872488965) (lf 3506497) (lf 1098976173398310960) (lf 872488965)) (node (lf 59927477723179) (lf 9150666003643397701648) (lf 59927477723179) (lf 59927477723179)) (node (lf 15906611341) (lf 122608298344462) (lf 15906611341) (lf 15906611341)) (node (lf 15906726091) (lf 9002812825677532119052) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 3375485) (lf 8707800052675719594040) (lf 1155085)) (node (lf 29140480991253) (lf 8264952087519248678956) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632900) (lf 1044951123167608870) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312604388730732592) (lf 738678309751390228) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3422724115) (lf 864790095440904244) (lf 3422724115) (lf 3422724115)) (node (lf 12684976283) (lf 9298239976024551850036) (lf 12684976283) (lf 12684976283)) (node (lf 1810587) (lf 14966980688) (lf 1810587) (lf 1810587)) (node (lf 13872496542763149099064) (lf 801734202898137130) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 19193348110) (lf 1144037463741677664) (lf 19193348110) (lf 19193348110)) (node (lf 14295834821) (lf 9298239993616737894484) (lf 14295834821) (lf 14295834821)) (node (lf 7852597349) (lf 103363220307976) (lf 7852597349) (lf 7852597349)) (node (lf 3514795) (lf 8707691955289546227748) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 3391829) (lf 1098981670956531760) (lf 13221601413)) (node (lf 103915460059277) (lf 864790088797028380) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405532717199) (lf 1044957719029415956) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175177963) (lf 127552744914956) (lf 16175177963) (lf 16175177963))) (node (node (lf 11610988677) (lf 864780748316999696) (lf 8781695117560772362300) (lf 11610988677)) (node (lf 101716973740197) (lf 9371846803936382615596) (lf 101716973740197) (lf 101716973740197)) (node (lf 974919) (lf 116012436029488) (lf 974919) (lf 974919)) (node (lf 2007157) (lf 6936741465019331723284) (lf 2007157) (lf 2007157))) (node (node (lf 12147925139) (lf 1144021519816441908) (lf 12147925139) (lf 12147925139)) (node (lf 35738221977629) (lf 9298086860234290741312) (lf 35738221977629) (lf 35738221977629)) (node (lf 6241820701) (lf 16376291444) (lf 6241820701) (lf 6241820701)) (node (lf 8523833451) (lf 828760198708920370) (lf 8523833451) (lf 8523833451))) (node (node (lf 10773132750418740527108) (lf 1008885487810871312) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13893165191) (lf 1004380791356112904) (lf 13893165191) (lf 13893165191)) (node (lf 16443547845) (lf 6567707499954620760076) (lf 16443547845) (lf 16443547845)) (node (lf 3293461) (lf 846767993437683750) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 1071986461069115440) (lf 7305658333200028598407)) (node (lf 3288653839) (lf 1144019866924613660) (lf 3288653839) (lf 3288653839)) (node (lf 62127843385361) (lf 122608164274236) (lf 62127843385361) (lf 62127843385361)) (node (lf 1957999) (lf 90169483231246) (lf 1957999) (lf 1957999))) (node (node (lf 113259295359110) (lf 94562496643100) (lf 9003056057440805912656) (lf 113259295359110)) (node (lf 6936804533563976614036) (lf 9372062976718496792620) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002143725928598) (lf 950373882933149752) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905641205973) (lf 8707664924895688933396) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10805747849) (lf 1135014321366990912) (lf 10805747849) (lf 10805747849)) (node (lf 16980091053) (lf 9372081002112122585152) (lf 16980091053) (lf 16980091053)) (node (lf 193520556769360) (lf 8707529810309797806088) (lf 193520556769360) (lf 193520556769360)) (node (lf 14020088513050138345532) (lf 13154648132) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 126455045701766) (lf 7600869285471334072336) (lf 126455045701766) (lf 126455045701766)) (node (lf 128107132035269) (lf 1098994316682887176) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 6272631652368769122316) (lf 15503777959) (lf 15503777959)) (node (lf 3227941) (lf 11408900138) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 114360618450986) (lf 1597573)) (node (lf 15772000427) (lf 8855364976076177129488) (lf 15772000427) (lf 15772000427)) (node (lf 14027415693) (lf 950340894765252622) (lf 14027415693) (lf 14027415693)) (node (lf 136905372803273) (lf 846753699786522636) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1006739467) (lf 3195253) (lf 129754318340146) (lf 1006739467)) (node (lf 12148170899) (lf 1117015860944044060) (lf 12148170899) (lf 12148170899)) (node (lf 123709085524113) (lf 1062965521542905892) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856946257) (lf 936853185627815950) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114909770817679) (lf 139648916504604) (lf 114909770817679) (lf 114909770817679)) (node (lf 16711622837) (lf 9298086853637220974644) (lf 16711622837) (lf 16711622837)) (node (lf 1007709) (lf 130856850538606) (lf 1007709) (lf 1007709)) (node (lf 17114800375) (lf 765702107344224292) (lf 17114800375) (lf 17114800375))) (node (node (lf 1269907) (lf 1144030866671910996) (lf 1269907) (lf 1269907)) (node (lf 106115624304824) (lf 9371900865823608832078) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925351) (lf 936823494652854280) (lf 1925351) (lf 1925351)) (node (lf 140204310388927) (lf 846766893926055972) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 882806686598234160) (lf 1409392645)) (node (lf 59926672416805) (lf 9372062961325334003728) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062970472298791052) (lf 1098994317085540366) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16040943787) (lf 9002839847275296391180) (lf 16040943787) (lf 16040943787))) (node (node (lf 80999653353768227677749252) (lf 3506557) (lf 9003074058645175894072) (lf 80999653353768227677749252)) (node (lf 33538930286613) (lf 9371756731943835041836) (lf 33538930286613) (lf 33538930286613)) (node (lf 134704738771141) (lf 14161330214) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507057856721) (lf 1098966279941685268) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013707411) (lf 954862087988478004) (lf 12013707411) (lf 12013707411)) (node (lf 16845889715) (lf 9372080995515052818484) (lf 16845889715) (lf 16845889715)) (node (lf 1728715) (lf 1071984269629177960) (lf 1728715) (lf 1728715)) (node (lf 136905641107641) (lf 936842191719497770) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 15100813457) (lf 1144046257687216240) (lf 15100813457) (lf 15100813457)) (node (lf 117111478853765) (lf 9372081013107238862932) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 129751499767816) (lf 7315693637) (lf 7315693637)) (node (lf 3326217) (lf 9002857874867945439268) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7231862348606289805445) (lf 3359063) (lf 1044942872669356080) (lf 7231862348606289805445)) (node (lf 130304812884133) (lf 1008905279020367900) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781650092566125297806) (lf 1098994317488193556) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906726061) (lf 134149814779916) (lf 15906726061) (lf 15906726061))) (node (node (lf 5301739535) (lf 927848735286345744) (lf 130854501072956) (lf 5301739535)) (node (lf 99517816152213) (lf 8265096202707324796972) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777863) (lf 129757338239024) (lf 1777863) (lf 1777863)) (node (lf 68727329169461) (lf 93468420816916) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14295408773) (lf 927847087293972544) (lf 14295408773) (lf 14295408773)) (node (lf 68723839311901) (lf 9150539929242110165056) (lf 68723839311901) (lf 68723839311901)) (node (lf 16980386013) (lf 720652915320127496) (lf 16980386013) (lf 16980386013)) (node (lf 2072827) (lf 846777895753318456) (lf 2072827) (lf 2072827))) (node (node (lf 88255274414894044026257412) (lf 1143993478645252112) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259987013) (lf 1004393985495842824) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 8559955859918876213260) (lf 7449944167) (lf 7449944167)) (node (lf 3440925) (lf 8560136018197622521894) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1188989884648439812) (lf 3309923) (lf 16375513136) (lf 1188989884648439812)) (node (lf 7449403407) (lf 1080973869248479260) (lf 7449403407) (lf 7449403407)) (node (lf 15101206735) (lf 130856044986478) (lf 15101206735) (lf 15101206735)) (node (lf 8523735119) (lf 93468018163726) (lf 8523735119) (lf 8523735119))) (node (node (lf 44531361898509) (lf 105564055535644) (lf 130855843250256) (lf 44531361898509)) (node (lf 9002857884217955877012) (lf 7822284277342989189172) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120901717) (lf 14161477688) (lf 8120901717) (lf 8120901717)) (node (lf 139104664461493) (lf 9002839851673342902292) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14563844233) (lf 1080973874818842696) (lf 14563844233) (lf 14563844233)) (node (lf 1135012671898681516) (lf 9150539933640156676168) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1013431976714764448) (lf 828750301493657608) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 139105067180221) (lf 1071984265401319528) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12416508041) (lf 9150395787665754980368) (lf 12416508041) (lf 12416508041)) (node (lf 128107132035209) (lf 116009215295500) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751488355205487820872) (lf 6936714439023520940044) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3162411) (lf 97867943788586) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597575) (lf 3195197) (lf 129753781469226) (lf 1597575)) (node (lf 26941055131685) (lf 8855391997673941401616) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832771269) (lf 1004393985898496014) (lf 14832771269) (lf 14832771269)) (node (lf 9150666052579048063176) (lf 1062926485121531916) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476770955) (lf 3408249) (lf 9002857885863061717048) (lf 11476770955)) (node (lf 1482805) (lf 1135039055815114780) (lf 1482805) (lf 1482805)) (node (lf 696403) (lf 14161313828) (lf 696403) (lf 696403)) (node (lf 62129856716849) (lf 107761669537806) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 114909770817673) (lf 864785697394393132) (lf 114909770817673) (lf 114909770817673)) (node (lf 2039993) (lf 9150539922645040398388) (lf 2039993) (lf 2039993)) (node (lf 679963) (lf 1062972120760156228) (lf 679963) (lf 679963)) (node (lf 1144050661371822310) (lf 846766900637040676) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 10478020865789331144716) (lf 1117015863829921888) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 565315) (lf 9298239990318203011150) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 7231925392399170682888) (lf 1990891) (lf 1990891)) (node (lf 1148553160883421374) (lf 1098968476816900132) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 4630683653) (lf 3424585) (lf 1071957873766367280) (lf 4630683653)) (node (lf 33538124849165) (lf 900814488306286620) (lf 33538124849165) (lf 33538124849165)) (node (lf 61028331806735) (lf 950349691261059092) (lf 61028331806735) (lf 61028331806735)) (node (lf 1941613) (lf 8707709956493916209164) (lf 1941613) (lf 1941613))) (node (node (lf 9887652997285959254020) (lf 3408255) (lf 12752224316) (lf 9887652997285959254020)) (node (lf 64325255864341) (lf 8265006130714777223212) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406084) (lf 1004410480452206634) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507124957392) (lf 6567779561946705330196) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1220629) (lf 1080962877555081268) (lf 1220629) (lf 1220629)) (node (lf 855787295240175770) (lf 8855337980866691924032) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1663131) (lf 1071986468652433516) (lf 1663131) (lf 1663131)) (node (lf 9187586568371679461560) (lf 11409817642) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 303139) (lf 1144050657881211000) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 9298276029010826690656) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 6272532573176966791180) (lf 6778560549) (lf 6778560549)) (node (lf 3326221) (lf 114360215797796) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9597689991) (lf 3539287) (lf 1062963868517138480) (lf 9597689991)) (node (lf 1062952877763674276) (lf 1144013269854748700) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750412361) (lf 122606553661476) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980517101) (lf 765699907113009166) (lf 16980517101) (lf 16980517101))) (node (node (lf 647183) (lf 1080953530431176720) (lf 15839248492) (lf 647183)) (node (lf 103916265447573) (lf 9371900847131911159852) (lf 103916265447573) (lf 103916265447573)) (node (lf 2023635) (lf 950362887414054962) (lf 2023635) (lf 2023635)) (node (lf 136905641320661) (lf 882786895388868628) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1237139) (lf 954870336271843392) (lf 1237139) (lf 1237139)) (node (lf 68723570745373) (lf 9150593972437638709312) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843423) (lf 76974940848136) (lf 1843423) (lf 1843423)) (node (lf 2056435) (lf 104466222415932) (lf 2056435) (lf 2056435))) (node (node (lf 12148056197) (lf 7600833256674315042832) (lf 12148056197) (lf 12148056197)) (node (lf 44535120437257) (lf 950360685572194312) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 738678309214519308) (lf 16040927463) (lf 16040927463)) (node (lf 3359007) (lf 801734195516145706) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9731907719) (lf 3342697) (lf 101167015591986) (lf 9731907719)) (node (lf 7583703085) (lf 954876376337989660) (lf 7583703085) (lf 7583703085)) (node (lf 132505178595529) (lf 1728672) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192058063) (lf 1044913185855242254) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 26939175837705) (lf 113260637044764) (lf 130857453863016) (lf 26939175837705)) (node (lf 170432221610022) (lf 9298023803242437673012) (lf 170432221610022) (lf 170432221610022)) (node (lf 15101272277) (lf 950367286131720252) (lf 15101272277) (lf 15101272277)) (node (lf 9298276040563618513076) (lf 103364025614356) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14564139169) (lf 954876383787122766) (lf 14564139169) (lf 14564139169)) (node (lf 35738222010417) (lf 9298167929425630068808) (lf 35738222010417) (lf 35738222010417)) (node (lf 876645) (lf 765686706665242632) (lf 876645) (lf 876645)) (node (lf 1139548161054703836) (lf 15973220462) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 15637880997) (lf 7600923328666862616592) (lf 15637880997) (lf 15637880997)) (node (lf 8560262138234951729288) (lf 1004393985764278284) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282196226605860044872) (lf 91268860657676) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3457327) (lf 7231970447087142141994) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 90117) (lf 3162419) (lf 1044939578563952682) (lf 90117)) (node (lf 127554490237064) (lf 9298023783451228373008) (lf 127554490237064) (lf 127554490237064)) (node (lf 1925323) (lf 116011228561420) (lf 1925323) (lf 1925323)) (node (lf 136904835915977) (lf 7231889365801174908940) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9731907717) (lf 3342701) (lf 8560172053591711318066) (lf 9731907717)) (node (lf 62126769446957) (lf 1144027563506122780) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101206729) (lf 122606552743972) (lf 15101206729) (lf 15101206729)) (node (lf 1144046262788374758) (lf 8560090969007209201678) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10035389090457605750792) (lf 123158389325852) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8120705081) (lf 9150485879449511854132) (lf 8120705081) (lf 8120705081)) (node (lf 16711950553) (lf 1062972120223285308) (lf 16711950553) (lf 16711950553)) (node (lf 2023543) (lf 8707908119275567382548) (lf 2023543) (lf 2023543))) (node (node (lf 972878684649324680) (lf 1144027568137027662) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 175926222979120) (lf 9298276015816687157320) (lf 175926222979120) (lf 175926222979120)) (node (lf 942147) (lf 8560054936911655288840) (lf 942147) (lf 942147)) (node (lf 1139544861982818492) (lf 6789167521225479897124) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1597587) (lf 3375425) (lf 882803388063301680) (lf 1597587)) (node (lf 24741897609229) (lf 9150593946049359642640) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906611397) (lf 1004403881503293454) (lf 15906611397) (lf 15906611397)) (node (lf 7315742763) (lf 7231925394598193938444) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476885643) (lf 3539321) (lf 12752191544) (lf 11476885643)) (node (lf 33538661834789) (lf 7084360466799689891884) (lf 33538661834789) (lf 33538661834789)) (node (lf 1728659) (lf 950362886608748582) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510992464) (lf 129751902421006) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 936836693155233928) (lf 1135001675037114412) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12685041835) (lf 9298167918430513791028) (lf 12685041835) (lf 12685041835)) (node (lf 1810643) (lf 1071979320820219984) (lf 1810643) (lf 1810643)) (node (lf 13872496543863466033208) (lf 765703206855852070) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10478164998020038557708) (lf 1135030264486920288) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 11953940559313576148996) (lf 9298167936022699835476) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1597603) (lf 7231970428395444469768) (lf 1597603) (lf 1597603)) (node (lf 3293443) (lf 9002812838871671652388) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221568645) (lf 3539279) (lf 1044938474622779440) (lf 13221568645)) (node (lf 103915460059301) (lf 1116987273641295900) (lf 103915460059301) (lf 103915460059301)) (node (lf 12322920480632667160590) (lf 950362885400789012) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 13429734148749317144620) (lf 8707745985290935238668) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 95117487743109) (lf 89619861569552) (lf 8560226102284798001212) (lf 95117487743109)) (node (lf 93091568025198314593337364) (lf 8265042159511796252716) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 729159) (lf 122608163455024) (lf 729159) (lf 729159)) (node (lf 16443662515) (lf 90169885884436) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801187861) (lf 1135006073083625524) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004372394033306) (lf 8265069192104676802624) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 8389402717) (lf 1099009165123027054) (lf 8389402717) (lf 8389402717)) (node (lf 8389615731) (lf 129753110380592) (lf 8389615731) (lf 8389615731))) (node (node (lf 1400995) (lf 900799095143366672) (lf 1400995) (lf 1400995)) (node (lf 15503794375) (lf 9372081028500401651824) (lf 15503794375) (lf 15503794375)) (node (lf 16443613413) (lf 78074720927756) (lf 16443613413) (lf 16443613413)) (node (lf 3391763) (lf 134151425392676) (lf 3391763) (lf 3391763)))) (node (node (node (lf 13355835527) (lf 3408225) (lf 1071984262045827120) (lf 13355835527)) (node (lf 3288686631) (lf 1080969471201902620) (lf 3288686631) (lf 3288686631)) (node (lf 62127843434513) (lf 116010423418930) (lf 62127843434513) (lf 62127843434513)) (node (lf 15906676909) (lf 1071944681774759950) (lf 15906676909) (lf 15906676909))) (node (node (lf 927820697673220230) (lf 1144021517400522768) (lf 130855037943876) (lf 927820697673220230)) (node (lf 134702859460773) (lf 9150666019036560490540) (lf 134702859460773) (lf 134702859460773)) (node (lf 2023623) (lf 14966734898) (lf 2023623) (lf 2023623)) (node (lf 139104933028069) (lf 9932505108) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10805764233) (lf 1116998271643877440) (lf 10805764233) (lf 10805764233)) (node (lf 16980123837) (lf 9372026958916594040896) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401323098192) (lf 78074452492296) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 14020088513050675347548) (lf 12617777212) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1368103) (lf 9371720687753653223440) (lf 1368103) (lf 1368103)) (node (lf 99135754491495030974873608) (lf 1062972116733624328) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16040911047) (lf 1062937482385784844) (lf 16040911047) (lf 16040911047)) (node (lf 3522847) (lf 1062942977795948586) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138821) (lf 3326259) (lf 8707746001783609655338) (lf 1138821)) (node (lf 1400875) (lf 9298059812248247402512) (lf 1400875) (lf 1400875)) (node (lf 15772246155) (lf 1098994316951322636) (lf 15772246155) (lf 15772246155)) (node (lf 16175145189) (lf 93467883945996) (lf 16175145189) (lf 16175145189))) (node (node (lf 13490069641) (lf 3457393) (lf 127555295051826) (lf 13490069641)) (node (lf 1466419) (lf 1135023662652096540) (lf 1466419) (lf 1466419)) (node (lf 15101206673) (lf 116011228758052) (lf 15101206673) (lf 15101206673)) (node (lf 1144045712696983758) (lf 7674692289463813898254) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 114908697059469) (lf 136352529055772) (lf 114908697059469) (lf 114908697059469)) (node (lf 12953526453) (lf 8265069185507607035956) (lf 12953526453) (lf 12953526453)) (node (lf 2040025) (lf 14161510460) (lf 2040025) (lf 2040025)) (node (lf 8523800679) (lf 129752305074196) (lf 8523800679) (lf 8523800679))) (node (node (lf 237595) (lf 1117009268907638868) (lf 237595) (lf 237595)) (node (lf 106115691389089) (lf 8855392031758801862734) (lf 106115691389089) (lf 106115691389089)) (node (lf 1990885) (lf 846751500763267080) (lf 1990885) (lf 1990885)) (node (lf 210015244730478) (lf 93469494558756) (lf 210015244730478) (lf 210015244730478)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 11945787440) (lf 1409359877)) (node (lf 59926403964941) (lf 9298239956233342550032) (lf 59926403964941) (lf 59926403964941)) (node (lf 1062970472298791108) (lf 1062965520066510862) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 15906726059) (lf 97865930522636) (lf 15906726059) (lf 15906726059))) (node (node (lf 15944059559947) (lf 3391869) (lf 8781587028970692018232) (lf 15944059559947)) (node (lf 64324987412517) (lf 8855247897879028072492) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762089264516544363790356) (lf 1062965521677123622) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107241) (lf 765699907515662356) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10109185075051814354963) (lf 878307492533633076) (lf 10109185075051814354963) (lf 10109185075051814354963)) (node (lf 16845873323) (lf 9372026952319524274228) (lf 16845873323) (lf 16845873323)) (node (lf 1827019) (lf 1062977069569114216) (lf 1827019) (lf 1827019)) (node (lf 136905775554793) (lf 828755800662409258) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 2342926) (lf 1117024662070427760) (lf 2342926) (lf 2342926)) (node (lf 15369576645) (lf 9372026969911710318676) (lf 15369576645) (lf 15369576645)) (node (lf 7047258181) (lf 12751798280) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 9002839860469435924516) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074183301) (lf 3424597) (lf 12616958000) (lf 11074183301)) (node (lf 130304812884139) (lf 900818886352863260) (lf 130304812884139) (lf 130304812884139)) (node (lf 131405532684431) (lf 1062965520469164052) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057873069) (lf 9003074034455920082956) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 774698310208405636) (lf 864770297789153296) (lf 127555966140476) (lf 774698310208405636)) (node (lf 134702591025331) (lf 9150512896649229615148) (lf 134702591025331) (lf 134702591025331)) (node (lf 1540295949653000262) (lf 127557509644336) (lf 1540295949653000262) (lf 1540295949653000262)) (node (lf 68727597867093) (lf 7231889370199221420052) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14295408787) (lf 900825489529700416) (lf 14295408787) (lf 14295408787)) (node (lf 68723839311925) (lf 9371873836529263165504) (lf 68723839311925) (lf 68723839311925)) (node (lf 8389369885) (lf 16376389748) (lf 8389369885) (lf 8389369885)) (node (lf 17114833147) (lf 936846589766008882) (lf 17114833147) (lf 17114833147))) (node (node (lf 10773348927599370608674) (lf 1080943082922541072) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8486430125394151096454) (lf 1004384089891045384) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547813) (lf 6789068428839538032652) (lf 16443547813) (lf 16443547813)) (node (lf 3326229) (lf 11140464678) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1122313) (lf 3514795) (lf 1099008059235991600) (lf 1122313)) (node (lf 7449485351) (lf 927851479636181020) (lf 7449485351) (lf 7449485351)) (node (lf 62128917192721) (lf 116011631378500) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826572574799) (lf 91268994875406) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1187857) (lf 107213926793244) (lf 127557308317776) (lf 1187857)) (node (lf 9002857885867424759972) (lf 9372080991117006307372) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 1062965522885083192) (lf 1777753) (lf 1777753)) (node (lf 136905641205941) (lf 9002812830075578630164) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12416458901) (lf 1144019869408149568) (lf 12416458901) (lf 12416458901)) (node (lf 106115557138605) (lf 9298086864632337252424) (lf 106115557138605) (lf 106115557138605)) (node (lf 123709622460577) (lf 81372987424776) (lf 123709622460577) (lf 123709622460577)) (node (lf 14020088509751603462204) (lf 1062963872007028816) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 12416508069) (lf 7822230214356251344912) (lf 12416508069) (lf 12416508069)) (node (lf 114912455598217) (lf 14161084424) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266164902) (lf 738667307924226060) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260709) (lf 7231925411090868355114) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 8707908131370195288106) (lf 1138823)) (node (lf 15771984011) (lf 9150512881256066826256) (lf 15771984011) (lf 15771984011)) (node (lf 15906463941) (lf 122606285078542) (lf 15906463941) (lf 15906463941)) (node (lf 16712081641) (lf 882782497342357516) (lf 16712081641) (lf 16712081641))) (node (node (lf 2885787659) (lf 3342709) (lf 130853829984306) (lf 2885787659)) (node (lf 16308936883) (lf 1135030259721961500) (lf 16308936883) (lf 16308936883)) (node (lf 132505178546321) (lf 1062972118612672548) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856946225) (lf 1044939576684904462) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 88520417976457) (lf 139651063988252) (lf 88520417976457) (lf 88520417976457)) (node (lf 1581241) (lf 9371873829932193398836) (lf 1581241) (lf 1581241)) (node (lf 761883) (lf 1728702) (lf 761883) (lf 761883)) (node (lf 16712130791) (lf 90170691289124) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269899) (lf 1080987063388209187) (lf 1269899) (lf 1269899)) (node (lf 869299194305118368) (lf 9298167932724164952142) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990887) (lf 1044909887320358920) (lf 1990887) (lf 1990887)) (node (lf 1148555360443678942) (lf 936838887815643172) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 2483134469) (lf 3260741) (lf 936849882931986480) (lf 2483134469)) (node (lf 33538393350157) (lf 9372080975723843518480) (lf 33538393350157) (lf 33538393350157)) (node (lf 1062970471896088716) (lf 14161133582) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16846250155) (lf 101164465455116) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887580933094851559428) (lf 3539325) (lf 129754720993336) (lf 9887580933094851559428)) (node (lf 64325524332597) (lf 7379562415175108132908) (lf 64325524332597) (lf 64325524332597)) (node (lf 134704738771093) (lf 14966636582) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507124990184) (lf 10738630676) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10403111059) (lf 954870335466537012) (lf 10403111059) (lf 10403111059)) (node (lf 12819194011) (lf 7600959383852160712768) (lf 12819194011) (lf 12819194011)) (node (lf 2056403) (lf 1099005866588143720) (lf 2056403) (lf 2056403)) (node (lf 1121531563521933528) (lf 1044928582776586282) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15101075617) (lf 1144046259834699888) (lf 15101075617) (lf 15101075617)) (node (lf 15369674949) (lf 9150666047623862812768) (lf 15369674949) (lf 15369674949)) (node (lf 7315693605) (lf 130851011411976) (lf 7315693605) (lf 7315693605)) (node (lf 3195149) (lf 103365099356196) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1105927) (lf 3408215) (lf 1062957271447273520) (lf 1105927)) (node (lf 130303739076749) (lf 1080962874132037660) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125265038) (lf 14161182740) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091621) (lf 6936642382528994508814) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5301739535) (lf 954852740864573456) (lf 134153036005436) (lf 5301739535)) (node (lf 134702322573477) (lf 8855392013067104190508) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023641) (lf 134154579509296) (lf 2023641) (lf 2023641)) (node (lf 112434528969722038816768052) (lf 801722100888240148) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14295670933) (lf 927847081589628992) (lf 14295670933) (lf 14295670933)) (node (lf 33538661785629) (lf 9298113881832055013440) (lf 33538661785629) (lf 33538661785629)) (node (lf 1810645) (lf 630578717843881992) (lf 1810645) (lf 1810645)) (node (lf 17114816755) (lf 104465953980472) (lf 17114816755) (lf 17114816755))) (node (node (lf 12148121765) (lf 6641602564839673528336) (lf 12148121765) (lf 12148121765)) (node (lf 40136939708425) (lf 1004396184519131144) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 8707529812508821061644) (lf 7047274567) (lf 7047274567)) (node (lf 3473693) (lf 103365233573926) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1188989885118226438) (lf 3211625) (lf 6936804531906789441586) (lf 1188989885118226438)) (node (lf 1360147563826954254) (lf 1117002666804314140) (lf 1360147563826954254) (lf 1360147563826954254)) (node (lf 16174948559) (lf 134154579869812) (lf 16174948559) (lf 16174948559)) (node (lf 140203907735787) (lf 846754799298150414) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 26939175854089) (lf 107215269134364) (lf 134154378182736) (lf 26939175854089)) (node (lf 9002857885867424645268) (lf 8265006135112823734324) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288969) (lf 14966784056) (lf 6510288969) (lf 6510288969)) (node (lf 139104664330421) (lf 101165002326036) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14564139157) (lf 1117002671837872200) (lf 14564139157) (lf 14564139157)) (node (lf 17114341567) (lf 9298113886230101524552) (lf 17114341567) (lf 17114341567)) (node (lf 1013431976714698912) (lf 846764700003172360) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 139104664527037) (lf 15570567272) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15637880999) (lf 9297969740255699828752) (lf 15637880999) (lf 15637880999)) (node (lf 8560262142083443769540) (lf 122606285062156) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282196226605860044900) (lf 8707601870102859120652) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3244331) (lf 6936804527508742930474) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204363) (lf 3244349) (lf 130853293113386) (lf 1204363)) (node (lf 33538393350187) (lf 9150539902853831098384) (lf 33538393350187) (lf 33538393350187)) (node (lf 15906513093) (lf 1004396184921784334) (lf 15906513093) (lf 15906513093)) (node (lf 1925227) (lf 1071933684510490636) (lf 1925227) (lf 1925227))) (node (node (lf 13624254603) (lf 3424633) (lf 103366441533496) (lf 13624254603)) (node (lf 33538930286643) (lf 1144046255204073500) (lf 33538930286643) (lf 33538930286643)) (node (lf 679955) (lf 14966620196) (lf 679955) (lf 679955)) (node (lf 62129722695761) (lf 8560226076996030562318) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 720655664502898824) (lf 878307491996762156) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12819341491) (lf 9298113875234985246772) (lf 12819341491) (lf 12819341491)) (node (lf 1007691) (lf 14161576004) (lf 1007691) (lf 1007691)) (node (lf 2039929) (lf 936838893184614436) (lf 2039929) (lf 2039929))) (node (node (lf 10478164980977407000588) (lf 1117015865977405536) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1614019) (lf 9298276019115222040654) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 8560090965708674318344) (lf 1925315) (lf 1925315)) (node (lf 9408965512754617893054) (lf 11006246948) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630814725) (lf 3359055) (lf 1098979471933243440) (lf 4630814725)) (node (lf 59927477723173) (lf 927836086473162780) (lf 59927477723173) (lf 59927477723173)) (node (lf 12322920481182758551622) (lf 950350790772703252) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 68727060930667) (lf 8781496932788888633356) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9887652997286160605188) (lf 3441023) (lf 7674728343549600366652) (lf 9887652997286160605188)) (node (lf 33538661720085) (lf 8855301941074556616748) (lf 33538661720085) (lf 33538661720085)) (node (lf 8117540287063797563540) (lf 1071979318270083114) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132506990739664) (lf 6789140490831622602772) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 29139004465171) (lf 1116991671687872547) (lf 29139004465171) (lf 29139004465171)) (node (lf 1126004373065187498) (lf 9150485886046581620800) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 2056347) (lf 1099008065611399276) (lf 2056347) (lf 2056347)) (node (lf 1121531562716496056) (lf 103364830920752) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 352291) (lf 1144052856904466556) (lf 352291) (lf 352291)) (node (lf 5302198343) (lf 9372063005305799114848) (lf 5302198343) (lf 5302198343)) (node (lf 15906709733) (lf 639588116121894924) (lf 15906709733) (lf 15906709733)) (node (lf 3375377) (lf 127554355527716) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 1071971067906097200) (lf 11208302727)) (node (lf 1062944631225090188) (lf 900825483422728220) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843434569) (lf 122606687879206) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091565) (lf 87970460073998) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 113809185431691) (lf 1080971122617221136) (lf 15973466222) (lf 113809185431691)) (node (lf 134702859493557) (lf 8855446056262632734764) (lf 134702859493557) (lf 134702859493557)) (node (lf 1728663) (lf 116011228872754) (lf 1728663) (lf 1728663)) (node (lf 136905641320629) (lf 936830091722620948) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1237127) (lf 1008911880586788928) (lf 1237127) (lf 1237127)) (node (lf 11658630518499183001628) (lf 9298167925027583557696) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 1827023) (lf 720654014831771656) (lf 1827023) (lf 1827023)) (node (lf 2056427) (lf 882808891795603516) (lf 2056427) (lf 2056427))) (node (node (lf 15369412773) (lf 7822194185559232315408) (lf 15369412773) (lf 15369412773)) (node (lf 57729259970569) (lf 950362884595482632) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 765699906978791436) (lf 16577798375) (lf 16577798375)) (node (lf 3408159) (lf 828755793683021866) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1122439) (lf 3178861) (lf 9002857882564526833714) (lf 1122439)) (node (lf 4362477585) (lf 1008919572671741980) (lf 4362477585) (lf 4362477585)) (node (lf 114912858284177) (lf 1826976) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203907735759) (lf 1062927584633159694) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 44531361882121) (lf 113262784528412) (lf 134155988795496) (lf 44531361882121)) (node (lf 170432221560870) (lf 9371810779537410097204) (lf 170432221560870) (lf 170432221560870)) (node (lf 14564368585) (lf 950373883201585212) (lf 14564368585) (lf 14564368585)) (node (lf 9298276040563618382004) (lf 12751896596) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14564139145) (lf 1008919579315667022) (lf 14564139145) (lf 14564139145)) (node (lf 1441187618913452080) (lf 9371954905720602493000) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 942181) (lf 6567806576947399835656) (lf 942181) (lf 942181)) (node (lf 1139548161054703804) (lf 16375873652) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 15637717129) (lf 7822284257551779889168) (lf 15637717129) (lf 15637717129)) (node (lf 8560262142083443769480) (lf 116007872364556) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282196226605860028488) (lf 765688905688498188) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3211569) (lf 8560136020396645777450) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 90119) (lf 3227955) (lf 12752076842) (lf 90119)) (node (lf 1044936279761125512) (lf 9371810759746200797200) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1663115) (lf 122608298328076) (lf 1663115) (lf 1663115)) (node (lf 16712016103) (lf 8707628891700623392780) (lf 16712016103) (lf 16712016103))) (node (node (lf 1122437) (lf 3285391) (lf 8707746006181656166450) (lf 1122437)) (node (lf 62125695672337) (lf 1008922871206674460) (lf 62125695672337) (lf 62125695672337)) (node (lf 16174948553) (lf 950360687451242532) (lf 16174948553) (lf 16174948553)) (node (lf 1080995317913796814) (lf 8707664921597154050062) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10035389090457605734408) (lf 131952334995484) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 66524816023605) (lf 9298059832039456702516) (lf 66524816023605) (lf 66524816023605)) (node (lf 1843417) (lf 1071972722408276028) (lf 1843417) (lf 1843417)) (node (lf 8523817079) (lf 9003056024455457079316) (lf 8523817079) (lf 8523817079))) (node (node (lf 972878685320429704) (lf 1008922875703066708) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1441187618913452080) (lf 9372062992111659581512) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 106994141370981130044981282) (lf 8707628889501600137224) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2089087) (lf 6936741473815424745508) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 1044932977064558640) (lf 7158066364012550996100)) (node (lf 59926403964965) (lf 9298167898639304491024) (lf 59926403964965) (lf 59926403964965)) (node (lf 14832672909) (lf 950362884998135822) (lf 14832672909) (lf 14832672909)) (node (lf 16040960235) (lf 8560090967907697573900) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 3187075) (lf 107764488110136) (lf 13624500363)) (node (lf 33538661834773) (lf 7600869300864496861228) (lf 33538661834773) (lf 33538661834773)) (node (lf 1744981) (lf 116011228774438) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510795824) (lf 130851414065166) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 936836693155217544) (lf 1135014320024813612) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12685041819) (lf 9371954894725486215220) (lf 12685041819) (lf 12685041819)) (node (lf 1810635) (lf 1098994321514725456) (lf 1810635) (lf 1810635)) (node (lf 113643491687329514818043960) (lf 11141382182) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 19193348110) (lf 1144037459110920227) (lf 19193348110) (lf 19193348110)) (node (lf 97926681115941660810297348) (lf 9371954912317672259668) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 7674692286165279014920) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 97867541135396) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 3293521) (lf 1062952873400696880) (lf 10000375941)) (node (lf 95119232770189) (lf 1135001672419213340) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967755) (lf 116011228626964) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429788193594314358828) (lf 107761535320076) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9731940485) (lf 107212047613968) (lf 8781587031169715273788) (lf 9731940485)) (node (lf 93091568025198314593222676) (lf 9150485875051465343020) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 974937) (lf 14966833200) (lf 974937) (lf 974937)) (node (lf 16577880243) (lf 91269397528596) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182836931262867980292) (lf 1135014320561684532) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1548349) (lf 8855365002464456196160) (lf 1548349) (lf 1548349)) (node (lf 6510321693) (lf 15973638254) (lf 6510321693) (lf 6510321693)) (node (lf 8389615723) (lf 130852622024752) (lf 8389615723) (lf 8389615723))) (node (node (lf 1466531) (lf 927820693310242832) (lf 1466531) (lf 1466531)) (node (lf 13490512007) (lf 9372081032898448162936) (lf 13490512007) (lf 13490512007)) (node (lf 15906676933) (lf 6272559594774731063308) (lf 15906676933) (lf 15906676933)) (node (lf 3178773) (lf 8707628905994274553894) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208417415) (lf 3440993) (lf 1099005860212703280) (lf 11208417415)) (node (lf 3288686607) (lf 1116998268757737500) (lf 3288686607) (lf 3288686607)) (node (lf 62128917192777) (lf 122607895838776) (lf 62128917192777) (lf 62128917192777)) (node (lf 16980484269) (lf 10738581518) (lf 16980484269) (lf 16980484269))) (node (node (lf 113259362508938) (lf 94560953065500) (lf 8707908152260916215888) (lf 113259362508938)) (node (lf 134702859460757) (lf 9298239971626505338924) (lf 134702859460757) (lf 134702859460757)) (node (lf 1630359) (lf 950362887816708152) (lf 1630359) (lf 1630359)) (node (lf 139104933028053) (lf 6789203541226405904404) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12416458903) (lf 1116999922857476160) (lf 12416458903) (lf 12416458903)) (node (lf 12685058221) (lf 9298276011418640646208) (lf 12685058221) (lf 12685058221)) (node (lf 193520556802136) (lf 6272559592575707807752) (lf 193520556802136) (lf 193520556802136)) (node (lf 14020088513050675347516) (lf 1556640) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 843815) (lf 7084360451406527102992) (lf 843815) (lf 843815)) (node (lf 99135754527527676485877768) (lf 1071972718918615048) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911015) (lf 1098966279404814348) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 1071950177184907306) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 107763548586026) (lf 1204357)) (node (lf 10994736873683535806474) (lf 9371846788543219826704) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14027415749) (lf 14161117196) (lf 14027415749) (lf 14027415749)) (node (lf 16712016101) (lf 801717702841729036) (lf 16712016101) (lf 16712016101))) (node (node (lf 1646729) (lf 3482023) (lf 8781713126461723738162) (lf 1646729)) (node (lf 7717953587) (lf 1144030862041055260) (lf 7717953587) (lf 7717953587)) (node (lf 16174948497) (lf 950373881590972452) (lf 16174948497) (lf 16174948497)) (node (lf 1974385) (lf 8560136005003482988558) (lf 1974385) (lf 1974385))) (node (node (lf 88520417992841) (lf 138549404860444) (lf 88520417992841) (lf 88520417992841)) (node (lf 1515701) (lf 8855364995867386429492) (lf 1515701) (lf 1515701)) (node (lf 761939) (lf 14966816828) (lf 761939) (lf 761939)) (node (lf 1040503) (lf 130851816718356) (lf 1040503) (lf 1040503))) (node (node (lf 221203) (lf 1135023667417153620) (lf 221203) (lf 221203)) (node (lf 106115557171361) (lf 9150539936938691559502) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876163) (lf 104462731837448) (lf 1876163) (lf 1876163)) (node (lf 210015244697710) (lf 801730896981262372) (lf 210015244697710) (lf 210015244697710)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 846777889042399280) (lf 2483101701)) (node (lf 33538393350181) (lf 9372026932528314974224) (lf 33538393350181) (lf 33538393350181)) (node (lf 990906280788394124) (lf 1071972719321268238) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16846282987) (lf 6936804511016068513804) (lf 16846282987) (lf 16846282987))) (node (node (lf 15944059559941) (lf 3416479) (lf 8707908139066776682552) (lf 15944059559941)) (node (lf 64324987412501) (lf 9150395803058917769260) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632852) (lf 1071972720931880998) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107217) (lf 801728704534691860) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10134659219) (lf 900827139937992756) (lf 10134659219) (lf 10134659219)) (node (lf 12819259563) (lf 9298276004821570879540) (lf 12819259563) (lf 12819259563)) (node (lf 2056415) (lf 1062977070374420584) (lf 2056415) (lf 2056415)) (node (lf 136905641238745) (lf 846770199171924010) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 19193348110) (lf 1135039058432458864) (lf 19193348110) (lf 19193348110)) (node (lf 13490495621) (lf 9298276022413756923988) (lf 13490495621) (lf 13490495621)) (node (lf 7047258149) (lf 107761266884616) (lf 7047258149) (lf 7047258149)) (node (lf 3227913) (lf 101166076067876) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221666949) (lf 3490133) (lf 1556528) (lf 13221666949)) (node (lf 130303739125901) (lf 927840484519739420) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092566125297862) (lf 1062972117538930708) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980484331) (lf 129751768203276) (lf 16980484331) (lf 16980484331))) (node (node (lf 1171471) (lf 878307490117713936) (lf 9003074060844199149628) (lf 1171471)) (node (lf 103915996995749) (lf 9298086849239174463532) (lf 103915996995749) (lf 103915996995749)) (node (lf 1777875) (lf 127558314950704) (lf 1777875) (lf 1777875)) (node (lf 68727597867061) (lf 8560054943508725055508) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 117110136283283) (lf 900827140743299136) (lf 117110136283283) (lf 117110136283283)) (node (lf 35738221912093) (lf 8265096213702441074752) (lf 35738221912093) (lf 35738221912093)) (node (lf 15101305045) (lf 5239505895649074839560) (lf 15101305045) (lf 15101305045)) (node (lf 16980599027) (lf 1098976176351641650) (lf 16980599027) (lf 16980599027))) (node (node (lf 10773348923200854310916) (lf 1116971880478375952) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1646665) (lf 122606285029384) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 6936642381429482881036) (lf 15369543845) (lf 15369543845)) (node (lf 3375389) (lf 97867675353126) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1188959098322862084) (lf 3539297) (lf 15838576688) (lf 1188959098322862084)) (node (lf 7449485327) (lf 954873077803057180) (lf 7449485327) (lf 7449485327)) (node (lf 12396716465226540187664) (lf 129756533358700) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8523751535) (lf 765690005200125966) (lf 8523751535) (lf 8523751535))) (node (node (lf 9346855575561) (lf 98966985670684) (lf 8781713142954398154832) (lf 9346855575561)) (node (lf 9002857885867424759956) (lf 7379562419573154644020) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288981) (lf 1071972722139840568) (lf 6510288981) (lf 6510288981)) (node (lf 136905641074869) (lf 97866467393556) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14563942549) (lf 1144021520621748288) (lf 14563942549) (lf 14563942549)) (node (lf 139101174472877) (lf 9371873840927309676616) (lf 139101174472877) (lf 139101174472877)) (node (lf 1013431976714764496) (lf 765699906710355976) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 139105067245805) (lf 13959954512) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 11208532105) (lf 8264952072126085890064) (lf 11208532105) (lf 11208532105)) (node (lf 128107668906181) (lf 950337596096102412) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 6567779557548658819084) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 8560090984400371990570) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3178809) (lf 127554758180906) (lf 1204359)) (node (lf 1053936882281627786) (lf 9298086833846011674640) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13624713357) (lf 950349690858405902) (lf 13624713357) (lf 13624713357)) (node (lf 16175145161) (lf 936825693676109836) (lf 16175145161) (lf 16175145161))) (node (node (lf 9597722763) (lf 3252619) (lf 134152364916786) (lf 9597722763)) (node (lf 16308920467) (lf 1144037459110920220) (lf 16308920467) (lf 16308920467)) (node (lf 132506252353681) (lf 1071972720797663268) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856913489) (lf 1071961174449176590) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 114908697043081) (lf 810742501865848876) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711688377) (lf 8265096207105371308084) (lf 16711688377) (lf 16711688377)) (node (lf 680011) (lf 1827006) (lf 680011) (lf 680011)) (node (lf 17114783987) (lf 801730904363253796) (lf 17114783987) (lf 17114783987))) (node (node (lf 33537050976269) (lf 1080987066810892384) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115624272032) (lf 9371954909019137376334) (lf 106115624272032) (lf 106115624272032)) (node (lf 1892547) (lf 1062924286098276360) (lf 1892547) (lf 1892547)) (node (lf 1148555360443547838) (lf 1062939679261065252) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 1044936275599491120) (lf 4630618117)) (node (lf 59927477755949) (lf 810742494416699420) (lf 59927477755949) (lf 59927477755949)) (node (lf 1062970472298741900) (lf 14966439950) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 15772246187) (lf 7231970430594467725324) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887652990688889487364) (lf 3359103) (lf 130854232637496) (lf 9887652990688889487364)) (node (lf 31339638464533) (lf 7600923344060025405484) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206549) (lf 122606955397162) (lf 134705007206549) (lf 134705007206549)) (node (lf 1085498367919587536) (lf 6272631656766815633428) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013723795) (lf 1008905283517022260) (lf 12013723795) (lf 12013723795)) (node (lf 16845889707) (lf 7822320312737077985344) (lf 16845889707) (lf 16845889707)) (node (lf 1728667) (lf 15570985064) (lf 1728667) (lf 1728667)) (node (lf 1121531563521933496) (lf 1062942981286101034) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 123708011454609) (lf 1135043456478969976) (lf 123708011454609) (lf 123708011454609)) (node (lf 14295801989) (lf 9298240000213807661152) (lf 14295801989) (lf 14295801989)) (node (lf 7852564549) (lf 134149546344456) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 12752027684) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1006706695) (lf 3424599) (lf 13153894448) (lf 1006706695)) (node (lf 130304812884109) (lf 1116991671687872540) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781650092016033906830) (lf 14966489108) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177957) (lf 855765302590472206) (lf 16175177957) (lf 16175177957))) (node (node (lf 122887) (lf 954870333050617872) (lf 13154893892) (lf 122887)) (node (lf 134702322573461) (lf 9150539918246993887276) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777815) (lf 1728560) (lf 1777815) (lf 1777815)) (node (lf 112434676543674628493180980) (lf 828743699055116308) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 117110136283269) (lf 927848738507571264) (lf 117110136283269) (lf 117110136283269)) (node (lf 68723570810925) (lf 9371900858127027437632) (lf 68723570810925) (lf 68723570810925)) (node (lf 16980353237) (lf 6567671468958578475016) (lf 16980353237) (lf 16980353237)) (node (lf 17114816747) (lf 936849888300892216) (lf 17114816747) (lf 17114816747))) (node (node (lf 11611185285) (lf 7084324422609508073488) (lf 11611185285) (lf 11611185285)) (node (lf 57729796874311) (lf 122604673695752) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 9002677717688710758412) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 114360350015526) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1188989885118226436) (lf 3228009) (lf 8707691962986127622194) (lf 1188989885118226436)) (node (lf 4362477613) (lf 1135017065582231580) (lf 4362477613) (lf 4362477613)) (node (lf 14027448465) (lf 134155385176180) (lf 14027448465) (lf 14027448465)) (node (lf 132507192090831) (lf 104463134490638) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 44531361898505) (lf 109962102112284) (lf 8781713156148537688168) (lf 44531361898505)) (node (lf 3825623079) (lf 8855301945472603127860) (lf 3825623079) (lf 3825623079)) (node (lf 8120967257) (lf 104466221785148) (lf 8120967257) (lf 8120967257)) (node (lf 134705544077493) (lf 8707709960891962720276) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12416458889) (lf 1135017070347386952) (lf 12416458889) (lf 12416458889)) (node (lf 17047224511) (lf 9371900862525073948744) (lf 17047224511) (lf 17047224511)) (node (lf 1013431976446263456) (lf 1062937482117349384) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 139104664395965) (lf 1071986464424575084) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15637733513) (lf 9371756716550672252944) (lf 15637733513) (lf 15637733513)) (node (lf 7969930299079227113608) (lf 950349690724188172) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282160193960349040712) (lf 9002749775282748817420) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3260715) (lf 8707691958588081111082) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1335435) (lf 3277117) (lf 134151828045866) (lf 1335435)) (node (lf 26941055131661) (lf 9298113855443775946768) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027366541) (lf 950357387439915022) (lf 14027366541) (lf 14027366541)) (node (lf 7449976939) (lf 1098955282677366796) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403045515) (lf 3449251) (lf 882809992917844024) (lf 10403045515)) (node (lf 31339638579237) (lf 1135043453861691420) (lf 31339638579237) (lf 31339638579237)) (node (lf 1745107) (lf 1004396186532397094) (lf 1745107) (lf 1745107)) (node (lf 62129722695729) (lf 8781587005880947834894) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7674566190327676371080) (lf 900827139401121836) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12819341483) (lf 9371900851529957670964) (lf 12819341483) (lf 12819341483)) (node (lf 614427) (lf 14966882372) (lf 614427) (lf 614427)) (node (lf 66528306077753) (lf 1062939682751217700) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10478164998020038606868) (lf 1135030259721961507) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1630403) (lf 9372081009808703979598) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 8707664918298619166728) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 6789203550022498926628) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3440975) (lf 12348489776) (lf 9463472261)) (node (lf 59926403915789) (lf 954857684640038940) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322785372643846045710) (lf 116008409235476) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 68727060930661) (lf 9002857861673805905932) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 95117487743115) (lf 3473791) (lf 8560172059089269456956) (lf 95117487743115)) (node (lf 64325524299813) (lf 9150449846254446313516) (lf 64325524299813) (lf 64325524299813)) (node (lf 9003002018649834406036) (lf 14161362986) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852679219) (lf 6936714443421567451156) (lf 7852679219) (lf 7852679219))) (node (node (lf 46731190509587) (lf 1116991674574110772) (lf 46731190509587) (lf 46731190509587)) (node (lf 1126004373065187482) (lf 9298059838636526469184) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 9224371956932425629850) (lf 1099008066416705644) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1121530463204868280) (lf 12751994928) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 417827) (lf 774698303697944592) (lf 417827) (lf 417827)) (node (lf 6912811079) (lf 9372081019704308629600) (lf 6912811079) (lf 6912811079)) (node (lf 16443580645) (lf 6936615359831718608908) (lf 16443580645) (lf 16443580645)) (node (lf 3408145) (lf 9003074047650059616292) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 1098992666072973360) (lf 13355786375)) (node (lf 1062952877763674252) (lf 927847081589604380) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535523123217) (lf 122606956314666) (lf 44535523123217) (lf 44535523123217)) (node (lf 16175177901) (lf 846764700405825550) (lf 16175177901) (lf 16175177901))) (node (node (lf 113809185431687) (lf 1116999919636250640) (lf 16376119412) (lf 113809185431687)) (node (lf 101716973625493) (lf 9150593961442522431532) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827015) (lf 1062965522482430002) (lf 1827015) (lf 1827015)) (node (lf 139104664576213) (lf 1044916484390125588) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10805764245) (lf 1008913531800387648) (lf 10805764245) (lf 10805764245)) (node (lf 11658900734476825231388) (lf 9371954901322555981888) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 2089183) (lf 639585917098639368) (lf 2089183) (lf 2089183)) (node (lf 2072701) (lf 936852087324147772) (lf 2072701) (lf 2072701))) (node (node (lf 99517413499013) (lf 8855211853688846254096) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874249) (lf 950373879711924232) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 87970325856268) (lf 15638257863) (lf 15638257863)) (node (lf 3440927) (lf 846770192460939306) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13490004103) (lf 3195245) (lf 103366038880306) (lf 13490004103)) (node (lf 7583834161) (lf 1080977167783411740) (lf 7583834161) (lf 7583834161)) (node (lf 132506252353743) (lf 950350791846445092) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773485263) (lf 1071934784022118414) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 44533509398541) (lf 116559171977244) (lf 130857722298476) (lf 44533509398541)) (node (lf 1515577) (lf 7822320306140008218676) (lf 1515577) (lf 1515577)) (node (lf 16711885013) (lf 1044938474622967868) (lf 16711885013) (lf 16711885013)) (node (lf 9150688575524852891828) (lf 8707745989688981749780) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 828750302433935496) (lf 1080977173353726030) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1441187618913452080) (lf 9150666034429723279432) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 876647) (lf 855777396815904776) (lf 876647) (lf 876647)) (node (lf 1139548161054572732) (lf 91270471270436) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 15637880969) (lf 8265006115321614434320) (lf 15637880969) (lf 15637880969)) (node (lf 8560262142083443753096) (lf 122604942131212) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803303) (lf 6567806579146423091212) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244337) (lf 8707709972986590625834) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3277107) (lf 7674728333653995716650) (lf 77978150488493595035746308)) (node (lf 127555698213000) (lf 7822320286348798918672) (lf 127555698213000) (lf 127555698213000)) (node (lf 15772278987) (lf 1062965519932293132) (lf 15772278987) (lf 15772278987)) (node (lf 15638257865) (lf 8781415867995595816972) (lf 15638257865) (lf 15638257865))) (node (node (lf 1187977) (lf 3375473) (lf 8560226096787239862322) (lf 1187977)) (node (lf 62126769446929) (lf 1080980466318344220) (lf 62126769446929) (lf 62126769446929)) (node (lf 14027399313) (lf 950362886474530852) (lf 14027399313) (lf 14027399313)) (node (lf 1144046262788374734) (lf 97866064740366) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 79724190736521) (lf 131954482479132) (lf 79724190736521) (lf 79724190736521)) (node (lf 1405189058732695604) (lf 9371846808334429126708) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 16711885001) (lf 1098994320172548156) (lf 16711885001) (lf 16711885001)) (node (lf 991351) (lf 127553281785876) (lf 991351) (lf 991351))) (node (node (lf 972878685320413320) (lf 1008922877850550356) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115691421881) (lf 9372081006510169096264) (lf 106115691421881) (lf 106115691421881)) (node (lf 1892581) (lf 93467615510536) (lf 1892581) (lf 1892581)) (node (lf 1720444884832141422) (lf 8707628904894762926116) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1089541) (lf 3440961) (lf 1062947375842476080) (lf 1089541)) (node (lf 33538124898317) (lf 9371954874934276915216) (lf 33538124898317) (lf 33538124898317)) (node (lf 15906414733) (lf 116011228577806) (lf 15906414733) (lf 15906414733)) (node (lf 16846266603) (lf 8707664920497642422284) (lf 16846266603) (lf 16846266603))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 8560226100085774745656) (lf 7453250302387237781643)) (node (lf 64325524299827) (lf 7822230229749414133804) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135043605) (lf 122608298541094) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488242360368) (lf 134149948997646) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1812111379) (lf 1144021519279570988) (lf 1812111379) (lf 1812111379)) (node (lf 16845873331) (lf 9150666023434607001652) (lf 16845873331) (lf 16845873331)) (node (lf 2056413) (lf 14161674320) (lf 2056413) (lf 2056413)) (node (lf 13872496543862660726840) (lf 93469226172458) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 2342938) (lf 1144037461594194016) (lf 2342938) (lf 2342938)) (node (lf 11953940565910645915652) (lf 9150666041026793046100) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315726437) (lf 8560136001704948105224) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 6936804524210208047140) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3375445) (lf 1071960072789655600) (lf 11074117765)) (node (lf 130303739125925) (lf 1144008871808172060) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405666967695) (lf 1004410478975811604) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104396091627) (lf 114358605185036) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11611021453) (lf 864770297587589136) (lf 114361826410556) (lf 11611021453)) (node (lf 103916265447603) (lf 9298059827641410191404) (lf 103916265447603) (lf 103916265447603)) (node (lf 974931) (lf 116011630624816) (lf 974931) (lf 974931)) (node (lf 9224480056519836713138) (lf 765693303735009300) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182981059645083369476) (lf 1144013272338382900) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35738221977645) (lf 9150512907644345892928) (lf 35738221977645) (lf 35738221977645)) (node (lf 8389369941) (lf 15973736558) (lf 8389369941) (lf 8389369941)) (node (lf 8523833459) (lf 1310768) (lf 8523833459) (lf 8523833459))) (node (node (lf 1351717) (lf 954842291477118992) (lf 1351717) (lf 1351717)) (node (lf 15503843527) (lf 1004379691844468744) (lf 15503843527) (lf 15503843527)) (node (lf 15906676901) (lf 666609713886167052) (lf 15906676901) (lf 15906676901)) (node (lf 3277077) (lf 93469628776486) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13356032135) (lf 3473761) (lf 15570108464) (lf 13356032135)) (node (lf 7449485355) (lf 1135012667535654940) (lf 7449485355) (lf 7449485355)) (node (lf 53331750363153) (lf 116011094507580) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298240007368016167084) (lf 6936714440123032567822) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 113259362508934) (lf 94568939094044) (lf 8781695128555888640080) (lf 113259362508934)) (node (lf 134702322458773) (lf 9298276000423524368428) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023575) (lf 116011228921912) (lf 2023575) (lf 2023575)) (node (lf 139104933028021) (lf 6936777493816350752788) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12416376969) (lf 1135012670153392192) (lf 12416376969) (lf 12416376969)) (node (lf 16980091061) (lf 9372062987713613070400) (lf 16980091061) (lf 16980091061)) (node (lf 193520556802128) (lf 666607514862911496) (lf 193520556802128) (lf 193520556802128)) (node (lf 14020088513050675216444) (lf 1062957274937262148) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 15503515783) (lf 7379508356586416799760) (lf 15503515783) (lf 15503515783)) (node (lf 128106595147973) (lf 1071979315988381704) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 10738565132) (lf 16577781927) (lf 16577781927)) (node (lf 3195173) (lf 1098971775351783466) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 8560226092389193351210) (lf 1335429)) (node (lf 11611234443) (lf 7822347307946563190800) (lf 11611234443) (lf 11611234443)) (node (lf 15906513099) (lf 14966423564) (lf 15906513099) (lf 15906513099)) (node (lf 15638241481) (lf 828739301008605196) (lf 15638241481) (lf 15638241481))) (node (node (lf 1138699) (lf 3506545) (lf 9003074055346641010738) (lf 1138699)) (node (lf 11289920812058490978322) (lf 1080987063388209180) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 132506252353737) (lf 1044951123033391140) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946281) (lf 103363622961166) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114908697059465) (lf 138551552344092) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711622837) (lf 9150512901047276126260) (lf 16711622837) (lf 16711622837)) (node (lf 761931) (lf 130856045232238) (lf 761931) (lf 761931)) (node (lf 16712130803) (lf 134150351650836) (lf 16712130803) (lf 16712130803))) (node (node (lf 221195) (lf 1144030864524427348) (lf 221195) (lf 221195)) (node (lf 869299194305118368) (lf 9298113889528636407886) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1876131) (lf 882780298319101960) (lf 1876131) (lf 1876131)) (node (lf 1720444884832141422) (lf 828752495148138532) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 104465953128496) (lf 4630585349)) (node (lf 26941055082509) (lf 9298275985030361579536) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062963874826322060) (lf 1071979316391034894) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16040943819) (lf 8707691942095406694412) (lf 16040943819) (lf 16040943819))) (node (node (lf 24740957921293) (lf 3441021) (lf 8781713129760258621496) (lf 24740957921293)) (node (lf 33538930286629) (lf 9297969755648862617644) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762974726246480931749908) (lf 1098994318696153126) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192074449) (lf 828750302298963988) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10403094675) (lf 927848737702264884) (lf 10403094675) (lf 10403094675)) (node (lf 12819259547) (lf 9372062981116543303732) (lf 12819259547) (lf 12819259547)) (node (lf 1826971) (lf 1071984268823871592) (lf 1826971) (lf 1826971)) (node (lf 136905641238713) (lf 882798996190953514) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12953329809) (lf 1135039060579942512) (lf 12953329809) (lf 12953329809)) (node (lf 125908377215173) (lf 9372062998708729348180) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852630117) (lf 114358336749576) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 8707709969688055742500) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221798021) (lf 3539285) (lf 936856480001851440) (lf 13221798021)) (node (lf 103915460010125) (lf 954862082686615580) (lf 103915460010125) (lf 103915460010125)) (node (lf 8191291231262545068174) (lf 1071972719723921428) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127639725) (lf 130851279847436) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 139279) (lf 900827137522073616) (lf 129754989428796) (lf 139279)) (node (lf 134702859460787) (lf 9371873825534146887724) (lf 134702859460787) (lf 134702859460787)) (node (lf 1827033) (lf 129756532932656) (lf 1827033) (lf 1827033)) (node (lf 66528305913909) (lf 8707628896098669903892) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12147925125) (lf 927847081589604387) (lf 12147925125) (lf 12147925125)) (node (lf 68723839311917) (lf 8855392024062220468288) (lf 68723839311917) (lf 68723839311917)) (node (lf 1843421) (lf 5460866824533992112136) (lf 1843421) (lf 1843421)) (node (lf 16980599019) (lf 11946688562) (lf 16980599019) (lf 16980599019))) (node (node (lf 10773348927598900822020) (lf 1134986279256293392) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535120453701) (lf 950350789967396872) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 7231790286609372577804) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 101166210285606) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740205138888510980100) (lf 3162467) (lf 15972810800) (lf 9740205138888510980100)) (node (lf 2886000655) (lf 1008916274136809500) (lf 2886000655) (lf 2886000655)) (node (lf 14027448521) (lf 129757338665068) (lf 14027448521) (lf 14027448521)) (node (lf 7584211023) (lf 6936741461720796839950) (lf 7584211023) (lf 7584211023))) (node (node (lf 26939175854093) (lf 107214463729692) (lf 129756331606096) (lf 26939175854093)) (node (lf 9002839869819446395028) (lf 7600923348458071916596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973385289) (lf 1098994319904112696) (lf 5973385289) (lf 5973385289)) (node (lf 139104664461525) (lf 8707691946493453205524) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12416360585) (lf 954873085252239432) (lf 12416360585) (lf 12416360585)) (node (lf 139100905971885) (lf 8265096218100487585864) (lf 139100905971885) (lf 139100905971885)) (node (lf 8302034753247350751392) (lf 87970057420808) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 139105067245757) (lf 1062977066146562152) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 15637733541) (lf 8855247882485865283600) (lf 15637733541) (lf 15637733541)) (node (lf 128106595131529) (lf 1004380791624548364) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642313) (lf 6789140486433576091660) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326245) (lf 8707664936990316838954) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335431) (lf 3178813) (lf 9003074050948594499626) (lf 1335431)) (node (lf 1417261) (lf 8265096187314162008080) (lf 1417261) (lf 1417261)) (node (lf 15906463885) (lf 950350790370050062) (lf 15906463885) (lf 15906463885)) (node (lf 16712016073) (lf 1044912086343614476) (lf 16712016073) (lf 16712016073))) (node (node (lf 10403029131) (lf 3375481) (lf 8560136028093227171896) (lf 10403029131)) (node (lf 1089970077883973778) (lf 1117024657037197340) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 8855446076609906933904) (lf 1098994318561935396) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856913457) (lf 12751847438) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 114909770817677) (lf 878300894926897196) (lf 114909770817677) (lf 114909770817677)) (node (lf 16711688377) (lf 8855392017465150701620) (lf 16711688377) (lf 16711688377)) (node (lf 1007699) (lf 950373883738456132) (lf 1007699) (lf 1007699)) (node (lf 17114783975) (lf 828752502127525924) (lf 17114783975) (lf 17114783975))) (node (node (lf 51131384569869) (lf 1080987068958376032) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115490054304) (lf 9150666037728258162766) (lf 106115490054304) (lf 106115490054304)) (node (lf 1892515) (lf 9127198728) (lf 1892515) (lf 1892515)) (node (lf 1148555359906676926) (lf 1071946878650023972) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 1062950674377408560) (lf 2483200005)) (node (lf 59926672416781) (lf 864785690750451740) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695823) (lf 116009215361044) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234301610) (lf 7674692288364302270476) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887652997286160605194) (lf 3383707) (lf 134152767569976) (lf 9887652997286160605194)) (node (lf 64325255864357) (lf 7822284272944942678060) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470204565) (lf 1004406082405629994) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507124990160) (lf 738671705970737172) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 7748434236364146507923) (lf 1008913530995081268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16845791403) (lf 8265042170506912530496) (lf 16845791403) (lf 16845791403)) (node (lf 2056395) (lf 1071986467847127148) (lf 2056395) (lf 2056395)) (node (lf 1121531563521802424) (lf 1098971778305130538) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 123158188531856) (lf 1135043458626453624) (lf 123158188531856) (lf 123158188531856)) (node (lf 8412670170696942895236) (lf 9372026976508780085344) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 720654015100207116) (lf 7852564517) (lf 7852564517)) (node (lf 3293453) (lf 107763145932836) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617319431) (lf 3490135) (lf 1044949469739221040) (lf 2617319431)) (node (lf 846771849111306380) (lf 1135006070465789980) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1712209) (lf 116009483894820) (lf 1712209) (lf 1712209)) (node (lf 132507057823917) (lf 81373390077966) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5301723143) (lf 1008913528579162128) (lf 13960200272) (lf 5301723143)) (node (lf 103916265447589) (lf 9298113870836938735660) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728711) (lf 1826864) (lf 1728711) (lf 1728711)) (node (lf 139104933028083) (lf 846758097833033748) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 954862087049461892) (lf 954868685058244672) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 68723570810909) (lf 8855446067257749012544) (lf 68723570810909) (lf 68723570810909)) (node (lf 2072797) (lf 6936606350433440595976) (lf 2072797) (lf 2072797)) (node (lf 2089211) (lf 12349341752) (lf 2089211) (lf 2089211))) (node (node (lf 15369347237) (lf 7379472327789397770256) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874309) (lf 1004400582565707784) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927751) (lf 81373255860236) (lf 7449927751) (lf 7449927751)) (node (lf 3522845) (lf 129753513033766) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9731907719) (lf 3309929) (lf 9002839868166017318962) (lf 9731907719)) (node (lf 3288702993) (lf 1144024264971190300) (lf 3288702993) (lf 3288702993)) (node (lf 123709085573321) (lf 1310803) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735783) (lf 936826793187737614) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 44533509398543) (lf 109964249595932) (lf 129757942218856) (lf 44533509398543)) (node (lf 170432221610034) (lf 9150449850652492824628) (lf 170432221610034) (lf 170432221610034)) (node (lf 8120901705) (lf 116011228954684) (lf 8120901705) (lf 8120901705)) (node (lf 9298276040563618513108) (lf 9002857866071852417044) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14563942537) (lf 1144024269602144328) (lf 14563942537) (lf 14563942537)) (node (lf 1581121) (lf 9150593976835685220424) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 10738532360) (lf 843877) (lf 843877)) (node (lf 139104127525053) (lf 15839002732) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12416491657) (lf 7379562399781945344016) (lf 12416491657) (lf 12416491657)) (node (lf 8560226109437932765320) (lf 1004392886252634124) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282196222757368004680) (lf 90169349013516) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3457325) (lf 101166478721066) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597579) (lf 3309885) (lf 828760191729549360) (lf 1597579)) (node (lf 59926672416811) (lf 9371900831738748370960) (lf 59926672416811) (lf 59926672416811)) (node (lf 15906611409) (lf 1004400582968360974) (lf 15906611409) (lf 15906611409)) (node (lf 8255283307) (lf 9395634188) (lf 8255283307) (lf 8255283307))) (node (node (lf 11476787339) (lf 3473785) (lf 936853188446388280) (lf 11476787339)) (node (lf 31339638579221) (lf 1144050653250650140) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728707) (lf 950357389050527782) (lf 1728707) (lf 1728707)) (node (lf 62129722499121) (lf 114358739402766) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 936828446616682632) (lf 927848737165393964) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12819341467) (lf 8855446060660679245876) (lf 12819341467) (lf 12819341467)) (node (lf 1007643) (lf 1044951125986181200) (lf 1007643) (lf 1007643)) (node (lf 13872496543863466164312) (lf 1098968479770247204) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10478164998020038606860) (lf 1135030262339436640) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1663171) (lf 8855446078252865290324) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 8781451894593591590920) (lf 1990851) (lf 1990851)) (node (lf 3227907) (lf 6936777502612443775012) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000343173) (lf 3457359) (lf 882808885621522480) (lf 10000343173)) (node (lf 59927477723149) (lf 1008900880973791260) (lf 59927477723149) (lf 59927477723149)) (node (lf 12322920481182758551566) (lf 122605479002132) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 68727060930605) (lf 103363488743436) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731940491) (lf 3506559) (lf 8707746011679214305340) (lf 9731940491)) (node (lf 64325524299797) (lf 9298023798844391161900) (lf 64325524299797) (lf 64325524299797)) (node (lf 9002984002601856041108) (lf 14966669354) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577896691) (lf 8707601874500905631764) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139004465157) (lf 1116991671687995444) (lf 29139004465157) (lf 29139004465157)) (node (lf 1126004373065121946) (lf 9371846814931498893376) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1810525) (lf 15839420524) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 114359947362352) (lf 2056315) (lf 2056315))) (node (node (lf 1351843) (lf 810727101253779472) (lf 1351843) (lf 1351843)) (node (lf 4899528711) (lf 9298276037806919712880) (lf 4899528711) (lf 4899528711)) (node (lf 15638241477) (lf 7231763265011608305676) (lf 15638241477) (lf 15638241477)) (node (lf 3457297) (lf 129753378816036) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134610055) (lf 3318163) (lf 13959299120) (lf 10134610055)) (node (lf 8707709974640019669132) (lf 954868679756480540) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192783) (lf 14161281072) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980484325) (lf 936836692953399310) (lf 16980484325) (lf 16980484325))) (node (node (lf 79174434898054) (lf 1134996725959720976) (lf 114362363281476) (lf 79174434898054)) (node (lf 134702591025317) (lf 9298167914032467279916) (lf 134702591025317) (lf 134702591025317)) (node (lf 2023647) (lf 1062972119552196658) (lf 2023647) (lf 2023647)) (node (lf 139104664576181) (lf 1062930883168043028) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10134659209) (lf 1080969474624847936) (lf 10134659209) (lf 10134659209)) (node (lf 12953559221) (lf 9150666030031676768320) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 6936615357632695353352) (lf 1843297) (lf 1843297)) (node (lf 68727329366077) (lf 1044938478381236284) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 125906229502117) (lf 9150359758868735950864) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135754527527676485877828) (lf 1044951121154342920) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257831) (lf 846764700271607820) (lf 15638257831) (lf 15638257831)) (node (lf 3473695) (lf 882798990016774186) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13490004103) (lf 3244397) (lf 12752142386) (lf 13490004103)) (node (lf 7583703057) (lf 1117005965339246620) (lf 7583703057) (lf 7583703057)) (node (lf 123709085573265) (lf 1004396186398179364) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203773452495) (lf 9529851918) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 44533509398537) (lf 116561319460892) (lf 134156257230956) (lf 44533509398537)) (node (lf 4362543157) (lf 8265042163909842763828) (lf 4362543157) (lf 4362543157)) (node (lf 1777877) (lf 1044951124644003900) (lf 1777877) (lf 1777877)) (node (lf 9298262528114529304756) (lf 8560226080294565445652) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 972865490509791368) (lf 1117005970372755534) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 175926223011896) (lf 9298239987019668127816) (lf 175926223011896) (lf 175926223011896)) (node (lf 942187) (lf 7231889363602151653384) (lf 942187) (lf 942187)) (node (lf 1139548160517701820) (lf 765702099828031524) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 101166211170440) (lf 8855301925681393827856) (lf 101166211170440) (lf 101166211170440)) (node (lf 1663051) (lf 950362884863918092) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 6789167508031340363788) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260721) (lf 9002857878166480322602) (lf 3260721) (lf 3260721)))))))
set_option maxRecDepth 524288 in
private def p40814 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9293dc48108a50f9626483e4a4f3182493b85a4a4bb0d8c92e52778c8e1d3c3bc51b1833a46c445a52758e82498e93181a6a4e713cc2338562a4e3155425e526f84fa49b61c09221a442208a8ccc49d23311f8e41687e2a4d7153c245856ea4d30af47d252678fba0bdc408c89d10214996389870f0b49498e19d9206a38347040d35261915a22ac3b4525f8aa249763a8877ca4b7208c4148869916e21ac3ec886924b3069c2898564a407480c90351bda37a22d292bc67b0899489e91387d88ea71d543a985a4a4ab12843a986c6a4a71f8490e8380a4a312742a984bca49f127425e524d875212e2925c475080210b2924c5431046218445483810ace1a7c3b45247905247440d452458b76199a79ecf5306f23cf2921c49d097149064358868a47f0eec27984590a8615947ea905f10c209a445b883b088148f62a491b6a47715443be523984f60e028ebc60923ad48de06781aaa46b12242b652338db61bac2d2523184fa0e0a917c7110aba1b5c371874b245d477624c91dca45f1e4c916c6730cee1692915d223220d48a62858180a3df0d2c8f75227916e2182912c56524472184910c8b70fb2069a8f2c54b23c9487e883837f10d248764358828a437141c308873aa433156428191f0a42f218490ac8b71169484e3a0910710c2484645b88b5240d483e3a8920d8aae19643bf520b8e82481a8f6c14323d948264309106a40f1c343c452058f12480e45a88b710460dfa900c66d0f1547fe2a191b923d222ac26288ad23fb218c2b251fb8e1a47a28efc55923bd47e613e8380a3ef0f041fd51f5915a22aa8f9c8af109612b28f8c54f0ae147be3b39129220d212e44e884aa3db15248f5c49909da12b48979106a3d31d048dc878923cf22ac45688b8a3cb46e445588ad0fb6069a8f1c7570e2247862ae83730f29212642488ad0fb5477e28191cca3bb12b4425889d0fa206728edc5d90f2547663b38565225344a445551d78e2215742fe85a50eaa19cc3c951d5893a1ba431685a4a3a71b5c37185a4a3a321ac3f051cfa25606723e7c8ad0f9d47362a88570a397139c39b51c980d6040a8e3c723238b21a443588a0a38744448e0c37f237f1f648dec8b7104546ee2ae87110f2946e63a08766a36f062c8dad111033a46ce3ec91b1916e1f328d7c193235b102c29e51538ab2454a8d5c4fd0e6d073601d81cca353154c1d484ba8bd302648ab45e78bd2179c27451a78c621a0a8c9d1930d86008c2d251a58132032a8d1c4e507e946862e484b70e0145a68b487e6a2fb177c8be481b8bca1a0a3f4c35b10361fa221ac5e50c6210d40f4519f8b921be28cec05f09d115ae26884d30ad52076442881ca337176434151998a9a12f28cbc5070c2e1ce28cac09f04290e9e1cc83a6a327071416586c3052d20d642f8834a323105c214853ca31f1dcc1b8518d884a14f2320c68f0c81462e1e28024a3130e6425383a4a30f06548c15185837216dc15e81ca8c8318743205183812203bc058489389f613a23d3c04d096e055a39ec7a711251cd639a84d30e7921d644a8874a3031894333517f83260644012517d80c207a23d9c8a70f6545ee2ab877ca2f31664341479d8f3a001a8bbc061042a16440f451758b8e199a40dc895103545ce34b85f2a2e3225443f48919122229c439516f873216d425383a6a2db06fc02582e103c1200e21184130a791e0e45288028ef71dec2938782a2d7018c274483380ce13a23d0c12910661e843e38146a2d3229c3fd5167802a055a441c7a7110545560499155041921ee43d86428c53189c314853ca2cb18943415163837e172c36181e1001a0a5a8b0c6c30df1457e3158214900f1e8440347c98736013c2e683b68f4b1e943e447f1914a1fc221ac013042910be21a8525085d1ede42f87b6a2bb2254418515b90fe456644a87e8a2af18c410a51558c861fc4452887aa2a7153427c856ea2a31eec8a7c8b70fb145362df861881cf132c3ee889d10a90396072801301cd452e36182d30df9452687d90ff0d1e44026c6c0a50a7935f636185bd0ded35866c68d7d04ca3582050c0a10a79451e2f286250d15451644d889d104d15ae2ac856b0f2614dc22651438ab21404248856ea283006400485c9076d44fe13f8277157544f62ac849d09f213a289dc5590a0615c289cc55908e2100422751218ab644821f6c3ed07ce13a2856c6310d0918ce3198214a06b40d4350869f215940d681a869b206d44de3168680a26b0d04317c75b0eb216921fec3c3078a07a21fbc3fd09a20fda316c62f0c5a14f2899c509030544c62848184a25f218c2fdc8ad109117e62fd85770bf144b62a484ab0336212c44e87d0a2571f3c894c8ad10c5210620484548f531ea4420511f8a02156423b911f0a4a15b2891c50108ee0f0488f912307f6101c2ec86150d05449e1868153030544962ad83c1080211bc22751238ab211dc890c3c108a5447e1e0855908ee113a88ec7570f2d446e2ac84830a9e15b2344c40108551a1e34485910d0d44662858184a22f1e2419dc7e110d622fa0c3c6350a7905f60c384d502f90ce619d853b067144562de8618a227193432f85a4a223062c0d346618c9e19842d2510f89c6134c886c08d07f1442e043817ea2130c340c1510789da15042b2409b812e026c29e510582620a5a881c1b90399) (q (ReplayFast.packedGroup 6 0x464e8c980b4a4af100422751ef8cda1e328f5c3a923ad4796207853ca3bb153c2b651d78c2e0fda8eac7412401464e00387b4a2ef1fb43db80baa2ab0f041f9513f8a9a15c2896c03f008612ea02ec05d09d1449e1d99242916f19bc35248ad89c60fca453c6d923a9229627f9354913b16c48aa489b8a16475a44ac54923b922362a191ee8f430a843d04885893244b243ec54123d521e61a891e490e307148c9486f88f2495a435c55b24f507362dc81cc90bf070c8bb46418b4e190221ac1c30869217613d913e851f13fc89341bd837a0a3a106c1bb04190e8e1cc83a2874b0e641d241cb8372072a0e8c1b903a112b624c84ac8953126425444af893212ba0e7c1b9039d07260dc81c88f8721ac3e147d590d61f52003c895000d1eb644a87ac905f229c4174819914e20623f3c8a70fcd216e453887c8fef22343fb47bf911a1efa429c89d10a5216644e889a90ab22b442a412b915a04aa406c8ad1019148645b85209043208443c4837904220da422c85f10891ebe42f87ae8f8f22143e34585914a16123cec8a50f391616437858490af21c42c2452190b6148242ac85d0a41132e42c84ca90a7215426547c390ae132a3cfc853099504ae3e1812a800f1e7c003536f85964db63618135826a0a5a926c4fb0aa649321d7c555075d476e2ae91daa4d71564935536b836a4a1a8e6c55d239945be01c916ea2fb07048be5195838646522f4c1c30bd1452e2e5914aa2c70b4c8b143fd83820ff29b4c5e5215918ce0e18632a23b157488e48418ab621020f0c1bf03c10ede1cd83b68d8f12843634137894604da0f4c1c103d115ce2ac85728ae315642b8456f8ab215ba2b6c5590ad9130624e84c08977127425d44bf893a12fa227c55b089d15d62ac857487970e741e5421583860852228c55b08a111362ad844c88a7156c22944558ab611523cdc55d0f351e4e2ae87928f2f15743cb4297838a0a5a882c1c522091e562ae87948f3315743cc51718a0245c29b3c74b2375495638a9254a6cb05640bf52798e6e1cd4972870f24f14d8e0d2851d08794d861e0847b07f54d7e2008430a6bb184439952a5a54a1c8a9adc48707e90ebe24e86ef075d476e38b91daa6b31bbc36e922c8c8f191c95153578ab60f042745355830206140a592aca6a70e841fa535187fe02a4218534f8e6e4d36388934ba4ea2b029a4c4a719a54d1e1d08639085d47ce36891f2a2e315642a784830add20c6321917110614d0e3689342a3e712642a5835723e54d1642688b0a3e71d9c0a191f2a3af1c4418887370e761b6c8eb52358a9e48d29a1c54b06ae47729a0c4e507f54cfe3838722a67b11c455a533b88024ce62a7847108554cde0c59274a58f1c143a0854b06ae1b349638766a66b226438f53338dce1cda998d1bd07054cbe09c924ea43b46f41be483990460e023a7c74f0e9a1692416c89d10711f863f0921d06f51f5e41687d6a53b154494e48b5916e22d43c4532d8ab24732402c8951009489691284c525854cae37383110e691bce27f86f2a653031401244ab893212aa993c5050aa248d62ac9234a64b1f3c41251218cd24482991d1391569446e282911aa28706c48a15321827249c627e9270a3bb050c8ee531f8316489298dd31b0e654c763888736a6371aac18d877aa633050c0ce5317855a0a9c0ce53158fba204417c47a3800e217c3d15313868a4832942c8610fb322dc3ec91108de71bcc94251578386455a988c5bb0b4912f624e855509794c3e0c9930d880a14f2985c499027212b2984c0a903354c1e2a2818b24464c1627a8564a4af0f0492b530387ea4c06272817ea5ff3b8c0b5903c8f7b1f3c3de484d90d621323e0c82d0f8120ee45b883aa5fb1d441b386e70ef94bee01e80caa5f31c1497c515f8386457a97cc66d0d4e1e3490a8886a5ef1c4491792f58e6649548eb52f38a3e14440ce5271893a49c2978c4c505f14bbe24c84f102861b3c2a484aca49b127492651a9893a46a2976c86d25d720ac1c2488b911a222a974c4d523954b9e2ab86590ef14b9638985fd0e6512e62ab8778875f0ebc25c52e38aae14f2938c6e524e14a1624e855525094b862ab877ea5bf11e489047f9911a1fe296ec49d25094b1e39188aba58e22aa96dc27b019e491e9238380a5b347d441252d7a55e1c8a0a6c155029a009296ac3570d9a4a9a969c4010a794b4636e85a4a38f13d488386cf238d4b3e0a78024a59b0d241bf52898a861d0494452cb8f9a067a964c1430a921b3c8ee52c7915a2262962c7d510d622c21f2c3e50e3d4b0e88b81a6a52f157494b52c18a4e14a419e52bf89321b2c25652bd834e4aee8df8382a56f156495b52b9888e039295bc5050ae14ad68de8380a56713fc92852b1811244c2943c559250d4abe2fd8898a55b020403b8024a5571b3c39152a98e0a47a2953c4f523b3150c8ec480f916e203a952d215112d214645b885109954a8e38a87170b49205e40b835ca543147c90344bd89fe12f294fc6c90e454a762ac848f0a0215b2415c82d10554a6e45e883f911a20fa94cc659091a10c294bc74b0f294a5637985550ef94a4e0c592918a8a4892947c30b02f94a3627a928b8a8a15928f8c55923e14a263c492170ac94a1e24a8572a50b054c25e528389ee4a062f787268ac313cc2328560a4ff128429e527d8136) (ReplayFast.packedGroup 6 0x13fc92786c92742509ca108ab9146e151448d8919221e49e455e84f52909521e3f188a2a8432ae455f8543290e5082a44d471225744ac2b25487957e4b54887942709fe2ae430a808d146e521c0be913102a613942738aa306e20fe41ab84b71ea21ce41808abca90f150c18c830d157a2a8c27a86cd2897512ca42c8a128ff49042b253098d821be296ad42725aa1bcca3f815126121bbc0f084b70dba05ac0b48555221e246448d8659036e1234104842b0c024fc2984cab9146e1514a428ab309e6159443187cf284e51fc09c92d50aaa443c32c948708ae116455a84010862062c9845487a21e4b54a13947f02a2521427f855524860e8451b8ab90a8a2acc279856510ca20b4430914f02d605a437983b303c206dc24682090bda062c1ef83b924ad49e62aa86e524f15216a3f816b02d2509c0a892d50de6443c27f83af0c2a0784104547f957228dc2a292d5284e1bcc551855509fe49c49278abd0d9213d4a3c8564a85b0254065542590b21c8a96acab9157e150c96a9421956613cca12541fa86a060a96acab90a86443ca1384ff0c2a0234a0f8abd09ea159443188650f9e216451b942d051e2a8c1ab86cd25aa512c97981390305507e046910f23d6509a9bdc45726f3138c1fd510f9572509c9bd8a370a8a443c3798aa3157651fc55e84f50aca219442c93790d9212dca0f942115660c049be5421a89613fc04694212261507e9bd816b02d2509c0a8910f0de64de437781e10d9228dc55c854528fe2af427a856510ca21641048707283d520e1a29470a9030f042265379a84e13fc887855524860e8451b8ab915761514a3f8abd09ea159443286f315464934559846506024de2a3fd42709fe443c2aa86e524860c6448c891b07661cdc387871328fb444ca37c74f0ef14deea13910f0aaa2aec27f8ab924e212ec9278abd07421b2427a946f156611942f7947326f551ee03d815b02fd51e6432947790b24e86180933ea21f2aeca138ab9157e150ca3b813902a6054451b8aa306e20d5ca3c8abd0632443c559856110c61f3c8fa947b0d924e82a3dd09b0e6a434c30682b703c23ecaa3cc3570a8613d4366856510c64dc63e791f52741443e27f83190c2e4dc439d84b7221d51de55c8abb157e150ca1384ff28ee2af427a856510ca2164416946f156611942f7937f8aa6494425d86c907424dfaa3bd427063251d651b8abf09fe154c92884bb0dd21bb41da8aa306e207841ab8ef921360ad47d9547390b220b49bf547183160672a37d1a9284d51b69208566a8d701ec0ad94308c8f194c32354698e1e1b1aa33c4d309ce05faa32c659091a1aeaa31c50b06325164a30c4e70301517e29c8430a8bb184c99552798a160c6493c545b8b920edaa2cc50b0c26515e18c873aa8ab037401254538c260c6439a51fda3fa12b2a28c3b70b8a10c2a27c06103d1502e2ab8659281550261dd940890f71d441b387808d1311cc34445858b0a21eaa26c70710a5512e17e933ea8931c4439d52578776069455a80cd24ad511e31c86a8a88b0c64a21c08702f95106334866b158250fe3a5943d8e221e4aa1dc06b05fa05f2a1cc087030950de26884e5030550d604381b6a86718342d243e5905a21641f254318a160c640c1542f87761c02a16c50909ca0fec24981b69afb0ba46be82f2a857139c0c25429907e219aa13cab9156e15042769425a63e28daa11c1d900495086272870707f2507e2f6871ea83b14740d2541b891215ca89fc4f9227d50661d086c92485505e3098734a82b17643425413a5ae12b2a08c43b25361e1a8f5c48523d50f8641683e0a81f14dc219540d819e0692a05c7510ef14fee38293faa81303449b154078eae1e52a02c7930cd206ac21f9403907e1f7aa00c74f0a794ffe3a8853ca6171b2498553fda4f60fe29fdc66b0f0d4fe629b843127ef10ac02483b6a7eb15442b653f3808a032a9f8c4030b494fbe97786cf25ad4fb688993eb880610aa9f4c51b0f0d4f9e28f8788a7cb453c90a92a1a542069a9f1c5a527c3101c33a844ca7bf18742d385f50c864f7642d8872a7b717b435a53d98e824f5e3828786a22f033c88b81aa8f3f12641fd83f707720e843cf85fb09514f562c986f6a7a7027c8ab53d18fba20f49b153cf877244e29e6d3b9240d4f2e3828788a79319c43c6532f8d924cba9e3d2e50e9e1df29dec6c927794f16202842ca7871c1494453c1877610f21f2c6cb0bde0f929dfc5c30ccd4ef61d084a8a777100c29e53b9917e4ede8e881aaa76b140c2b653b38a821b2c883912f09514ec62a2856503164ebe430914f03494eb632c86baa757022c283861726c147f62fd91fca72715043679392a753110494d878aa74f10ec35187a98f52223a9d2c70527471d043c453a1a5e61d9a9cfc5fb10a60f4c255539d8bda1ce29cdd2af09514e66200844c8e0319bc22046fb8e02162c37d53978a0615d28b4d10322d20a229cac5410d964e4e2b1912f09594e462f281e8a71f1e8c42b538da3a222fc8f7538b8a0215b29c4c5ed0bde0fdc559537fa6fe1c7a9c3c54d09f215b29c2c7050e824b0a8d4c4fb23514e0e02785cd03c14e068e28568a6ff13241ef537d8bde1ca29bdc8650ad14de641688590bde0f7c2648726a6ef19ec9bac74b0f254dce9ac8792a6e3185c39a53558a361da293dc4e30e75))) (q (ReplayFast.packedGroup 6 0x48aaa97c6150d7154b629b842aaa57135427283f8aa530f24a93c0dd089d54962e483f8aa47166437e54fd811653f2a90c6d110f947f62a091fcaa3f0a9c17b551da27a0e8a455c72311561daaa8dc5572a1954662fa806f2a2f1ebc43b53ef89e24fbaa8ac65b0efd544e335878caa23064414b550f8ea25436332877eaa0f153ca8355058776541251bca370e4d4b5e36592d6a837153ca0d550b8bde3dcaa84c65b0ef5541e2458572a5af4b5c254550581b22a8aa81c6fb1ef554067289071045e3f0aa7fd1590f6953f630a849307ed53ee36686cb162953d632d82609f0b3e14a7d94f51fba08e46fd54fb843208bc1168e00a9eb08841118e109f0b3e147c88deb044e3dfa7c2d4f51bd208cc7c254f9843208c41168ffca9ef08841129044a9eb087410d8df0a9e7412470e82271fcd53c602594ef8b960782a76c5110ac9485e3c692170ac553ae2ee85db09d153a62a084aca94316f4a5054d5844208b47f45269a9aa53a4934907ca9d30a9c1558fb2a9ab3f0ca6a90d2a97b52f42b154e78b8e094c0f054e58a82504aa71d34523714a963668741254a1e22a70c72329bf47142b154dd8d8a4412a6dc47d0ae55366126915ea9af144c28892c2a9ab0a8c84a54d384221692a68c4f10d96151ca094d5b9b6e356c07c8e5aa99f0f0423c83faa99b11ac2b354cb8a8a532627a912aa98f496c1bf54c5a4ea2b62a61c6f10ef54fe694e8551091219649fc920ca98319ec9cc54bf819e3a5aa5ec8b510c152ee3a5920ca25f44bc97754b98aae196421554b7a8521102a5ac6cb0e4552ce283861107e552c62ef81e8a70b062c9c254af891a047aa56d1112957474445f94a98e1a47ba424c1a7109212b2a53d1f50ecd529688d8ac6a947011c065485f813e217aa50c5bb0ef5527e3a091f2a93b121c1fb51758c5645d2a4dc503246952663a883632419525e0f18206a92b026410a5493a20e52469f28860a91f11cc228548d873e14f2a45c309040d52161d0842ca90715042b154758cf61132a26d14f10c249caa25c33b0f195106337843ea84f09fc0678102a8431c34944541d8bb21d4aa04c5d90b7a169231ac635014a08529e8c81310224744950c8bb25414e262e3934f808e0782307c6070c1e16929a6c5c3269718942d2485790ae20d41d1533d8c1e0eac1f952d581a2507421f52af8c2e1cea8e5c0d1034944f641b87ee958341542538ee2957f19fc33e85a4957b1e4c3348aa295730f2c274440b88162ae455dc50523e12ade0a18ef8956b12a4957871e95671c7c51bc7c311412756905870d10a622ea205c40b15724e1c22b8a37031606c44ea911b091211c45598abb156a03441dd81a50fbe19bc41f844088172ae428292351576102c55b47018aa24bf2205cab908161544282856d08ae126451b818b0362275488d847115662ad427780d107761c0455e8ab903624e244ea470187762ae42a885050ada115ca208aa288174cf42058ab9146e062c0d889d515761c04560938708ae11c488d8ab5156619ac06883bb1547110448dc8430fc60692380cabb1572102c2a68abf146e14149c3845708e2446c55a8ab3123644f455e85ef0e0212ec0a98aa306e20d5c48c90ca8e032af427b85ef0d920eec55c81b113aa03441d09473107a1c0289ec91b157206c44ea840b270e11c455a80d122362afc51b85050dda1c44551837106ae3a3c18c94750e76057489e85dd00c60f2a48dcab90816153455f8a370a0a493c0a9816b15460dc498e8357157a1b3486949198b7a445442ec5930df1102e99e840b157206c44ea885d08e22ad4068891922362acc1dd8ab7157a13c424c944c90bb2aec55b840b157a13c455c8abf03622754067891910ba01ac0468ab308d20f9248cca3703161f740d2485d88162af455b87072395102e51b8abf0316102c9a694588817102c55f92d5146e2adc0c5934b157228dc0c581b113aa141448c891b0e221cec30b86050c1a2acc3a984ef0f264d0c55192330cfa039442e9257819e39fa205cab90a9e2adc205813902d2495c55e933d157228dc55f854b09e21b2c25685fb11321c1c38f8abb0bde2acc24191caa4af2afc96a8ab9146e062c282934e8817102c55e9257267b2ae4991c5052469495e55c8a37157e062c55b84f10d9612640d889d515764c8c035808d156611a42f783e50fba20f4383871f112e2144a0483b9267a495a991cabf156e1b2c27892d509322ae40d889d5286e1c1c8e584571b6a4c8c241847115662ad41e9938981a251349e853238d9613c455c8a370a96062c0d889d50952211c8a781a5019a034499151cb95762afc36584f1157228dc2a5818b0362275406781a50fb61f742fd885909521c7c1d0938888172afc96a8ab9146e2adc0c585050ab2246448d946b239650c40468085156613bc9a18aa30e6a181430681fb05de0bcc317832505220a4c01285a5081614f426c8736a3972ae428291caa5ab28dc55b818b06320c3455e8aa309e24d0a887c40508652ae655c891b1232509c887942124f22af43798aa325aa0c047ab4ab9957228dc2a2891b1232509c887942124f22af427a94830d92512aa41c91b1232509c887942124f22af4a428139157213d42aa8659146e15142b288630f9e1d44a418780a90b2ae448d8919284e443ca109279157a13d43798aa30aaa) (q (ReplayFast.packedGroup 6 0x8b45fb4d239a46320c1198c889a4708bc11c8cc29a430ddc69e8d14993b32740e84d1999ae303c10e8cbe97930b445e44d118cd21ad2662c559286932ee27084cf030532ce3d787ec994f16dc0e881290d7a32763f28783037930fe54e8a932ac62a8261ac031230d30be4e689d12ac62722614c2d10681308e5b486711691302614986c697ab18743214bc78fda1ebc036424d978e0d9412680a9042e0a640e982610612095c6048c23186a2f541368d4697ab024464d95db0fda1edc3f5881d0066330c6148bd501da02d2614c37706b606546308169187d308eaec809f2bda07fa60fc0ed183701540364c1986761e3a5f3d1592bb52f1e5f381d306ca0934054826104ae0c34604832d178e3442604d5eb2bbe08025e3cbc719892fe69b4820297df0c34a1c4be786ca2f225f1c559036d2f4e2a284f326e52f26297852d0aba2f225e8c74124492f261ba833c978f09b41358c292bb2329a126c36519ae327412681d3178e01ac5e495df2bca080a5e6c3dd0be92f2664e8d46978f096412b855b1792025407480e500c2042462d826318b9093664e8cd703a6156c126825904ae2f2404a8bc701d22f4c030826317a12f262ad855d1792451c5e68c1b04c630625e6c2652bb92f2665d8265185d2f1e2ad8d1887e303ac072424d993a335c1f8824d18122f1c2ad855d228e2fe41348bef013e34821f8cc9d19ae57a40e982170532156c2ac826101322f8c3f387fb17922f9c69c95ed185e34445e68c1f0d1a1a7434f8d311a460fc408a8496983f033c1444bcd8aba0ddc1ba4bc98132156caef8c1f17a209a45e480e502122f3260fd5df2bda32cc1348c29065a307c2ae82f506ea0c2c61155ed8ab6348602c80e897c7072c5f185b31a0532e62ad855d0d0d327666b95e92bda32e464e4be3837207340e481cb230a00dc2d685b317c532e612682991972085c2ad826b04da57cc61a80e501d6042c6908288abe715741bb95f306ea30a2af9c55b01ca0424aec8c5a9a431a643498d20993b335c64e95ecabe31a5caf7c5d10be932762ad826704d609b464e8c1b00c202540744cb98372085c3fe9159039a07240e5802d006e16b42db85b317c60934133842719712f8e5f18d2cabdb335c0e9825704d609b45fc95d917dd34f62ae83749a33041c0724be397c6313469e8d19096e56d2af5c55b0aba1aac34355e983a6326aaf3c6510b49577e2ad855d0c62577aaf2c55b0aba18c42ec868aabc7062c2a2819aabc31cec39b85fd2465520e2769482abbf179434555dd84d23272aedc033039157662ad95d7813e018407455d5a7a20beaae9c50b0e7557460169102ab9f019c030844eab9b16cc971915ba2b6190a971c033220502962f2839b0386455c3a780a3014a4b8a2bbc5770afa190aae5c06f2b9320dc3d855c78a0a49ae0d8926aab8b19c43c555c38776116421e41818a0a06cc0c04b7d89ea13cc5be55c189ce4e443c955bf8d860a5aadeceb31e420ad47ab55bb89fa15543729242ab7319e41e3844cab6f154c20084730caa0ecc21554018aae5002adac3ef0b7e010c1db55b38b76170c39955b189e611642b155af825e027401255ad89e6556aad5c4f30ad15696030879aa8e713dc2f79472ab3b13fc040815102fd565e279846529793e467088f91047a4112853c60d0e713dd685490330d3a429a7a2cf751e8a1a747b85297920e17bc47b487186c621c43a592e090e3155cad2959d0b36007c33282152b4a567494b874b06c61df42cd858d0e2e565c4388390ab530f3430c55a7801e007406555a583860d8c0e28338ab4717142e4877aab3b1d2c1b1959f2b395686ad0904b1f3608e470f55a1ab423ecc1178e3eab4308b41198df6ab3f155c32f877eab3b0d8c94b874b0f2e4a8c31286312a8e1dfaacdd2c10efd56661848390ab2f0d8c19c559588e215b2ac9c1b3265956466ed82211bb1563e04d93f2ab1b40ac81e82a1053e0a748388ee329e23e6a7c4cf891f7a087c7cc4df59bea3ef411b8f98ab170aac78755899f3637dc11b8fbeab0f0a747905585a00a413410c821f043a3ed486c94e71c81537ea6f8726ab0701ec01255818a8a46da7c0cf812b02409c10c8fa0ab03087c1128f8caaff006c0ab4f819fde3f641188f80aafb026ca9c80ca9dcb3b94abe8fa305723ae2abec2b7056a3baa772d0771dca0b047ce52c989e24b22a7fc04502ad513e2f2944e834753fc88141998332144c0d1557b8aaa194c3778778aaf310fcabbc50f0ac5533e30a94ceaaeb023c01255738a2a214aab8c6bb088e1acaab7c04b098155b6025804f097555ae2ca859b0d0955a62c486848f3707a438b85e50f35559e06c81aaaacb0ea4a7e55638e0e13d4a6b9373a92215929acd35926e61adaab0c77f26e61df29d6c4852759557e42c929ea70313d42329381250155761ac819eaab7150c2b15559838a070c19c55578a9a13e425d841d270d555691a89eeaaa71f7c41f87dd01a20eec42985150879554628d843aaa9f1b0caa6c5c30df1552e1c68570aa9319843bf55478a4e14a419f544ba8964442aa2c4930c2a0feaaa1d1d12221550609c91a8aa7f179c0f4553da29e203c0d5826905f154ee1ea8850aa73011402484baaa6f17bc87c53738e96191c9b9553589022c2aa73c04729cd54ce9c18202a3c31d5c8f055318316) (ReplayFast.packedGroup 6 0x462e1ce918aadd347d43b256e784ea0e0ab72c6390ec95ac636696b0adc7033c13f87bb02015066334844c8e531ecc3d543df90b220b4394941907bd5b862f68204a9b74544080456b8cf611f4a6d856b0ad95b7e9168792adbb08647d956db8e0e0c0c39156d9850e4af2b6bc5bb0c315b5618191c0ada709f413a8adaada30bcc2e1961cad9f1b2c3b356cd904a147c93056cb83560be41348382ad931bbc92756c784f64aeab62c74b2a295b0e04583faaceb19ecb3a56c18b1e5afe2d086f8ad7b0494223811a90bb161c42e56bb8b1a167c37c5667837e599ab5cc5e5040d3c167708f090d3a3c12b5bc58d0b2a1862b5ad4eb0c315ace0ff917d04115ac63658b1cac0f16541ce859b073e581ab57c0952d515ab60f185ed2d57023410356a980b2037ab53cc9b18aa0aa467156a586260e5ab51c6ad0f255a869e882f6ad3f012cb3d569d82725a6e0e982f2ad33025406f5697a19a41ac1168fbcad2b4854a5450ab8d2642aab49c22d1f7d5a460df81c304ad5a3e81682a5203d594610481ff0bbe44522b8c3732ca215c2b46c5cd22d942be27892bea15340dc857869921510f161e2807f07f15a2e2c485990df15a26068843cac2f1d04b0b56878b12166437b564b8402592c1045617ac2e4e92b42c4cf0a795a0e361964ead0313c427b8b6eacff0f141fd567d8bf64afa952c301254959ee2e381e0acf3036ca2a5677841e0cfa952c705254959d62408450ace7453c91b52a18fba4a82b38d0011fd208b47c5566f87163d8ab36c74b0efd224e2ad83c1112559ae85b838d1ef559a61b9911caccf070c12c56658c961692b31c3730725598606782770201597e8639011045243bab2ec21b1e71596e184838eacb3161c0f4565786e60e42b2ac0d11579594e3a094bcaca3134ca03564f8b961be2b26c6cb0d9a2c5ab25c05b03d1548e2c49522ac9306fc17456478a3e06a2b22c34b06fe4704412851f23ea0d2c3668766a5b30df496c8764ac87002400580dea3ef140423b91f6a577033c95d81aaac8304e436482f2ac7f470428f9204916b1c141c192bd1046147c45a4acfa29e48540d4851f2795278e56780d113c551c67ca94711fc558f6b1e86cd0d962bc2b1ecaf90d9e2d4ab1dcccf1a561a5c69b40c3817a030c012536589fe052c9b2539b89e24e6a148c291026d58e626684db02fd3e267c496390462086480b5639a0d608947f34e1d9c3a129c6e35637ac6e08dc10e900aac6f414c1158fde826f056409b546189a65182034c15b00d158d681f9049094e3b5a980c4d126014aae27892aa80eb23f447f802480e7054cb19400180e6000403a47218e421314394539ba7361ca2b19c30d288558c60ad807d02fd58be046962d861a05f2b15c4d10add586e90a88512b9b145c9e55035847a57327bad0351ee94a062799280a72713d49c9537d89e64df2446c6d1111957fe18a95fea9ef0c24aea436b86d65662a38c21929ed4ece27693b289371514a38412b893604aa43cc18b10f157062ae961a9a07172468155958a9e5652032c0652b8121be281931c839b157443741b983720732690c4f91a41564e2829592a9e30b9ca7853b58aa24ed21d7c4fb075d4a561b39294ac530a4c92a56278606470ab12c4f123e552260a19488ac471584232886711161aa2b10c1b3227d1e5e38b87150ea648b43cb4893893a224ab0fc459077610eab0ec2f305d21b0c37b51f3a686147c8f954898a8213b4a44561b893e0e74285871109d15866b0c89330d962512b0cc6cf0d9a2632b0bc8b923ea1d8a99cc39b073e4ce2b0ac4f90a9a490ab05c39f0b360e742ca847f2c15584e1cd839f0a9e122c215561187360e74280849101160fd2b07c36b072d583624395dca1cf0e6c2cf858d09fe12ec92181530df1439687290570d26439ab05c683089958267728ef1053a3b02b03c68308a9581629d877eac0719bc33889b2a5f309e497c560187360e7428483f8abff184c10355fd8022007c06595fb891a52e2afcc0cf1b7557de199853cabeb0a74af9d5ed1fea08c47ed55ed8432089481b55eb8ea21dfa424c549109157a623994b8abcb115ca5cc39b073e52e2aeec39b073a022428483f49c5f1204aee4e0f87360e7c2ab8659086537fe7078e2f043e37faaeec39f073a51d2a59c39b073a52caaecc4fd097521260a1818b109148f61a4923cabab074c104523d828648f2a48cead05563aa2a19c6e7275f142c188931ca72b0d948aac1d305d5102606d8409089d11e623c91549a43153425d4d03896e0eda662c60528651dae27884ac8ecb1d94288876a998714148e64cbb89ea4e5265bc54526e532d62a28c9383162f42644c18b01a21184641d3af0acd31fe2a18c69a922159a62ec7e311824f225fbc861242a57125e4c24d1a42102c5e48bf718ba330c6418221047632d48a38cd098bb0934690840b17922fdc62e8c89043608d463f9147192531761268d2108162f245fb822d0432340c8a38cb697930c3462e8bc9198a32ea62ec24d1a42102c6308c692baa086c11a8c5d228e31baaeacc6118d208cc5f954d999ae32fc10d8d0ca86b002400580e897df13842678beea30f07140e18340a28f0264a6c4d3d8e1a575269cd25b0705340e6818cc304623222698c4ed26e5300664d8cbf0432335a5fec6bd03792fde6918bfd1802)))) (q (q (ReplayFast.packedGroup 6 0x18401248a189e2126438f8ab5112e22844289241079e158a9bfc48d18ee022428484f10d96151cbc652c7a766218c1d087cf23ea5df421786390cba5dec3b24c7795fa571c9638b4d14be13d42a1818b2e5a2184431914f0f9e5df49bf8b4f18ee567459a84651eda11d45a083bb2edd56762438089293b5e3c08e537f95fa571c9638a5f03162d342a184f52e5a218c3e7977d10c2453c24681a5019a021c08e52c7ab8e2bf438d8553258e52749bf854b2b3a13dc039973115e62d5c366835706021c1c9d085ef1156226431c863f23ea102c3b380c70a2e28dc1dd97491685567659b84f500e65cb457688650d9a51da9bfc71b293a4b1c27f95c715fa5dfc53184f50a8656744328859105a1c1c52d85ef08ca4a049bf830102a62922a4ec487293956762b1856108ae527452d52c7ab8e2bf438d848d293a56742a5967509ee01ccbc88af30d9a0d5c18092c70e0e4e845ae8897113247d43b3851710a20ee41dd94c1a9822d0abc8cafd2b8e1c6c246949d2b3a59d427b854b03165cb443187cf010e5df4092573189ee5ddab3ac18b2f122cdaacec71b091a52742a990e7093a571c57e977f11e213d42a1870714b601cc52486cd06024e84b94889708b2485452e97910ab6100433d87570a7a59d49cc81930322018c272959d004952768d4815102a65272b5fc65d04c15276926949d2e6216f4b5f57938ab61004adb95b90c5e14f4bb3d52922fd5cc627f8553093a46a41d480892e62052c1fa84dd2316026c2029766a7374c040be83f505fa4e6abacc1d32eb15e469058a68af1f03340d2578d8e0e18543cf578b8b8a170c921578989ea488cb9657878d9a4e82bc2c45b2f070eec06c87a8af03138c26986152d855dfe57e8a60aefb02a4063819f2ef70d6420553818e0e4e02bbcc4f52eef4a14b96576f8e0e2142a68c5910ccd4c0ebb788a0a5af14242a184f529a24b5cb9481390742115c981577389321b342a184f52ee55dd60438124aee71c1c18093a12e524b5c44b83cf10a15dc63839728aedf4904b84576d8c7237fc11582371fb55dae1da842ca25b0d54896576988ae1a9abb3c487075210b28cec06323395d9602c8024a96b13c4a5a5763891a0492bb0c381264a067abafc3751ea55d76a7693ca852306441485451a8a210b2badc27b04fa28aa57ec30315f95d6604381852eaf08240ff815b29615d56042814f02f95d4e36485ed0e412bf6b9e8afc91230c349ca46d58daa22442fa575188ea1022a6dd4db03515d3e246842eae9b03543ce574b819a0364091848114f50ece1d984c0a68f4d1c3b25749880211d421857478b5a0742b74d6e910c55d1627a97438606540aba0c78506ee0dd47b257118a0a5c42b9fc82b07014e6e1d0939aae7b0c347ab457b837a15ec0e85717869e0a041c0571583160d4496d570f81ca39923d4c66f0f5154f6057819e870b0a0c1c2512d8c7e1d921d8c06101bd01461d8912d2a7255b4028456b8ad619ec23e85250a4e11342718792a48f036413e924695fb5c5ca9e8afd16625c3cab18b22ae1f5c5cb8a953dae2e54f455d8303274a22fc92097092e1e0d44528570989ea5cb2857c547215d54f657e97172e0e2962a4ec3a90112527257ed71715fa1c1c181973d164613d492d83832e122c6c883953d10c15c26b8b8afd06065cf459184f510d21b2492d83830e0e154c9268b0527022ca4b63970913e55cf6b8b8afd2e2b45c42a78b050ae6115c245847113e65c945885709891a09d4557865d018e10c40928121080a100403c80e8ac57153c238962b27312bf6b8b8afd2e12593627a97152e59540e13e8d38a61b45fc9864afd8eae5c5c2ae9503283645c4365973d2c9a2bf4181827d0e0e45161c1914525055cf62a786c9093a454cb0a848b081a14f40c497372e770c0c95e573784fa09ec4f755038e3644fca81573588e215bab99d17f0a790f861f08864ae2f591455d83052e665cd427b97372e2d5ce615392598e0e4962b9ac3052e6a13d4b9bc7072e0a0a9c92cc2f7102649048e89258ae6b1b245bc924d29f55cceb228abb060a5ccc27b9735069221a4549573589ee5b6c8a2837eae67591455d83052e660d2454984f510d35b6c44b886911415cce1bf8823229e06ac06680d92e6613d492d573396f244945c9572f8df614dc293930907665cbab98c5370a4e49341d493092e5f170c215572d8a861592b95c5432e5313d4a7047a98d4e1ea4220572784fa4af2b92c0d12e4713dc383955303554bae97588a2ac8b0d2c18296452e43144c8e0519f8976467c92756cb90c2203c8a796caae3f4b140cf571d89261aeab8dc5ef09ee21641ef84c925055c660c592daae2f5c2c549571590c221b48a7880f10565b2e18196caae27222c3e95711892a15d2b87c7050e824812b86c6cd1ef55c2e1a49626ae132944b83c3512c4d5b2e38396caae0b13d418194c6ae070c044f2569b861a5a6ab80c1d304c15bfe70f8d9701da39fab7ec08d299d53eeb7e94fb16455496284808d061a074ca1b961d05e635f4a92542585fa509283fd07f1df60aa47da56fd853253ec3678ba2adf71bc436f85a4956b13c455a56f98a0211dc2b656f786764f2ab7ac3452c7d5bce13a837cade309ec08056ef8c5e14f295dc27b06064aeab76c6cb2c2d466627c9198add714041e0847707e9) (q (ReplayFast.packedGroup 6 0x13dc52f88f109321504b198149004a048c06e8a5d077651fcad84bef88b64b9a559c5452256578a3cfc6c910f505feae3835d27da586c044848702fe2acc5798b4d0d9e13c49d088990bf64bbc3cf4ab382fe586c243808927da571c1ae84f50f3e062c2a2856510c2453c0448ab3034905feb0d84872c1a142404495c706ba0f3c0bf92b112b62fba958d2b10316586c044848709ea15142b2886110c6453c3e796330272578c054949ca563586c044850902fe0f3c243960d06ba23c45f7d633029e0c345f792b109b613940ad83fb267a00943038405017e500404e811ca737117c599479f8a12292452f8a610d9e0c0438384f10a82504c3cf81390bda4e6a96bc74b156a52ec96b82e502f95e3e1869754aacb009420280bf28a14fb6ae3835d079e1bcc27f95652c360224b068487249a0ea436483f527da0f044ad892912be254447884f50e0e0c0422f854529c1586eae3835d166e13d49498a5aaacb55941e7835d2f1e571c59b8b3f09ea586abc7c48d29724614ab2894aa347468c958527d89b6056c93e486b89ee21aa897d12f220d5e36180971aaeff0cec0d6577d8d924e82b0dccb714b521ae8a792152c3606b43c683b907760334334886b168550ae269942aa52313d4948417f82b205240bf577b8cd62972b9cc665018e0dbcb80553589ea32da890c47b22414fb62ab8487011649341d486dd07ee181c9f6860ea8ff214c43247978f2e1e529edc45708ea2d0c973c2792f054b0e2009528a30b1d2c973481988b22d121aec35d230a2064943c707060651fa6b8c4ff28f612ec1da8024903335c48c2818b06ba13dc1e7973906920d34bbd88190aa21414943856f0e0e2cac23f9111161a4b0c3f183bb0a2e132a40cc819163e558c5954819831613dc98388190e0e2aa418191112542196c96187e310b2145c46084cb27b60eeca9a577b8692330c9899307163d4c4e3a59312aee71b24b6d5739ac4e4612902d2052e720dfabaec1312e97012c0ab573d86ea3d6279ec3751e79204e4098f56ab3b0d3493741cb8b66072aa9dd1db2dae44543bc518586ba0f3c8c2973d2a765674ba583052b8e2a543829283112e48548f7574bab8e5cf46b88a50ab3b571c547553b810e330c54785ef2e96294418287072506228c415953b04fa031c092845708ea5e0c53d553baa7656741be574b8bde330c480890309ee1bcc18696332eaa052454284990e0e0c0c51b83b9077629ec23a840108125156a2a844eae7b0c0cb9e57438186046ab9ed4c106ba13dcb9e8c7726b15cf68c2973d14a5340e0268d02ae770a0c1c0568d847a3d0aae6c829248256aaaafc70725054d662328568a30b0c0c8c248139e8e0de47b147c38aaa1c143a8961b112e1c9c39185ed0d92490c92786590f020da43e182f903c65a3410147c38e0a204c40887c311765732973c48d26b24b9a8c2c087079e0d7427b9185250e3d1c13a974b0e0e28fc0d583690cb61f74aaf877aa30b0f3c8c2835cae1717341db5185810e13dc0758f471aee46142f69464a30b3d5c7b994c703f207cc7908f25005a08b402b806d0f561f9c8c28868902f1e0c40b547fa222521c9414f51a8fe20a2448c557018e1994ba4435dab8e0d7240cd70b16490a460a4829086bb0d7444880891ea25cec18188192c4e44441a4914f163e208c918573b8316142404488192dce5b4cb9d56e7861a5d62a81c0db22493d461ae889106063d4454792311046453c0d580cd01b2449453d4f51811220626b8c3032e792b0e27a975c86bb4c1c18183cf11220d7427a80891586206624994fd0c2a049421386ba86bb0c0c1b3829909ea02243ae80eb061a35c47a880010f5620641ae925b2dcd0146284815100a12b0ea60950314a522461e7974314de1c1c181962722220d241a687dd15fe2b0c42c88110de60bdcb40828b0e461b24448575d904620a490a92412eb9471e38291c6ae870f3cbb9937d260e13d4ba18a70aee753049838a4aaedf0c341025739904a1f3c9795731a44e4a32b3ec659091a1ada943c551250d59d63649198ab3b29441a38a3eaa772a3c1418a3ea7b71c143c687270cd24f6aa60c30509ea531cb9c8868a8770334892537f9e7a3d629bec367241d4b5e97382db241932ee0c5972698ef21b44159230870b0d1c1c24ab58e964b9a559c0cd0245228645097292a76225a1e7d5c715fa0f3c1f2cb5b260e299a1e7cafd18ee126436584f12b8e0f9465d8b570e0e0f3c23a848716862cdc1dd85ef15650f3eae384f10d96151c24c92d7166e17bc38f8ab5112e21441e78f6ca5af13c436585470112142496b52c78cd64afe3438f7899771c6c63b84f10d96151c25291071ef6218c37d85fb28764afa1f2c3e52b8e31dc27886cb0a8e126457e848d26fe32ec963870726fa225c42393a1257e2bcca1dc1392c654df690a885124160ee41dd94c116b94d4e0ca8de6a58f12340c586cb0a8e4b1c88352d78f3e17b438f939b113204e4b3e4cbb87ca571c57e967487cb571c63b84f10d96151c57e977f2b3a298c96b8a5b08ca158465d8865027221641f2943b26f94b5e27886cb0a8e121c04485090e0e4b5c3cf82fd0bda4ac455a84e526a55676ae3977f18ee2bf49bf8a5b2b3a5dcc524559d891a23cc47886cb0a8e1c1c45085ed010e0c34b1981250246081cbaa8149017e) (ReplayFast.packedGroup 6 0x4b5641d914f25a90f863ef83e1107e130c22057e58ace143c48d57e38a86159ab44d75110c25a22bf0c017003a037abefccc50e75449e37484fd224d53a627694e8a85313b4a14578189265e02b40c4f52d0158c62849630abbf13dc429557d893a55f2052d5df0149563614c958caaa71174aa954e589e2539244ec1bb11395f7635c841b0d652286279846701a22282bedc4030c6d5f66372924cafaf0b4cbeac6c30dfd3a7e0728e9ea4f7134493d57d38cda5efabe8c66b2f795f3e88386712f7d442e2ae910aaf9b17948d354d788d65334a6b8568ad13034423097c70ad2144c28784c30352500cb4443b1813e0ec2be5c5130acd246e068891b087d495e143925691430eec45054d7898a535abe4c4672b555f1e23085672ea22182be2c65d090a10c2be1c60307870f0c1f9536388c20344279927307762184450883b26c55f0617f94c6a94f47041bf851f294e2092bdfc8612f7b453c90a878b0a3e069abddd21524915ee62e586feaf6f1d041a582ff240537c611b8df0af6b1c4c39d57b38da244b2bd8c0f10acd5ebe4308566af5b48dcbd5d2270acd5ea66628208af4f1704bd2c04b03c15e8ea78969f0f015e862e186fe876753bc1d981e0af3f0e7c1cd8432af3b1d8c1598768ab871d043b44e7781b2570a6e0cdc101f239dabcdc4a309420a5abccc4d7089d5cee1a7973aaf2f1d04bcad5c5276f22fc06c93b6a7370f1c227456388be0364337856290334e6c40c8b38a73711949cd57918c7e1da2bb8c4fd24a151b6a3688be8b93172421557698032007c1ce80df089d5d563048734aea3453cba2c0d10355530604694c0a7b70c349ed56f1819e5bc2a60c5092a56060a1ead4c107a95bbe0e982e8ad9735f410443d5ae8a0f52b24c3030705591e0ad818296132c2422f8b16ac371014053548d893e5232abcc2271fd155de13a8380aacb19ec9c9552782d2081aa70c46b0ad1523ea4789f708d62ce2a4ec433085e100424b548f88ce11944ff547f8a8646e2a3ac659090a10aaa2ac4a10df949660e2964890d301f489946d588ea174e20084508a1b19943c043d589ea21a418192590d7a496cb2687072d96159488385690a2614340d387dd10b2214c39383d50b52174c36a5129a2521da2a14c54109515096337905aa82718fc86753ed880211cc21853db811a44ca9c9c401291d1e7e24e855b080211ccadc879ea5a7156c9695381a29e591a1dac3b509751a262ad840108e656e434486550c921022986c31307214b9e06c8a14a5af431c3af90eea563108420b844ca53320bc439527f8c7e0a1435451858d961c7a895c40108de5202885c4010cfe1022450c7df229e20fc4309577087921aeb3988608f871e4c334856387c206a4289851d0ac650a421f479fab6e5bba204c5a50c5e49fa1f0c7df229e20fc430957887bf10042399474839b10040e643cf822e1aea08ec087023909c62ab929882ff11641f095b0823b1e7c0bf84f72b8e0d741ef8af3023a2d3436787c3274104760bf95c706ba0f7c2048b570bde1e7c579895b12ba0f3c2ab936514c2062c38383012506225c44c889f229e203c3e7888b0ea221ac09c8151114206b417c80cd04e209a4bb4811c9143256c4ae84f70152031c05f840b004a0d4c0d0850d146e0eec5a18475258521ae27f849d0976442ca3d8d71076a1384986440986ba571c3cf83df15e605fc27b8409169a1b3c9d095c706ba2d343cf8af30f8722642fd92ef14c11026246835d2b8e1e7c1ef8af312b625740bf84f7079e155c27f9365060210240a89775230a048c05f8b5d004a03743e18b4288134d942469775017e35c21efc79f02fe13dc1ae886b07be44ac09c8409114245062329222a2570f7c435879f02fe0d74a2182fd270210268958a6287bf21ac3cf817f09ee0f3c2ab835d09fe4d94204813902a24ac496b88f311e20f7c23a84012a52009405f9140a5af0d740bf84f710d64d941e7840902720544958922383161514911856287bf13dc5318a4914ba1c1c2f7830107760f7c51b88650a1a1582958c45708ca2064531896112be10045599529015200948a0c0db023910269b284ff0aae510c980925109760bf4364839b08125dc42a288f122825d446b8514189ee298c52e87070bde0eeca70850d146d102627f84bb0736115c232881912be10246b8512b95ea44bc5a748a194c6292452f846527252066232881890d705fc27b848d024603349d8879f02fe13dc1ae8a490e0e0c044358a5f0932150436788a1255521ae1ae848d02460f3c3cf8a49060223c4bba80c5017e52e40bf84f709fe4d948c2802514d2037452e87c387761f0a3cfc087079e1bcc0bf85572b8e0d74895879f16ae17bc18696332eaa5ce40a4840b27b6571c4ad895d079a5594ae3815b030a13445f78b430802549a3cfc35d079e571c8958a6103161bcc5a685490e0e05fc27b85570cb24b5c5ae963310d604e4423879f095944ae0bf84f722564a4c1e786f302fe13dc1ae88f314be23c45318707093215042b0886110a20ee41dd8a5d061a58ccbaa8475080210240a49454a2570f3c379817f079a155c246865922560474217843108021014074914110f544ae1e787070cb205fc27b8557015244ac2a28ab30aca21ec09c88650d9250940be512b818a02fc1ae83cf0e0e1234a5c86f302fe))) (q (ReplayFast.packedGroup 6 0x2a8ea7b820100b61e6a50fc02522fe59da329c653298528761dd845d01a22a8a50dc2ff238527ee2a4931893d7155c332887a938f142c18c92ae82f30d24ac0416582f2059427446478c8e27ec5038a1b072627ac4e38a1f06e621c450e8a178df61b3486e49c7872627ac5038a1b0c8e27ec50b834506c628744e397358e821b342a58767115248549d24a17872627ac5038a1b2fea285c5038a1b0aa25cd250bd791142d5fd650e86fb0d9a434c1ab89c6af23191cc1b89fa942f285c503956314350e4e32389fb06160d7c1c983970c8e27ec1b98a1f140e286c0d99735aac6285a1c9c64713f60c2c1af8a0714360e4c4e381b303164a4450b56cb810a053c0ec96caa6f3153cb9a532b8a960d64bc84c778aae4bf2503c64713f6271c63b8a170a8a142c8f18a1f196e4f942798861140e159c22b808d0c2e4de4bfa52cd8dfe1ce263bc64713f606cc90c4a198e1e44124edc1570305235682683872079191e4ed8647143e271c46a8a1918ee218443692151056481c39f920313d60d9c906520385fe4b3263bc8d51432276cc2f89c72406285c2b2928d09e6286c5038611265627ac507c2ff30b52356c2f8647143e271c3869203142e47bca3688bf08ae119422f9241140e283c94685090782286c30b88d3811a0fea323c9db0c8e617450d46478c8e2864901985f142e13d41818c770ac9191e4ed920330be285c46a88d330da1c443238a1b09ea1594432886d10b220acb6d86c90ef661be1a29866b0db276c901985f142e4ddc507986f143613d42b28861229e559a901d85f142e15144e349dba406276a9e1c4f5278561562798f519ea20e02901d8551439276e50e986d143e1d04c2f8a170e1a482cbdb920306064a2446089eb05fa286c279882b140e276c1c0586db0e22864c368a1cb0e3617c1bb986f143606dc57e586fb0be0ddc9bd867b01ca283cc35c0d9036e3992c2ed43330ba27aac2fd86b143a617c50d9707138d617ec358a1d0a06617cc36c27d3032271ac35c55130d64c8c50c8cbb138d61ae18182ff14364bf44f55869af7a208ac33c30306fd61969dd85a4b0c70c0c918586188e2174ac2fd23514314816386920486f70dec8dfd1bf2acd4dee38897fe93b7142c2a188d511a6185c046820903a6276c1418a191136287c90591fb117e1b24920919726f6159ac2ed1e313f60bfc4e3985b8692470ac2cc319232d615e1889228b0ab0d444e35853869648ba9f3c82324b6488490a84c527cd176e3be87350e6e176c3a75851a0fa3ecc14e83172135613e0ad807d226161368678fb33097089480053f9891219642a8877f0ef64fe429b85c8b0931544c23c65b308b1d441b4877e90735ef441c47e185fe1f840d3510989b6133488458438caa16920bfc4f3077605fac20c5bb0e69215e06080c900490e661cc8856b07f1c443cc4c9d8af215fc64e507b884e13027d1c5bf076d3c7e1ec83a28aeb14142ba446d8d2210e4236480585520ab478f457b8fe64564402857a9dd7024c773c62304193af632e842e9d733ae483d8ee7057a0a8c7754eb99d723af47d882ad1f3d3af615282bf1f453ae675c8ebd054e3b02773d07b1dce0aac77b507b85820aec154907ab07b03c46ee583b8d262f52c1cc69117a9073e2d681cea56f06c495b518b8a12462c012807d07e960de0d992b6b06b02242848553075246a4243805107ea052c8c580bf27895a8638696a0b06760cc15a82a920f160ce779829d1dd960c60948144b05f3acc1548f4eb05b60b4c178ec3054a3e92c17c2bb05463bb2c16cfb31df20aa483e582b9b520f6c860582985aa441237cc5bd0e561be2c13c6970d3a43f2b18c009002a055cb185825837e070418981fea9bf13d4a6f55e38a8a578c3e788630acd60860d79820ae571b34b95582389ea4ec2641c18b190560861b08396a51f06bc044928eab9316ac1ed80012b920e8a8e2c4f50bde15848e2871eb03f510c043916d03fd6076251849d02ad55ee833871d20e14b4696890670d2a417a968c6990d2e43aa3bcc5552af64b443bc4f9180aa00a4076806e9be33e446f852dd89fe4b72c0dc8b32371426610985a4a0ef42647d1907b055e41da84cd81b1f620a7484c581b85360a8c7d5581983160d44936581789ea15a2c0ac83b242a1e22b3ac1392ce9604e27f8553233d5d56389870f0b4a474cbaa58118cf650fac07c44d08a20f2406f580d8a161cdac05c6ff2bb21be27d7c09101693aee75d82ad1f553e467d78f91045a08bc71c4f919f5e386411c8f909f5f08ec11e82311c2137c67d78df11bd608fc7c84df1846a37c27d7cf951be608cc7d758098e9648eac03c70d05f160168a791cab007221c447883b2482159c2b4850f098610eac00c5550e961de2bf2cf0f216e0ad47e15357893a5f92449d35711265f9625086feaf97185c8fbc08d23ed4fa61bb811c8f13110421f84c927d1039e0738789117622fc42991d10a3206b2073c51f0a2e039c0d652d588c24b5443097cb2fc95ffe3ab8792affb0f6c1d157fb848e59ea031c05f00c605cc274546da8da52a2bfcc315072d5fde075948f166e11a45ab57f5862e574abf9c5550dca4972bf8d2b524155fbe0c5926cafdb12549cb57eb8e225162976c28725da53328f4c4c523d15fa63159194a45f0bfc1bd4ab5a45e2ad2bf3d14f0355) (q (ReplayFast.packedGroup 6 0x2abc1a48381320b5f9c13697bcb20763d456f8923220e159456b84f3306a2b1ac80d8f515be29142a298ff10c2441c2b28ad709e6054c8d48ac6b1ff1f6452258ab82a662aac7ec3d515cd63ee9e89806b1eb4864c7a81b113c163e60a79436b1ef118cba258f5948a062c281911b158e63cc56683bb08ba034491a8ae52e8a2bac3888757157963ce2819594b1e30234c5957458f125d12c77c54f08e215cac75c70d0f194ad695a878ab0e70344c3950038a9e60da749ce9304ca400ac74c47f313955b6ab694eeb1c71c1caa981aab1bf07040df8200b19b0bfc1bd53e389c61c3c9f14187830e0d0aae5c5472b9560a636198289143034445081aa8bfb1c4c2fe873ab1971c4c38786bb269a1ae28bdc74d22f560fe0d78396a87306bca1c57ed8ce618dab85c4fd0e75572e27784acab47121c218541d8e2260fca0e87949f933f24739826f1fb955860d897ec8f3f154c3cf53c7ab761b942aa95a3278d54562449386943b062c50e518989ee554a79bc5550e965582795c6d924593ca62dd86ab0ccd3c8e18f8321232117c62d583d70d2a0e8c94c85f09d570274c0780e49adb015401785b107b23c7c07a95ca8da713fc9214147a8c2574a015c02b043e3d1a015c1471e5600ac79785b131d23c440fb81f91ada3c9c79987a131e5051ea8a98e91e2200ac79785b1028e0f343698639042e633479398cb008e634479b934f0b823ccc34e871d0bf221cc41786bd011a35b23e5c03923111b4e36982e100723aaa015d8e91e22085c2e6804f03c23ca4795802b1ada07b47938f23046a1f2c796402b9e523cacc748f11009e085c0158f3731a25452794d8e91e22013c10b85cd03c20b5ca8a402bb1d23c4402782170b9a051c1e686391e523c8c0f798cd1e4e3cccc6582350d3a1c7479685f922da21dc75587af005663aa794d8e91e22013c10b85cd03c20bd479482cd2a2b3cb411a8f26a00f154c96e47cb859a0bd479447a190e620bc35e46d385c20b8c7558f370da6462239ec5532a291b4e1718f37094e0b3416b8f290f423caa0a3c21731d23c4431c98cd3196011c79382351e5a634479b85af31de35b40a3916d0b8217347998f2f07b61a7435e883510ee63ccc7185f88d7b00bc8034147842e63a47888639319a632c0238f27046a3cb4c688f370b5e63bc6b68eab005663c4797970b084a12941d98299059a0b5c7948f2b02521af40a387cb05ea1cf479186d303de637ac78c02b042e63a47888639319a632c0238f27046a3cb4c688f370b5e129cc788835106e21dc3d898f31e561e84c758f2907b60b3479985c1269d63ce0f581f91e463ccc2ea83db0d3a17d2c78c21731d23c4431c98cd3196011c79382351e5a63448b78f36b1df63a47888639042e0104c668f27319607b479182691cb2041ca1658ed8026032a5fec12917f963ae038800100aa03aca168e58b1d3089479c58e7b1ce3c4411c8f2cb1cf089c1118f18b1cb166437f58e38e3a3caac70cf7b1ee61c747ab58df8e3a3ccac6ec9bf0d9a273ac6dd8db1bb608646ec58db845e087478858d9843a3cb2c6bcddf0436376ac6acde71e8e087479c58d3a53217e2258d16d05c6634437f980b096255b2c68c2e329dd633e0f6817cb19b633411b822b1e4d633679a821d1e85632e6ee8de3043e376ac64c0873165631e068818b015e0a0408098c5b00a1eeac61c1b1023963060a991988f131f8c46087df107e03443358788a403503419d9200a7fb141c9fe58bf8b720e9489ed13d037155be03080e2aa2b013cab7436d86da5452c5ec4693177509c06797e70f7562e6388931d0e9650fc36b873b0efe189466258b38a1662cac5bc087023561ce3869872b16b0eec22e8440a75319c49d458b38632061297bc50b25ed4bd638892f4ac7715042a18b1aab9b57341c14cd3ac76334cc58c6930d3a34ba669ccc10ebe334ac57c34d2de547f636591fcb15b1c44a0341b5836a44fac55c6ed2ee162a68a7940cb14f153c238842ca49f185cbfe414d829a493ac52c5550a7951be28285510ada1b94add987f301a1cd438985bf083651bac51c1b123bd628628583110305627e2ab8665308962760d88574b137062c1a8819f31331f643e6571fae3e46e2559c13901522acac4bc30b2c1d62560428182ade31bb496e5151a81a4544b78589386ca5492c48c1b306160d7cb31555d815e5572551c1d31545623e2768894b11b021c0c1588bace61eecb7858898d921d92c43c1592451621629c8529090e0eb4062842cb107100489283c1085a041c1fa57fd8a0e0fea803c5ab2ff936ce6d990f907b6438a6c0d00707b63602c34c66d30d248c2c40c553075210aac3fd13f02d64662ab9c7df107e1f741dd80d92ae6110ac3ec08d226161ee0ac814930ad61e67c282570815497e1b3925eb0ef062c95e5875853a423a3d4c0d30f5161ceaa981acb0e309ec514561992560c044b24941ac3225026b7cddd01da35ba02ec15b00b961b6b818a00b0bb6174789585f84563dfaa68c58729a1617679382231bb9262eb1e8b6516a21b4457b49419316250436889b6a4fb056493e585b88024e64c0784d703264b4a2edc4fd0aaa176abfad1b313f55e462ab809aacef062c93154c3a1a61c748655319857a3e72839c2a720ed3e7e83982a1056e3e7a839cfa7055641ca957c37310e1) (ReplayFast.packedGroup 6 0x57ec1cd8ebd12aa006433481e90abe4a7c8f18181123a25a44bd868904ea417a48ec91d247e23da48ed111229e2184ad8894d123a09d4c0c5915835e0c5c1ca565b86be596ac89d60d11ed640e1a895c292e70e6c1cf848b0a9e10b246ec8dd2b8e266c0c0960d12e611642799223121532263429902935719c474a48dd830226ac4cd890b0a8a322446e4e9d8316118406883e1034926ae46e818101a2006400f80e10b361654485818b281a1f7c41f960113561a14231866f1d3a62d42418972b22314241cd839d011a0fd2c87c6cb130d643606c8ea4b217031c33359098cde26cac83d6031cc5640e3378e62b2030a1c1c14f7188c2117c46d4e9b81a23a6a730cf711cc219ac9bac0d111c54cb69ba932cb1eb3efc7268223203161860688ea6b0b7479cae157d7844a32fabcfd0012096087c8674ebd891a031c75e56ad8aa6439aab5c4850cba62029bac4d32ad64dd2b32cd2129e25852b04c66f2a094cd63b391f5266958061cd8011073e007c2a792352236122427c9451085619740654fab88b2117c4bb895513653b9622c845f11ee25544834ebb9f563b9415082ab1d7557f6ab5943eabcb13cc22c9222a63341dcaf293191f3d579683b82b31f3d52e604686172c013d2615a8f48a53f25fc481854b0a92247a4b7c39b12de56ec4ba497f8a8625fa92fd5c7118947f617f91c09c1f57f470749898da247ea4c1d49b136526060c0845708b211844bd89712bba236a4bfc5450a8223ea4bed5dd11ed25ee0c0845908ae5794a59897492f30e6c4c495bb135d123e24794b292ab124ca59492f87362644add89ba923f0e6c4d195bb130d23ee1cd80110046007c00c80752b76243a468c489297106068fe897b11f606044aa891f1302154494f897d11a225fc50792fd125d23468fe897b24be23ec4bc89830e0a062c0d888d12c0b27848f7491fa3fa25ec92f81b111a223ec0c0895507360e7cc0c8287050225f448f84890a9e1974215525f91f625e44c191fd12f6141488887e31182482c996898092f347f44bd88fb030225541cd818b22221f6c3e7880d24be25e42a68d212c2a04e40a986c9125e0d2417f91b70fc20664162854b015208bc4c0891f0cca5e7a92fc18112aa47f44bd88fb247a24bc92f897f2866260494f897d2a9709f4c0c529fa3fa4c8c4bd525f8302255447d923d125e44443ee885909e21c1c181970713024a7c92f51fda3fa25fc0c0895511f60e6c0c58a0f125e48ac4bc94a58dda52928fed30711f53bc627f84ba83033bc44c092af130606044bf95932ac625ea778cef110c2453c88888fa9de323ec0c0897f1de24a344bd4ef789ea47f2778c8fb03163bc4c48927513053bc60c0875d2bc6167c2c686f712fe25e436585050022008c497815706ae050c1808ef11dee153caa555e38a9a439aa52c4ff29493eae7729609053e0aa47d54181abc65814008859f00461634b32897b02ae0c5cac981810dfe4ba2b32d66523c6260ab32d605292625e2af1d5e318ee2602b02c39b2b762604af1d1e313061d0490388bf2a8623eaacdc4ef0da22252589c459162555462949604aa771d44acd54b78cde2d2aa58c55524854d0632b96648f9716a41ed87caa26344c42849340a7af140c39953c78b965f5a9e2c397021a5aa295ac69f01fa0a22943c0ef1d1d461627785ef230935460778d5095cb2b948a2c39b2b752b9eb9684c527452b9627e93c6959b021c565c1ff29620822552c55725a5275ead883bb296d245e13e92b4922b123432c84778c261aea1c9c6892b261a242a8840b072614144eb82870ada115c23b818b2222283cbc1987724da1f7c17e8345111624543a8877f0c721a94aca866f15952456282855125fa565448b8915154a62e4c7b8ab088ef14142a8856d08ee290c566959514752b3614398f72ea2291c411943307060bfc51a4477850e2accb248a39104611dcba88a3a93af14142a8856d081603ac13d89d708fa2b340688ad781ca39fa566c40b1476283cbc18aa528ba2b2a4ebc40b1482283cbc18aab25fa2b8a4e9c669019a61821c9c689159a2b7c2058551141e2b5c4e986f307264c8c4ee89d725fa277a4ebca0f13a60c3488887dd102221649438707060613c44eb82f92d5a1c9a56fc1b113792b5e0d88acd8d122b1e282932c95671c1c181828722892abe3a5953a948b0eec22d866b2aa24f5a4f0c33b28192496238985a924714e42154495892a454a344c68915ce2b7c55991068d132b5cc7a8ac7148a062c5738adf0a8a46a40a581510272154c1d48aaf13c2249449186890ace578c43080a9229e4f1423791cb15991a2655789e115ce2b7c492892308ae11ac230918b15ca2b340c98688a78b4f148c558ff82a646a2c7acaaf13c22b9c56f8ab32f9152960a984be956763fc4304aaf948a2b9c56f98f5158e13cc557840b294a4ec4066831328862accc5b58f592462914c7a983515ad63d6573953115bd5396367870706025392904d7bd241152960d78aaf08152b9eae38ae729495e0e181987695cf153c282856d13c2400c20598f515ce115c244847115ca17bc143978315992abe5578a44b1fb13d4575c0cf27612abe57598fd31ea6404bf58adf155e2b942a2834932065cfe436827d2e7d2bae575990731fb63f4ae38adeb20f63d456f8545320621b441588613202))))) (q (q (q (ReplayFast.packedGroup 6 0xc2c1af983e91af123c21e930706e62374074848f0e36268c46b81af072a0c2cb5d970d126d235e46e83730302007c00c80e111ae034474b4971934649d44d4492db21e268a490c1d31af923762cf80e90b1a123c38d88dd2bc61bda46ed11b0736585421e818b01d2004401181b311ba263493a8991312247840ab831328c1237621e8181091e03a424c84f111ba0eec383891d90a6238e3ee911091bb13c40c58975268624b4c48927512ed23462cd858d11b910f6074890f11a2240c2a1848f0e360604008859f0046007c2c680192d5a1bdc03a86cb11c6583447b84592b622184431883b23ea036447b83bb0736110421e851b0ece1d8c48e8ebd091a23ac11a905c923b1c6c48392972d6e1a4c83248e3891e03a44878019003e008c00880750d96167c38d858d0dee060407098611189234607488d1121e123c0c0854f123a241c0d9925f2b8e45c42b880d121c52346479848f01d2234448181810e0e0c0c47187dd2acd238e487871b10b252d4af188fe91a303a424788f306bb593448740e991a203a41ae989f08150d76a4c835c91a30d7410b8e0e81d30d7446880e8919f14149fa40e9803e00641ae80e9030257ec1bb986a86bb123c0c088e3119e24849578971132e25841ae968911b525c649092af119e238c247859b023a006400f80e1030216544b880d1191125c60c088d7248e2312490c8e30b3616543408181003e006407496031ca9233e471859b0b2a248434088cf12e2123c0c0801f0032564c4b6866b023a038446680d11cc525c6ac98960919f166c2ca8681091e060400f8019119e4fa407088db01a2641a467c3770b361654340848f0302007c00c811d01c2446c1bb811d0e365adc73085ef12ee63dc4674921a65a238e2478f7123124ffc4dd81890e0e069c18187dd229e216441188e3120e640494188c52c2223da471c48f2312238c7b893ff287226ec0c481a70fba2164490962712e20d1427b9773301150e618189bb03125c9a9ffc99712064ede0c58e9586065c9a471c8e31ee2265c48391890aa21d740c0892112e24adc74a88db318e3a6ec4f83929243446c4cb48e38b3616543408f71091e06049db866b1352248488d848f0e36060400f80192d6e25dc2f7848b01c2238c0688ea09243060424789211ee2166c2ca8681276e19ac4d4871b32225adc4bb845b0bde630c0c0801f0032038474d88e2a76f4edc4d4911b0e365adca9b8976a76f1c149db9512a3133dc4490848f030225744dd81890e0e4624ae388cca313472c88d918912993dc62478f71260e241a7b8c921091e13d40c0845f07aa488c4794921835e24849578f7103014f6605781009243166c2ca92af0d024f64490959313514f66ac989969243564c0c0866b06c6434400f8019321a0384084906f1c9e08cc4904f719ee2238cb0192d49ee33dc4503536b81b2608a923c45f0a8a5eaa871c91311ee19ac9234973a20225cc8714e9588b6117474a524787764f6445e883f088262d422d8e95ac02236a41ec83d1176291263bd24305ce12ea50ec2d105a613024d5c4a71bad25ce2538f0c923f0c4ca1c491d8a9e4dacb0048ddac26642c4b9448f91ba24740c0891f18ee3a544b687112ffe26ac334848f2ac223cc4a68a1d11993a56801891c98ef24742a78c769cab03647314c7791ba2474281856d091631dc0c0891f119a034400c801f01c2247446e949b0f0a06042cd859512c21a043358ea498ef60dc48e49bb8ab20e7c24f855127fd26ae46e859b0b2a1c444c4c6852ffd260e0c581a8925f151c4c4491f830203641bb88dd123a166c2ca891f125e1c44bff949b0d0924be00c8595003e03a40c0859b0d160dd44d58912923f060406c801f003203a41bb891d11ba166c2ca91110fc6230448f920b125e1a2c1ba8e950cde260a497c8dd0b3616544dd491f91ba166c2ca891f125e26ee38897ff28b21a12497c01f003203a40c0859b0b2a1a2c1ba89ab1375247e00c8595003e03a448e88dd03020e6c008859b004656ec2a892fd02ae247c34583751356395449781431291247e48e88dd293657f248ec91d11ba060463b89a923c62574923875d123e240c91e9433126d491e8f1895d1346240c0c58351248e5fac4cb4c198e1a30648884c77923a31dc99b890298ef247446e891f1346240c0c58c77126e44443ed87cf13f60d4c490d89f124126261a589888f13118c3c4536380563d0a7d5d8152f5d3b96bdf95aa940f0364338898187c206aa48ec8dd1dca24740c080d907363eac47095bb140e2604be788e2930324741cd8fab11c256ec50384ed0ea2060438887c308be26027d5c019123a007c070855f03020364bcb88e329663992772c18111ba24742af8fab29664a7ca5c89131d3a6424772936312ed52e60c0867125a952ce8f181b69f57006448e801f01c20604230855f01a6397c7d584e72972516424b4fab8302034c00c891d003e03842ca859b2b821a2c731866f0ce226cc45089771dcb1214a59492781b206a248ec91d0abe060494f89271dca244c3868fab0e8252f427999129f57157c94f8d3111f5249e48e8fab322e26ec497855725fa627c4a4892706a65222c8bc18b196e48ac279960d12dd3eae2af929f123a0604bcb8fab2f570364641523f8aa657624bdd11108be5eaa48ec5950b361d5ca1e8685091a) (q (ReplayFast.packedGroup 6 0x1e8a058c007053202c416682cf19320874aed87e50fe234fc10e8eea8b0700cc0188c38859f001c05882c7059e0b340e2857b043a024c05482990a62128424f849d0a4618949a58c530062186c68f8c8d19d234942c197470e3a1fb43f787b7106a20843c180f917ba45bc68b85c500861694a2885cf079a17da3c1c0310169186e0e2934b043a024c07e8783191e186caed47a38636339a3c1c5830f064b8c18d8c8a8f0703f410e80930c371fb43db80b48b0716b42d48c96816302c462945818b4e190a058c523015214c405884308aff080410481df80b64e42058cd27000e15ec05881951a1502c6049803101fa087405887b522b207149a580a90532136426681df0afe5d1c64c82c905a633c439d97651a9115fe0e2934b1a69077e0e286250416128424f825703be16942f2857d84c632c2003c00719c115ee1338d44841b174438e9172800f082c29a85330516001c1a28340837b30ec1338265189e513c60841bb8942127c9a641298c7218946384007800e06ec09481bd2f9e0b5c1318ca2837b098c63e4129800e08740498299038e00cc1068129037a31020ddc007043a024c14c81bb0af631046428031025208322bdc1bb043a024c14c81bd006204a41068265182a513c1338c94841b32742bd820c837b08740498299188630e416d803318a216dc0e887e50afa5efa0ddc0070376310416b8c428377001c10e8093041606ec0548031025215fc40488070fea099c10685810f46014c0de81eb19d915fe5fe81eb03a6076467298d119dd15e65ec82d717b506f60e085350a62127c251944f014e508a003c28b043a024c0dd829905fa15e42be87e52bb61e0c01881290c362ff40de85830afe0bd410687f3000e014c9c8985c8c37201c3fa8ee7041a186c1318cb118e3128424f81c10bca16940ed82ef0b8632423c1c7830af1202e2f285a48f070bd461d944f04ca30422bec7f10f060834132857f04c606f40948c11289e30ea2bcc267043a024c14c8c4f1a0a04a42bc8c952bb61f943f88783041a15fc0de4579843a024c250849f037e0b8c6a18bfd1016201c41087f51dce08346388d370c3615e42be82630b8e09442d28cad1a1e177c1c48d2f08161c7413e85f2b0bb328c65782e318f960de26d8182afdb136c2668182af9f098c65057bf84ce313abd7c5350a6630a2bd5c7f11dcd5dce17a8caaaedb20d444088770aee17d2bb4d2990be95d9638e8a4293b7127425184db099a276aba5c4d7099a0fe420e83faae4f1274251974aae1b0f343e4534b8bb24d2ab85c6d10d9a2b52b5fcaad0d962a9a9a5c4a1093e16ec9a556bb8c4a1a1202ac05501e601bab5bc5770be55abe022981cabf71dccafd56858a6212742919450ac9b00f424f84a3012a5d92b09c4cd2d09584610d8e389fbb085c11a821f1c0245b46e24e199c323f746fd82291c213f7611f822b1fb9386670c8fe3044e41126ffd76d1bfe08747fa5037aeda40da6f9cdf3045e08dc10e8f869be737a46f982191c0937a610f82311bd1582e11782371921581e15b9874ac07077c17555fd83161d0490055fb8b864d5a98cc019003e037a83bc3192ba51e46271879108993e7e18c95e90e7532ce6598f9f20ed41ce00a801b01bd32ce839931880e300b40e48cb300e157de2829594abd31c441ba55d1866a57daae4c02901f601baad5c27b04fa2882ac5c3d71e89387670e8e12aadf636cc2e52e7819e4b9a9eecabf287d4f6614293d8874b0f6c1d249dd890a121c4ee410b812a042c223956e8c83169c2e8864127ba17d2ab0c02f2b913d1601d8f44983f00a460f55458a96640aa9ec09f2d5154de3aa97ecaa2700ecc5f550f835e62da55ad47515693c7e2d88f1ea5c708bc97153ff8aae4ffa44ec22b11390e9e2dc83a6a2eb091c8ba53d78e224f5a5fec2ad17f93ca63128f28a97b041cb5746f98d7e1be2996c39f26592bf63ae8afca973581c07454b3ac1603a2893c553224d38be71780e8a6734ce40745475abd203a2a1cc27b04ee102a885c67d221535c62a98d708767154c1d953ff86c6543a44ec62311394dd606396bea6b3155ca3a532daed203a294dc4f326b1497e0459544874f00ec1d347878f0e4a6cc5a5247840205d410151938b0e164c38986052e161bfa8c4c18b2ab9440e14392bd0706144c871c829248253327b8c34d2a793d2601e942c9e8b16e4a8e81b89e8316cc8814e63846208dc6ec4e6185520ab47e143b58aa60ed2560cac120e139568f884969c1f1624c724dd5ab163b0a6e4cdcb1baa0a846e44d7d8b665742644cf4519121a4c34b8f6e99133d0c3478f409907417c723823721dd26ee1548f4887970f341e549af9ef23db43488f76931b15146414975869a0e024b8c087286123760e98aca81af024406b9192891f06c4b88443d89c65ff20a0c157004a056c45240ad8a9202b40a0819a8303074c18681fe81d30604247843d26d603a246bc30d311903a624780e9087a235c46e895d2e0e268a46ec181091e03a421e88d70e36167c00f858d0032578c37b98c301c223744b48959119a1b2cc3048ddb1862374b8388e091bb630cb839601135e0a1cbc148d7887a03a4247818111ba235c0c58971251a21848a7892692e31c6c4d189372c4a5ab44c348d791ae237421e818b01d2123c0c0897512e2558c9ba982292eb) (ReplayFast.packedGroup 6 0x3a3c3ffc2691fa51fd67d6829f1f491fce27693428f4b1e94659457b931615ea3c1c4fd0f051fc61ce80e91c5e4c6433d84548f071e0c37487328fcb62a43e647cb89ea1b3498193a08f4b05ac75c47a3acd6434a3c1c5bf0b7a490a38ec4f322811906430928a8c370e6cae0815d2bb117de27a84ed1759173e2a292728b53438c91c45838e22140c43785bd0e7515f614f8ef88af71bec86945798dd2466224fc4ff233d0fa61e6951286b70184a9f42f1a89e3f4a177c54b0e7e149c3e791f5033a4cbc3b342cf88e210049fb935e859b0d2c51a42c78362510a106c2b3056221f20e4c111036d00c618790a6800f03e405d4005800e00c414c80050b060834163853309b21e4c0e487eb103a342c629819506b60ddc1ba8d12800f00142c1820d058e00c40038cbd059a314c167824b0c560a640e487ed106a0b5c6a483670cce17148b78d1a85af1dcc9df42cf9a8a314c14c81c90fde20843f68835059e34d435c85d10b5a45cc38d84a1093a195420d86590dee346c8b78d48859f180409442cd80620a640028583041a0b1c0e487ef1106351469f85b330750b1e0028c98841b08bc0028007197a582c10b8031192a5fa41634005841a0b3c17881d303b2148c1668031000e32f40e182990a66127c25182d7013e217c0128059040e0b2416f87810d12334c1f480050af2312c66e82ef1a75001617880a90a621274291800517b61f2407c89dd086115e63af826b195d0fa66828d370ebe350a16bc03107d20b5c0f58579195a09a4616457984d609b460b43e983b2076c1668031000e32f40e184a1093e128c26b84d909b6133417e818300f607b401285eb21310bc611982db846e340216bcced04da3082167c2cd0062001c65e84d709b2136c26681bb0bd607b40f58182841b0b3c16b82e3000e32f41918243059a00c416d8d2b1a6e337469d8ceb0b52083443b87af05ea32ac42f81ed1856307c5f042db899a0b3426c82d7000e32f401884d709b606ec2f581ed03050b3e26682cd05c6136416b8739000e32f41218031015214c424e85230c7208dc16783a10f9210c41e6848509060facc5889dd15a62b8c56d80f917ca2f7c9d98640859f18e405485310a4610ca05ac1ef2ee500166808bdb1a0a33e411b80f9005216c4c1d887f11021eb43db80b5000a01b2166c1fb22110b1e1368c148253070c250849f025107763af8d3283a314c424e85230f920fa421841bb8386128424f862b0b8e1692094c62b262100c66298007197a04a401893d306ca342a018c129032a00c42c18007197a4f4c10b8299193207243f481c90fda1edc13d80ba825304a40ca861b04660d140188583000e32f431881c301520a64250849f0376460c3da91592bb631f42f284350b4a09842e182f1065a322a0ddc3450c62070c250849f182e179421a85a504c2170c178832d184d04a630d81dd0062160c0948007197a02a41b282170c62070c14c84a1093e33946438ca304c217949a585a5037633fc0e885c51a0e1fb467c88350f9607c45ed41dd8062160c0948007197a0b342bd8299059e0b1c16d8435195e327c0ee8c7c859f10d465042cd8062160c0948cf1053217dc16382db04d2305460e8c3103bb08bc65340318252001c65e82cd05920b7c16b81eb059e33646838c43194617dc01881c30c62173c67f849f093a128c04f93d303ba00945fe805300b220242bc88350f5e03e43e5806f2e1a33e2167c007197a0b3c2be861b84d230ca2bec1d327a50bbe0ca803117fa20243d29830859f08cc16681eb000e32f416f82c9053232bc61d8c9f032a0b3c9e9824719562ff43af8816859f06541198031195e327c60b8bfd23061edc40442cd8252339c0038cbd0252074c18e86310386128424f93d318420cb413482ed1942172c4054129800e32f417e82cd038e0b3c10b8233046e4f4c177831d065a3404612812904d2328a177c007197a0b3c10b93d30afa0bba2e7c4a1093e17642e085a48af710d465142ef886a32c2167c2cd000e32f41678243064610d40038cbd063a329417a8cda859f0b340038cbd0c62070c250849f059e179417742cf859a001c65e86310386128424f82cf05df076c2d242cf859a001c65e81c30532127c25185d9059e328c61d8ca90af60de40ca8031103e20743db87ff2306305c04f93d3048e077465580250d3a016414480f9179d0b3e1668007197a0b3c9e9826905ea309c1968c1c859f001c65e81c30532127c25181dd041e0094167805905dd16de3d6806c85df133417e9836859f173c2fb82ef103e1edc167832d0b6d17de1348c248b9f09a460845b785ea09a460e457d84d2309a167ccf7188a30d461342cd859a085c16782fd05d2001c65e8299065a15f4aed8c8a8afb1fac40e8cf705de31122bdcca318760bbe1bc819506b50b3e1b282cd85fa001c65e863103860b3419182ef086a06f417e8200859b001c65e863103860bcc21a8201037b128424f9408800f136c266857b000e0bf42be81df030502c61b2840a800f001c0588cf105923262058c0b1037a33c40e3820b01520c4c13e987883a35d1c0e885b71a6506f616680068163001c16685cf038e02c42bd820b0152095c2fb821d148215ec1318265059e06540de45f78d5a34fa2e7c033043a024c14c85b303a25eac3f242cf9946513c61242cd858e))) (q (ReplayFast.packedGroup 6 0x1c7a5c6c98f193a191c5c698fd13212e36b3486690cf64b54c7e8b8c993b06bc6504991974e11ac64e498fa60e2eba2fbc5450316263c9b992750bed263ea4c85450e1a4dccab1944b09e62e9c334866b102f2dc48958b8c887b478c9ea8817176210f45d5941105224a144c7899125365f8c5ba845708d6117c3238b91251e1004a819529259d50468f1843d17562c741ab9111229e560443081392fc611ac32381af288910f68f183172222453c430928b2fc613cc22b8b75011a10f240bc81727aa50260c58545244a1d04a568ba8902f4f5440b835f277e191c9fbc54503164894b448741171e1c349b9944b09e619a48958b72902f205c9ead1e3062e155c3a8949906c64ffc92e8ed72b3e1b5c32693d51322263c88992650c0a574a9eac36325fa49743a88545277e191c9ea80af27be0d4c6868d0b1c7e30ac6708ff2a7bf4c4458b53d5a6222b4a9dfc317307d205e28583170bfa5164a0b86130e1e205c37f53a98f9e218c9455371891a11da994c0bf26514d8627384d5061e184c39c535daaba147c995534d883a0982999d695115125d61418974a65f0d14907531188d651b2981c0af06a6067a96dc0af04ee387a921c8972741466e1b9836a982b184c60a45158a2e145241cc66d04fa20e28bcc611190b022464244c78676131a8b9c86b2fc545b618188b4a283062c1a492daa21f1d0488745158a2a50423b1c7410e1a481c45c88bb23ea20443b187692f3a547a89ec3bb221f03649d451098cda19bc5ce50e382a2050283cc54f25a50e9e89e83a6a03f5c2cb5f4fc986963f227d0ced520760ab480f4f8d81d2156ca4647198d7e1c626f6cf8d1bda08c4b034f8d853a0a846fa4c2d985a41e47d282b7212937b66f68f8d046e3e82669ccd31f01429e0d78313288515f6853829b0af9429e83e82b11dd930b66168fad055642da669ccaf053e334a3bdd67b29de1dea84cc0570baa546281bd3910d7140b637e85fd0b494086abd903c9fff1d441a04ffd9c0a412cabc8e1e9fb30e7c7ec4e059c0a40041198e0a9fe759c47f996dd20953fcea6a821b1f353e1e1ce839f089a03a27bfd84d1fe63dfc10d82351f0d3dfe7ca82291efd3fcec2694f9047651c27edc363072d3e9eab38a7e9f1f1acc21a82009f073e0c7d38ff3043240b27c1cf8f1fb608b47c14f8f8442086c7c74fe78d6e176435d4fd9873a3dbc0744ed786c657aa704d4f31c1238f410e8ffe9c1308cc10d8e089c333b5c70c8ed49daf5a3c70cce1905620a7c8104e199dae0a6c7694e05843a086c71f4e019c323804702821d2c2138167008ffd04663812700c235046e087c7004eb79e723d1c1328e6499a732b46698d1f9a3e3ada7dfc49d31493ea67f4823120313e767c58d431f353dbe240844e9a4b003c0108156995f34946574f558a1617f48e9975530193d2e00a800902ad3cd680f8f9d046241d2657ccaf1f1d3c6e27f8ebe9cc700ac7758e631e853bae0158f349cc7086478e4df39be6398c78e822f1bc537ce789968d1bb9349e6f98d269dcf01040fd94ef0e693afe2aa93832ada52c275ac2371fb137fe76382371b8937ee7f38e09046e405a6e3cdc7043a08ac76f4dc79b8e087c6e94deb9bfe40da6a2d56d2485350e10c821f1f7d34de10c822f1c15088e1118f9a9a5f1894355919a9a4f63d4693823d30bd349e6f582251bf53496af98f83043e3ea268fccad043e3afa3fad8330fea3b0a68bc08d0c2e0822006c01b001a032a111cfe90446387a689d06d047a387a687d4c9033d3416005957e99ef37dc7cd821d1f15334e105821919a533be08980ca99db08dc7d44ce9afca33a415b82b91d8533a677982c11f59339e2e0916c99c3172c9a74cdbab1a3fdc10c821f043a3eb485994e71c65334e65782b51d8e32c61128ede995f57b47ed4cad9d9e3b1c1188eb4995703fc0798dc099535624118822f1c99329e7b78f6707ae3daa652c58727a904ce00a8133157132861b98f64993f21acb844c9d819e263264bc70d0e82445a64ac53b0a525432647c59322f13236b39866d110e1a92434c7510a1b155c286485591621f540cc470b9e363d5414e8f4a810306bc040817c8e13056c43445af8eae476a2c2c55309fa490a263d3a30e121c2c26387410a96062c43c98192222626c3ed91f510aa551431085af046e16121f0c45f01b20f82645c553221d1e5e3ab8796990b14249b04c7d835e021cc0f81ff0b82081a3c7c44d089e19a4066977f0f1d10f690d8611087931c6c0186a298a30c64627c1b702f931161b7969c98831d5c1a14c3b8702208c4148c39a42a49045734c3588d21a9a619c30d05d930c67158fa504463fc2616c29d05423f0a615c2150c6a064c29e4c2783164b22612c12f06ce055a610cc21184a40a414e8f98984b0adc1508f8c984340ec7c782ab203d307e2aa96c8983b0c34c4a4c178a0e1c449ae462d89b218b49324c15a82e632c39d4bfd862a331439a4be58a964dc25f0c50b06224cca087c38d1e8d038e02c8447021e038a5eac68f17a92f7e2d8803507452f7634793de81c7027c0714bdb8f5a5722363c6d70d8d0fb62df83ed09d2186427e83b697b300ac6f18f3504463c725e7c55325a5277627e84e89103154c9af481f8b8e09448b6481d87b6544a40bc315282e172cb25480baaa6472a404d04b100f) (q (ReplayFast.packedGroup 6 0x4a0458a91310aae4abc3a88363174a19b45b78ba10a160c5c9ff8ad11dae4974acf83530c9a474c93290d11713176439d4b6fa55e2e940c5870523de22ec45f885923a20c040d69283019a03645b79125171144c61028a85173e062c5d191311742478c5d287412bfa475432388b9117e47d48e8932b15a2031c0d680cd2a1d44c61028a8524024a0458a8ba306ae2e7c38d94fb0df61c1c180913115a20d84869513186ae152c31f912d115622c445796810faa21648c487210c8e17b42438089062644c2940c30b26e148061028b9f150a062c0d7864727be2c5494092af174a4804b3985110f9a4c0c9ff8ad0a5032c540d78647173e062c5d1835727ee57f45d291e325022e829fbc361071a2b4431f91c5015e0a14836873f1c3e563466a8cd7064a46429efc1af0c8e08145cf8a8503164f7c2ab92af25fa2e945d087052c094f7e0d78647040a2e7c5428ba327be57f45d253df840a2e8c1af830b035e191c5cf8a8523c60dcc3ab827f019e412c1ac8ad11546248473a816922fa06029ead33717494e3634a9042a5031beca7d90d2820b06643de8104a38b152c99592c52ab91ea62f783bb04fe1ea27b7c46b2f59314607e856696e31b248e24a178a8a533247fc0af05025d821f0c08d18a10dee2938537085908161f08a17040a2a241ea8a5e840b285c52f8b71150e142c102864708d623f447f9103246e0bf48a787e3104621844609239299a5f8ca5483450a7e2a2cc5c8a8c840b285c52f8b71150e3dbc546871125022a2c1bd8a4f0622021c9c684f314da121c30b9859249e0ff4a1b82e704094e361bd8a4f0ac6496c53c973b080211d451e952911b90dee13e82ff06960dec918528196e22a1c50b8a5f1ede2a3413e9433149e627c17f8a3d24620d1c1bdc82324b60dec8a784f314f206aca1d8a6c9edf52a445f91d12482559c94d8a79275629b250bcb71150e3dbc54484f5142e191c913d237244e538250bcf6f035e4a0454692af06e6596c5458a89142e293a940c1af1ede2a243838b71150e52a445d88590626021c9408301149e4dc61af8396a50313d4940872714da17b424391309edf2dc454391e3062e2a34a5488bf2482474491b8647035e3f6c54585430ac229b47acc089090e185c8984b7196e2297c7ac8a8d07aa5fac5444f599ede1c3488b8f590e82293c9be8a8a9edf191c9f288611eb2293c9be8a8b2e5a1d04bcb84f3279a29e453680cd08020f047b74f598e1a0bfcbdb963f265e2a2a5b8d4991516150c5b88a8d06e61d5cb3487950cf6134c2738a792f8e247c3234b71a9322a2c47e88ff0e1a482c45c88bb117e47d442c91d1246e191c0d7848d16e22a2427a9787149e0c2c1489775010e5e3c05f812300ea0334b3c984f01ce29e41dd8a6c96e31d042a18317277e64541a2835f06c20c7418d947f0ed2293c51e8cdb2b1a087c1508ff0963b0364a174ad9a89a50324c8c30d03b22642553c6493085264604281fe931f10042399418844b0894836493186d221a221ec485011a493a1f0c43d07c1205e2e085cb0e7117de5078b1687c30f842fb8931102e1514888914f10c24a349458bad09e60d44c0c8b71236e09d409c989315a9205e49885f706ce205ca5d818b244244448a78861251a2e9c4c889750c8e5ce456a48178a8a263cab1870d26e6512c27986690ce2205a2fbc931141e17da498d30716a117de1ea8b1887c30f842fb943312625fac5534acda8d6074c5664aa78622062c2a28aa706a25c6432391b7010e04e4a3588dd26e12a9e2a28ba92222453c4308567299a158422f864716e64eac5c749318a8a255c4ac889b22222d3c8a78861154e159a2fbc3e1031617dc1a2836706ca24c4910838104ea1a2465a8ad88bef0f847ac8b1d271a4f54a0485f72a962ec29eac6e710d14e369c6834d15a652b456c4f5986ea0f84188818b0abe483c498922127aa3d641c081b704ea184c043820903a6531434453d58a8a0d341a88689176219749fb93730e1a191c279944b091a2dcc33486110d694e360c59371a4420e0413e827515a517de2fb8baa971b627c5694b1d83162d3c5aa866d2f7a21849458b1b898a4e340d34b0986920d4458d493196aa32d45a943e187c224c45848af11636552c58b4b09941e062c2a28b4f16a6069c8a788612fc62a9e2b0846b08be2cd432393ab168124c61f0818b12622c6c93a97eb163924c61f08b09315a062c5078b5524ea2d4a1f0c18b12620d145c683e126ce4f54507922123f22c5a1f0c369031648841f08af1154e25d458b43e1941e0dd40c583e1034d2e365848b8c9f1b09d49364b8d8cb2157c7b29371036d2c26bf5837487c31d442ab9367063e3e34a1f86690e22142c4ab8b4f06321cdc371910b07c22d02498c18b241e24c49b38b09171a191c44893d5141e2a9cace8b16a7ab2d3ca568b54971b15145c68a0f27be2c725c6cb4f26222d52584c545171a283c58e8b17161251b25c6cb4f16aa2d0422f946c9263155c285855f06ea627c18c893127aa2e341a98933836e3d8a498c931126662e25c6d89f171a4f56507840aa59f56847cfd1471fe52e361a985570ea21dfc326920f0a16062c2a283752bd250fc0d387db0f9e067c0548319138e3e7c8ed8685080211d4a28800f002262e22fbccb5175110f621e85f7087a2e3264ec6a90ebe) (ReplayFast.packedGroup 6 0x74ca268a2f04f6033c0a78bbf0ad62b5a0a7c30d03161414252854f267a04045cd8401029e04e4b6882f30b9258720a7c549033602a40a7533d88e2120c5cd88e11705053e18689b7136a12940808b9b08024d7c21696d10742053c25794510d9258a499e544d8a0a06c4b73542f901a079cae38c4506ca0a340f39719142728a42b580e5142603647474c4584fa5fba5d3c6632bcd20360f3828d0ca6571c58e97ee8ca70d341a8839284e751c41b7874b08fe5b1432d86530a4a20349168ba72ffd079e2a4942f28da0d441a2944d051a15244cc899b1772062c88887db0f9e51c40f38a2304f609ca0f3c30d03a6021c0c08acb03ce19841308259015208440cd96fb188951c636f9628a8db51341b2944d051a1524a178549094a062c88891b7238649b43ed813905fa09f43e78bb3033e074c054826129ea5b42a26c28d289a0d34a988adca89b15248fb942f89da4c7aa11c2751ea147de56e8f8d83163e328c3c18b069a23fa65dc27d30e1307613a868897c3161c305964a963b09ec13a89de957b053c60e4ab981b20eec22d8abc91c3116c58e48df8a9e11c49af48db83161e1a406d551230d0a36bf5828c8fe305d47b145f1802a056455c45838ba217c223fc39f0fe10a3614688df08fe160c0c587110eae142c91e89c716021e1caca8b0c8b0711fc388850b286656543ab818b2e320d445cc878722362dfa23fc47f2b8e203223fc2d9062221bc36d87110a1623642c188db03165ffc3348abf1422271c504847f2a09237e14688df0e22142c5f0873b0bda1c444704be183160bf4b6c48df91be0bf465d48df97c21c4446f87570f2619a428584a510de1cec2f685af2a9647dca1193b508ae09f435387d9110d47dec5198e923ee1bfaa11d23d13e54e062c991f6a5b356543424be18632160a46fc50b06221c4439d85ed11be2386bff866922221f7c44582870a16237246fc2d90a160c4443786db0b0650cc38897ff031609f4c0c866911c2237c55f8a152236477450584572a092376353847f88ae477216cc7110a160c4439d886f0362627495b847f0a4e14a43c991db010e05f416c82d5215a0d02406d23d13dd18ee3a9943c851b54c4146437d8692062c162d7f528190b0e55f80e4851b0a34ad5827386ee06dc7a3425f8eae157426d84e502b600948bf820f080a030429e834104be029c14986510cc6107c07285a50cfe1132081c0d308c609cc08186a703c601acb70428daa620a34161923d163d0b0e2a4831128662ed41a89111236e453c09c8823010e51ac1c088dd2da50a36a98828c81af035c9c0428d851a09f4a1197ef069a0d24c4f8aa8851b09f438897ff0a160c4439d85ed0e6e1b6c3758be12fde0d444cf89a3157e2e4cbc289c716f1079636882ff06fa4b6441188250c7a18ec407880d0bf60b0c16284ad2b9612bc146803b25e207941cc5423975a5fbaa0cd2c50ec94ede0328180a6a3050ca90532593f64c9491742d985ca0b6443751f78b321a128e6c665097132761b29700975f140c9354bad86920d445914ba7a5460844a9b46578cae182c35d4ad58cba1ad24e9c57107da274c5d38b4f31864aec32349d387da2e9c9838b9e87db15c41f68ad513a52c6606998b495ab2d440c58bad175e20e4c34834d06922b5458c8c9d0c8e52aca064c9d85fa14140d89758975b09f464e86472e320d341a88ad5313e2eb264ec50503624734c0c8bac93a710fc1f6d3b70ae20fb45aa870526a2571c323889f831658121f6c3ed0ae24d442828cc30362191c067827f27ea15442419595166a2abc07285ef1cf10fb69a8857116a6062cc61864707da0cec5aa43ed8ae24d44c618647031614142ac8b530a9625644ab827f0e0e44443ed87dd0fbe1f3c42c8811107e1efc445854f2312102c44f82fd06022bc41b281d313a62cd4046848322e25494080815d029e2d041e0933d23ee5bac2c984a10e2a0fb24e9c54b09ee17bc2348c9d0e3e59040ce489f8a9e1c1cc61864704fe14144ac8957113e0bdc59a828b090604045a0933d23ee5d4c92a489f8e0e17bc2349283112e227c8a7888b2396069435389d316815046a439110a6a315c4a04443f840a2e82080c66f08c6034c352843f020218e49a85409840a2d329aac6a5110e222441d91f526aa10fa99ed12b07824cf455f53f7a42a47529efd88522fd4f561b296ee8c6f101c31b53ad835e5c429d2c61303a6592a99ac08d159548060ad8184a3f74f545d14081829e020276bc139214d32362799222972306bcc4b4b8f84fe32325bace1f1b8603dc7234b738c2a4eb2568c7350e1e1bfa3c3c0d10776117455e457195a2564c5688b75283645c490c854f0ae2571c28286470ade115c2388b73150e2a2c5448a8d14da29e48fd87410e0a03443c34b738c8e2dcc5c78ed717592e3e0c58b91266e2ea4ba28b8e972313dc383880b172147ee334866b2c5629e2898c54b06ae1b3499a4b7583662b425b9cb75266e2dca76bd337175d2b461028a8515a2526476b91fb22622e828fdcba3162a0d5c2a5871b29f61bec86e837323f62e9276bced729322e8c185835f2cc64f5276bd4991746062c8988ba11dae2c5437d94fb06ae0c043d15131a9322e8c8f193d49daf0d7c0d7864717460cec5d28b6f86e64c3219dd40d06764e92568c205150a261c4c28b9f2402)))) (q (q (ReplayFast.packedGroup 6 0x226a7b8c20523f52b4ea1b83fa959b07941a883111ee22e7c5d498990936606413a8139159a2b4a7b8c27d303207920a6c4fd0dda053279ec67b28793276372940a9747127489385530c5e61925cbc71324ca18bc9dd49a5893a14741ff82ef0a7924fe1d4808d0c2e4ff249dc27530a921a60128137829604da378c44f01d11b8e24397c2898f13a403381fe859f0d241a88b3083cf18a433341e5840a2e8a0a7c9a522821b8c0c5814f134a079c0f28549127624fc1678b2d298a1544c248369164e63dc58796731636199443484710802211c9de842a859f626cc0c80ef050e131c4c1414f829e15240f389a50dc61bc4a62984903ca1294a2586690cda19c41678b96829f0ddc0a783750a92079c4d286e30de253141b281e504f61294067944b30ee19b417e8bbf03a62f849bf8e75193a5872378d3370dc50b3e1b388690cca44ac37882ce934b1b8c0f28f3d1ee226944f84f3d8dc6079c0f28f3d06a2194c8848a2f309252b4514510983ce51343294f3d8dc6079c0f284a503163dc49378a29266e3cf4517502d827246da7b8d5c703cd3cf61b393f88dc707940a781e70dc60d44329989f17891b8e0f2814f112a079c0d88549236e470c09c82fd2885079e37181e528da54c40f34c9d82d25aca175d30b05d53076378960283cf079460e835117721d441a681e715b9307660e86e3932a1b8a60ec1e5029e0ddc60e8bb906ce0dd485c4c1da66e1b8a44ad719146121ee28496fc8dc707940a79531177507960f2949b10f6053c0f288952a6248f449b8935183a062c28584a506ee1c3488887db0fba1f3c4088c9d068a0d34554865b308e521c37186d706ea54ecaa3828b04220bdc17e902c993b15241bb819d0272142c18c945928c6139ca0f4c1da47a52324a3c08909265ff244ac1e5293621ec0a781e5128e22541bb81b706220ddc79e489583ca51740a7887b128e22543274947a8ba15244a393372a620ddc0db8a25230e1a241b2973c928f4cdca2e818b24da307444ac3110c263dc243dc1e5029e0c64a4d8c9d265e3274a2e9109031613b4a2c941709c610f43648895128e25245839755244621ec22b93e0993b3274a4d924b22aa4422925d23d166145569a8948c993b526c64e5151a4ca578264ec18b193a48ac5de4c9d86a2062c2a48377222246dc3ed81390f9e47d40cf80a922a24d843648765303218e411b8c9d2791454628588d7036e615a7b8c0872ba92c4e389870f268127ae1b294d4887b138c21e49b389da508a4d8c6c92dc917e62fc9517000121ee5898b2488f3184423c464f869a0d4434441e5829e079443d864f31464ed422b870129c626944bac75d13de062c8a880af1d35193e0f2887b029e1c0432794b112e9265e1a2951b0ca525d6c51924b2769193ec5187010c9e455243dc1e510f6053c4ba89b1132b13b42a4937290f7053c0f2897510f62c7c4d289b090f70c442858995132e21ea4d8c9b1165650bc5db49b18a160c444d889b310f525d60a78975295a09f4a988b250692062c99249759ee2441c430921503ca053ca54910710da20ac373897513d64f227b8c1e5029e52b47b8544b8e1a512a7b8c9a713520c44285887b9ee21b9c2ab887b0cbe444c32692650c0a1ce2a3ec55728f953ce0418acaa37b46f48fc51378bc644daa71d23d165552c63ae989f050e1524a5854c5831623fa327c751050e1c042a8850b27e20d141a486530efa1dfc4a489470dc61b5c327926530ee0bf4bef53f1850e5fba3ddc4630f754f26a988ae08f774f6433598150f75492e8aa89a50e1a512c335847113d1455691e89f4a21348f4592407782b601dc0c24f718ea21c3c14986c69d231c34335944a9a630dbc8aa4b9d8aae492a1becba7085e10c41d593f083cb0794698814f298a0df45158bc3031650343f188c109321c349e4944b173219a4be58b7f09de24741dc94c886fb053c69881e5298a52b41be42cf8a9e0b3a5c3c4ef123923fe32988ff07250df6a718b8706fa2cc25c3d4e303160c441438549094a0ddc88887db0fbe1f3c3df87f911163dc434481d306ea033c2a78b9d2f9611c42008b8708d2454474880a92c8651425cecb9d2212040aa71d4ad146553560e9939526174c2c17454c988e24e62a62d54b029e34c4b8a9337145952c63298393070223fc411851f24214e769ce86a8a5bf050c96f549fafa6441a0e0c1c1037e07fa8f4c5490da247a4a4f5205a9c612b248ec70d123934c6ae381e4934b050c1a489a483cb053c0f283511a6254c4a568bb49a6354c45de41e59a62050c0f289a585fe48120f2c1430a9207949a891072e7e2f0a0f2cbb7177a269413e81e49a630ddc2a48375291a52c485c83651a62062cb69926ca963062c9158c45176d52360c5948d245649d4591548da4562c9248bc66d0e82245a99ec3650d112b5e3368916851b09f47a8414fa47a053c146818b15ae27c42a4933d034e1f6c3e78f71313e2ab299ecad7029e0a3499e89f095af571c56b548786d25422a36d23d164150be883886d1056480a99ed71516594b7e3688be499771b445dc4ad7829e0a340c5923d24562c82406c67b25bd079e1b7951a829f079c0a7828d198606c4406989f0ca520361b385c930922c7482545c999765fba0a7c80d03ce0a34a17834506a244443ed87df0f9e17ec41f87bf1116) (q (ReplayFast.packedGroup 6 0x4884717855d09fe127416c86e92b020dfc09c82fd30260ed48d485930b421c54304865d018e4d7c21885f1080a0094956964685e71e0c16cc17905b21e1421f86f302a623742a28cb526e613cc8d48b8285b310fc379817905b22f14179981904ea17dc57442f38de605e45e2835111290b661bb843f05e619041b28985036e0b3c23f8153061a074ca30925917c20ba414982d8930b19042fbc15309fe0c342fb464182a61bcc32791a90c133e340bc9111158a453c279864085e710fc0bc8bbb02f2062c3798bb90a96182488887db0f9e067c05491f502a6470c17e91f706ca074c17989b104c110fe0bc814f087d25e61329000928746a4562460982f226644cd82cf068a0d4479b8bb8859f053c0bc89d3059e18245d98bc1196a4f9c5df86f324062c9a46cc14f02f2274c1a48351164e1bcc5df460982f20b3c0a789d311b218240bc8bbb10720d241a88b210de62ee249eca0f13e124e60bc8a0f165d23765dd93371771235ebdd920a859f0b3c0bc88d7029e05e44e982cf11b31e0c507854502f224f48888f6f229e27c4430929b306a2c0a46bca0f164d1ba60bc86e88f0705e45078b208dd30d241a88b2c859f1d5c0a7817913a613fc3798153059e18245df83513032172413a88d7010e4edc57146098a8a053c0bc89d302a61bcc27f8c4506a2193c13e8f6f30ee28bc17e85f791ae074c2bcc0872ead0b3e0bc814f13a61bcc5d9954b1771079638886090db20b3a0bcc1792936079216cc7572dbd0b3e916937a83cb05e40f2854d029e5bc416c9111229e208c16789790af21ba4a3785f712711ba659485f7869248ba2bcc5f705020e4c2bc89ad0dca24c22bcc54d2de217dc9c3845722221f7c41f85030ab251bc59483490632565488d8b9916fe03449e0850f236e04e48cc946b076a1b642bc45f78a9a4adc51588d928dd0b3e16c91110fc623042a696f124160b3c5078b2a8af3464c2fb42cf85b20b3c09c91991a420e6c2bc835103161534b78849d0a06156438887570f264e1c95b84570dd209ec3f08939076a1034a3597328dd319a436c88d9157e2844a8291a9141117de8bf8ba285b3552c2fb82d90c37477c37292712b7661fc0b4839b038251ba16cc54d2de20b622fbd54b22221f7c41f818b0a9a5bc438888790eae44ec30d85f70f261e0c95b86d92eb61ba41a48943157e2c4488d88e116091ba63f086690db21c444a189f3157e4b9c58898b5138e2c121f1c46907764f0421d80ed0d1e0f8a2fbd87f10dd0b6688887e31182283ca548b30859f0d449d342c78116475a0f2c17903ca053cc518647058e4ed422b85032b2a2e2cc638b8c858f628c3238751132e4fc20f2c179029e0794163835117524444a558bb0858f5fbc163827d17510b1e8e182fd2fde152c99b91b7175604e414382c683cb140c38881e506a22c245d4911105b20c44bff87df2eb6574c334888b0bda23720f2c1e5059d0b1e1638646859f44448a7882323f217da0f2c2d92e32191a0bcc1e502f2327416743e1ab761b941cd84fd25ca155493b86590ea21de2167c1e502f2053c102945d162a0d2417f818b22221f843ee8811059e2e94c0381e30c260c6413d8207010e191a167c985156905e60f2814f059e0f843748751130e49c42a281390dca05e48db834d13ce24c455549e7996e062c58d498790f2151493881390dca15540bc91b7068a0d343c0866515611ba643c86e924e204e4372894506920d344988aa8928b062c8db851124c521e6372930a87c34554167c6f3040a1bcca198b9f295a2e920f2c879029e07941f089e70a8a286c1a48351161225144a189f32222453c4309273160a261c167944b2f8e19a48958b10930f1c449bd8987182d286e4f397eb2e32283c4fa8cb513e5279e5d691fb2fd64cdc50d43e190f20794566854507c20d241a88b291ede27ca1f0d7190a8a0ddc8888a0f236e453c4f7813910c20f8494d89e6959b079443c8bad2b565fba4c3c6091e5525ee2a2818b22221f6c3e7819f229e218462897ee83cb053c0f298ab12f61e147b8497b840a2e944c3910883cb21e40a798ab0c8e0794c0c8287040a2e7a43cc97b230e5fac43c8acd09ce5e044b8813923620d241a88bad17a62c12566c2cf09ce40b49dd897090f30ddc566897b2fd60dd48c38b07031613f404383190c26082439c86c90db221e48fd8545244a1cfc9de83450c9e4c94634944b048e34429dec54527ce0dfc1c099050f9a218424d8565027213cc4a382ff16092c1e4bd97eb230e0b3c18c8a1b2386151488882ff236e453c09c8861128e15942798b069437286c59253bb977a04e49d3c54b236d4d460f193149a23115c68851b1ab021c0c0c591fb0a9646c49d1502d89ce151481689708dd3283c592460989fa1ba43048732928f02243089437128d488e308894695a719ec9bd497b959a461c911854509fa25ec507911116524c7c8a7835109e621848e191b71602159c17e8ad292f731141a4835112f64eac9a84ad38272022430b845715a525ee2a2897b16214d4638e8b04a65f05441da53258672544419f530b863213f498e52618aa65f6c5d3956ca4974cdc5925223a30e488c5078b1ea447461caa591fb941e2c8a444c6a3274e222428d9260a30f62ac566c14f159a45561028a0f16292b360a78acd1ee238bc1029109930a) (ReplayFast.packedGroup 6 0x19c449c8b488cc30c6433043e387c61c8c4d2d49b13491c8e39183e286df571c1b74723829e0dd499b8b650602428a1f1c66129360f8a330c14f0e4619824d2c14f266e52b45b043e3829e2da45b183e3130f571c50243e3829e152c4b6896b0a06062c0d387db0f9e4b7c0ce8b5502722c74177946b22fe0f8a416d2c5130d1e263c491ca87c7152c0a785030ab2062c88887db0fba1f7c2a787cf23ea4b7c416883f033a067c5aa8139093a576488d89a5233241e41d08b3f0d922d2c1f187648e470c045b346618316053c5b48b670cc21b3438381a7029e1f6c3ee8be510b204e439191a909ee2cfa6f4c75d1d353686336867116890b3e22b84f9090611c41674d6d88026202167c9f7059e27e219fc62f067d2f8600481d529e50dbe0a7836f14012eb61b4920e907b4b245a645158e0a19ac41e83bb0a2920f6382883d0776577a5d5d62108152c6e0a79003081526b636886cf1789261e2a591b89273127458e879f299214ec49c4985829e1c1cb1e8661130a2d4c3278af8930b152c9544661829e1c1c57d8b550c9f0c049f7436f829e280c4f2973514090d460eb8be085e343441788e8e869b1b2436592dd13a50d2620084752a5226120a7c14f250a2c6a0bcd54f0fe9053e4c3814f0606053c0bc89ad0316193c5d68bab069a0d441a49471068a0dbcb69987686df021c18681d3030207041048acb2d66177c00c866104b2098410885a506de16fc196909d1ea6368474490a11ada045c84f4bad9d2a2882327c9ad17560d34989835086930d241a28179029e44448a7882330c652ec58f435186a205e40a78bad0c9e289418681d3010e1c1c181911126a207fa1a6c17917560d24592834d15c226b451380870302078c0a7870706064c548884d6f810e4d9487194429aa340ac1548f9a9a6313dcab947258bda185439284f716f131463649006988b4b244e949e1842e086410e8f192712377a4cbd031094e40ea4c4c5532af925d60e9924691ff05aca9348a380163542374c0c72ec505e60a78377318605e2329c08d224511f64f093ca87db11f4467417992ea053c47f868d02f226241f684f111461c1c88887dd06061ba45d588590516194cb6d86c9061a34c24bac8ff0d1a31444cb48ff829e0c0c4c488ff0c8e15240a784f111461d744ba87071add25d647f850518a2311247fc5050316228c3ae8989029e05e44ba8de913a613c42a4870722221ba43ed88ff051617ec18689ea92eb228c62893f508ae25d445198490ca62eaa755c45b0d4f17bc3534de9a6fa228a64ed1bd23dd228e0a783773186053c4d688a3193a15242788c5113e61c1c1818d6fa2221ba43ed914f051617ec411830d315e27ac1c948a386a2228a4d6c27b1359040e33781029ab718fca0c8a129aa31014a2847a988c61ea2688c70706063442451cc9d1146053a688d2eb0e45228e36584f1114532760bc8989112931464c4923d06ee053cc6191410c8d3116ae39554983b09f490e91ee948b13e4aca80e88d4f19ac3538887107648545224997ae6e26b24c4c14f060626243a8899723850cfea69833e981309f48334bdd846e4ad2375c3032e0500c6375803086df0dbc60e4bd58b4e2f525d8c2371bd10e962d583a49757589c0a74081861602025d4c75918111b1e38786c6974b041c7a44b9f85a65a0a5ccc10d2a792e360178f1e971716b49714a5f8ae2297a58ec4ff265d2c6e946814e82f31c6c0bc4b198cee19cc33d80e90b492c56a1f86730cee604407491d295470c245514b0f861a5b2a2edc6e50bb52c260e097a8960f027c9e24b038e264f8a571c4e124f92b361ab959a8963172c2584aab8a723aaa514c47b3105286e2e88bdc9427152c8c44989931244fa507cd5b1ade03cc6a84987829e0c0c4c349e7a3520b9492649b58f9e55720c9c193080a10224c4d515131126c60778d6293333a3c134904a91475b6c451882b30cd26260d88989133126b6bc1814e9333053cbad978293135c1c0a748d98e2a2622167d71b1079097e9c19664829f097c0a78179059e2256282923513a51ba69339110892b4cc48f7425f84be125416787510eba03ac2a684f90ab2627c1c9957d050217260578e1e84bf0b3c27c825f0b9248d446c45c9892a03ac16784f902f248d42e4425f859e13e499781792bc612540758895068a0d4432986e9136a054c148911123521f7c3f18b830f7e230423481d32952509c5e2806b04be0a3a44ad3f1092b0b3c2a684950de64adc44a4495859e05e44cc868d092a28bc44a933706a260645188b1d06ca284a4ccc179133228a4aa58a2e9333571c1674987b1f661dc135944a892b06c424a415582aa0ed24c2d329023d25ee3e791f5033a59d43b2493d89f249aa49cd079079245fa3c1c671163118de32c85f7890a10fe304988085e719d4108863685b311843388faa859f0bcc16782d90f0622545078179196e512cb4484f30cd22c3c8958b02859f0b643c1854502f20bcc21f84ff059e4dcca258a0f09e62c0c3388089299e2c3a179c2d9127217dc1bb81b7087e13fc16c82cf0aba1d5c1798555308e55f46f38179112a02bc5078aac85e717dc16c82f30dd225ec44ac1791279182620291a9075212140a5918a8bef0b641798939087e0b3c2fb94bb313e0d143048641aa8256022fbc2cf091a10fc2a981790316))) (q (ReplayFast.packedGroup 6 0x27fc0a78a010aa21bac16788ce848302bc120821709f2156471f87511311090610b825f09f215640a7875113121f4c3b184f92b2a28044ff89f9223609044fb47d38ee6585420d88ce8ec7062c9f292630f9a1444981457b934a15ea39fc13129fd176e2a5863f0ec515eeae3821706e2053c2bd850523ba085c1b8825f163a176c7d980af1c7e108406590cf0132612a2fbc82d1425176e0c5814f24ea280a1b7ca0113f227dc28a89fe848332a4755419986da053c1b78b5d03320c5c1208fdb029e2d7418b89a9134e2c941b68217035e0d8c51380af1c7e00342e4857129fe2ada2e4d1270bb509060a78b5d03320c5c2858b2506da2ef42a585c9048215c40a186d10e7e289c2fb8bb72f6622c442684af2b960e845bd8089090e468a39fc18b25be1f6ca0642418b922ef42a58199029e2d741b68241062e26a44d385f70e462ef45db863f134e60d45bd8b1d224e26a410b82790e7e2e5422d80d90cde4d5239fc553093a156c23a84012a5222048bf81e68e4702fc452815902b64ca22fbc3170a1626a44d3848d1829090624e85c9177a053c5ae8199062e142c4d489a7164a0db410b8a27015e284c3e987f7224e154c58e85f7176e18fc6ad828504820adc7ab45f78bfa379c63d80cb0c5e026a2e4cbbd0a96053c5ae8199062e142c592818b06da06bc5138a130fa21f5c42588b30b9215c40a186d12f662b342578bb716f60e8490d8611090a22b22e4cbbd06da053c5ae81af144e284c3eb88b30fa61efc0578199062e142c4d489a7164a449c58e85c9176e356c364924d16f611a4b3045c98bfa085c0f0862f0b92032c04c8c01131117266fb8e331c3e0adc118876483332c940a78b5d17760664330857083330db45928bbb0b9217dc3918bb70332289c0a7873f16b915e62bc891e8e7f085c27f8ebf1352269c39f80bf062635ba39fc3632b4106660a78b5d031603ac05792c90ae213fc2aa873f0d9212f409c8199249a2dea0ccc1990fa213fc234978c8e7f155410b8c7b1ec6379c7bd876f2af91c8e0a7949916b917de1b6814f16ba06bc5138bbb0b92085c0c58b25259215c427f8555015e0d8c6868e3f0ea255f22e4cbbb164a053c5ae818b06da085c5de854b0d9a1c8c2fb8a270b9215c437d814325de213c42587d7115e0684bd9876501522edc31c823d2e9e4e0c6fa45c9964a2eec5de86cd134e0db439f8bb7225a22bc42c85c91bd11cfe0a78b5d164a2eec5de86cd0a96269cc1a8b7b0e7e172444c87cf1dae068239fc48d01525dd22fbc6cd0a9626a44d3814f16ba062c9818d5b25921f443eb8bb70bee15c2391cb2517762ef4366854b1352269c0a78b5d03160db40d792c9144e15c49818d5b0fa21f5c5db85f790b222cc3b2863909122dec2e4c4f72741122658e85f686df0dbc0d992192b261414b10848916622cbcae396b113ea356c91a8b2a8913564cb1086fb0ae206cc0a189ad0912172439195c714651c8eae38a31145a4bbc9a297b28b9315c49d687228913085c07580af1d62379400694fe887f062c06898c527b10dbe0c5814f12d60dbc244843f1e564ed4c518b5508ae28142a4819f0fa61efcb30443f89120dbc0a78afb0316085c5b483710a9610fc5aa814303421f5c45997b329362d8a21fc14f16d2153421f913a8913053c0578986887f14142ac818b042e053c0d88a05015e284c3e987d70fee22cca4d8b630c7e44b48e2828504821b2415b873f233226240b58e2c86df053c57d8b6706de053c0c58b67318628149648b550ab2141410b8751131248d45b182850b910dbe0a7818b15f6630c50292c916aa1534057850512da25ac2ac821716d20dc42a586cd1426356c3eb8b6311661d9c3b2873f0c72262458e848927da38dc21f8b4b08ba2cfa1b6c36d107a0dbc6138aa915c24cdc4a2868902865fcc2b84c27907a0dbc61393ff1d35309e41e836d06de309c18b98211ee240b4bf98f8ca05b52b47d5d33717693dc67b88f8d9e3e15c27b8c31706c25fcca2c861331be3dc474780cf266e28927b8d31901ca2c4cab84c27862e0d84c1f8c269bd360d45bd4c2786c2289c6138bb704fe412a613ca270a160c5c4d489a706c2033ca2c8c150c263a3c58992b90d650db641e836f06da2b8456e8aa906025cd434488dd86c62eb21b6c83d06da15c41b788dd16423c7c5dd48dd8e0e309c59291111d361f8ca4c88c123de2c7a1b6c83d06de37a41b088dd0aaa1d441b68f71295a2c7a7b8ce1921360c04a568bb29c3359bc85c48dd9bd20d8446e8e191d37492c5914e1986022514a2598fb2d4204e4135828b062638626f4cbbb164a0c041b08bad8626426a41ec36f029e102c41e8e9b1bd2053c5ae814f175a2d5c5a68af3031627ecb4a87cc9d3737a49388139029e25145ae483d86de053c579818b16b220f41b7814f16b22d745798301029e062c93193e52d4214443e692f3262e04e474d84f723522cda6f4c14f16b64cdc5ae436f9bd20dba7a9caf731862792622c14f188a2d7a7a4c14f03624b245004f2ba28a51ba78fc18b130a27ea74dd3e524853a26382864e930b4f943e64939a66e1a221b7d00306dd1c8e51886618e0e193a1b7c14f06de2be499b8afa87c759cc3e6436f87c619844d285050e460dbc0a7933716c263dcaca8b488e47053c99b896912ce2d94a2589850cd2) (q (ReplayFast.packedGroup 6 0x217c74741a3883a2adc86085b11b52042c865982b0d7a4a64508410b83de22ca052d0cf20960294863869f0216290435b86bb000e201c825410ba09636a405290c701fe433c34f8007018e09144e5900102161aea052d0cf000e36a4825841d218216c40d180a521961a74c15976d0d79029682590cf014a4344403c1ef1fa61ec62f482f184c640020d1c41d218216c40038da92096091480086230346432c34e88310d79068e00382452002042e82589a7000d029620e90c10b6260ec43f915d04d61af402acfd303de432a003cda920963ecc016800700aa38fcad081a301f2430405d8423082617143da91591716432c3d8810b21a23ca41788d0b27a60294403410b84ce042c80047b18826108c02a82570217342c6868b3080ab412c7d9802d0842109c86390c10b720f647a283a3042e3fcc41b87b100aa2852003cda920963ecc01690cf04623d043f687b70216001c71f410ba096433c7d985b3046236a40168f410fde220c3f688351a16343408590c70d3e2e3432190c10c46109420a90011663574485c410ba096433c7d985b3046236a40168f410fde220cc1d90d11662042c74782650bd24002085d04b27a6042c582cb0520012cc682590cf1f6616cc118802d1e821fbc441983b21a21fb441a841d21821af486585d916621ebc12c88d51d1e03cc60d4b318d1a1abc321861d21a12cb60f688b2962340045cc8f62961b09a47474b0584c63f4a580c02f0b560154a8b95f0956f17a48684a15afd23a3a508c68f2bdd282613181ed1fa526b680089a784c607bc7e9487383723eca0d1ce3f0052412c07c8fb32b4216e40d180ba8fcf099c800862b07b616acaf8887310ee1f9c3d78b8b1f223ecc7478247232926960848f62930f09b486842f185e240024c2c27b04fe298a4a2d0d101c63a3a48fc08b29fa1854a9949158e1a58fa46ac447215922ce1358fd2915b5dec53448a5b056432a427c5512cd920f613f827d13811f5633687d4905b099c8004817819e03644fc47f7819e03644e247d5953619bc54142f184c6099413382f08fa727040688a5c8ec729943658a5e8e4719b44e8464f8b16166433346299a3e32b410c8cb08bb754b4217842b0a62563a0d0c549215e213c42587d7115e068428f96ce8b93152cb8f457980563d82202c22f1e310dbe3a0933326550db625a862884bf0c8cac64241845e33b20ccc241080a0dbc12f857929322c7c3a881990b9206bc49a893706da429c043866d04f2411c66086872d7a01142ab856e8b93097c1b18579880a090474d440586de097c1b68405062e142c0d78217214e021c48f942b02b62b2c025881703c110161b7825f048206641b684050ea20d8c2bc8217214e155cbd1457986c652642e485710a92050c7448bb306261c3424c857909d6142413c94a916ee22e445d85fb10a6021c25583d31b15172618984ff0af1101620281990482097c327857106da085c2a9857b261a154c24e82171fe634342ed44058332090412f836f0c9e15c42e4849d06da085c2a9857b080a39047da904d1a2a5614118832b0652464486c4405ad5a2c742a9849d035e0e1c18d831f06421fd4616814b2d8205043918405181e14f2327c70d0c9e47a45dc45c986da085c24e85530b9215ec85c80a9042e348c7c285db8c6a57422e4c25f06de0db410b85530af6172417e83871f6a08bc46a45c9835e0e540548217063a0c6cac6822f19ed0dbe12f824103320db42ed818b0ec60c5c3e98363126e24d44f680af0b920dba3e9c5db04be1d8c1b682172fe615c40a183630ea23be42ab925d2f461b5c88298508ec7062c120819906da1d8c4f680af24c64f9428892ca8ec7176c12f824103320db41b1876314460c045d646a789fe15c22edc24103320db42ed8b230ec628922edd33703310dbe2b8854906dd15ee27f8515a706351212fc241029e066412f85150bb615ec08e8b59122a2d5c0a7811d16b2062ca5488bf288a63248e88159035a055ca7f80d9009a2e745a1457b829e04742bd8b588bb709040a7836d03322bcc3b189fc8a2b09040a78af30332145478f8b4c8a2b145412f81990af749c409c89448a2b09040db814f0316097c579819916b24b245a6814f12b62c7424e8b590e0a062c2ab895d0ea214542b7c47508025d9c969451596860f8e62e892684bf09040a7818b16b649d40cc424183320db412095930366486412f81b30a0a153cae3917126f215bc22b83e30af62c145888515165915ee3a0932b115222c490a87d5142627c49fd89e887c706cc282937922e248d4ae3825f03162c9c58089ef161a13dcc39425f84be06cc282854f0ade115c9bc91712b8e176c3b18a2f142a1454505425f8a0a48d4ae3825f0ec628aa12fc1b30a0a153c2b7845726f245c491a95c70e821d8c504913d142109060cc836d0af6097c120436f930a067a12fd3b50a06085c0a7949b24d611c412f836f15ea279457780d10f750dbe3b18f1f0c8d097e8ef814f04be3cac93886e5038a24a4162c16b185909062bd82412b8e062c99389d30a92053c1628f53059f02bc1f1819e858b274c2a8818b058a14144e9818b029e45c49bc856f08ae0dbc9648c45087e2d1a162c2c51e91090649e857b264e053c1208f5315ea2bdc142814f09f2446caca8aed15de11a435342418af64c9c1209327029e) (ReplayFast.packedGroup 6 0x3e40149099079a60ac1ee87c9218e154c2068b308347412c7e981a30fe221fc1228ba516191fc60d180a50fe20802459c6bb01c61aca0d1c0a520963f4c101887f048a068a416c979209516de12282f1a7a62082052c007029e3f4c867904b014a38fc11b840b04c209740fd8da901f209ac86885d905e21ff45ee8289218e1a3441642f1800e053c8258fd3219e029471f8237081609840fd8da9005203e402b85b6814b412c7e990cf014a1a34349869f21a2431c2ec82691d1e235417840a5a0963f4c1348e8f014a21fc4d2885e90ff0bc482540a5a19e3f4c82582691d1e001c0a78fb30462102c12c883d014a36a241ec5b30462001c0a7802d04d645a486880ff218e1abc41e41c983923d8a43bc1f7160d21ce1d4914c90bf026412294a28c3b187482046bd87b6634c35e48458e96546a41ec5d911a920d60168bc71af920ce4e5814f13fd20c613494bd1d1d20b646a8b0c904309ac8684807842e032a3ffc52912451fbe3f5877e8fdb13f428387c88fd7149ca0747e78a52517a3e3cb57029e2a3a3dbc41523191ec620095ce8c8b49ec92746438c8642f41ee8da28c870f5c1ec8da68c4312744ee461f8c62505230ec0f51ce517ce39684e8811f20f404745d191021f222bbc6d9235510e62bb843880cb15740ff8acb00ca20ca2c0d1930e6915de07f80f91c6d042e7338e810552394a05dc10b1b4a03dc6af40b7808e013c2194003816e000c05d43a381c20e8c8b5452189b214cc3c9446d800a2ffa21ccd5701fa36ba1d1c05f01c107d66838cf9094e310a0dcc5b322b635f20b3c3db1601042e07f80f31d15041e08483968167070c317408f939609ec531405581e645a201bc16709d100ce2e88da90842109c86390c130561a542d597690d79001e8258033011e00dc0038055048e4f4c21c405594124002019c037259e3ecc8258033219601548638107006d00ce7d98037011e189402a85d90d5600cc10b95a11fe63ca49e984170852070c3a886850efa44942279115073a474a019d04b000e07d47e982f1011e01548638037000e412c8a38e3f006603f405d87b522b202cc74781f50ffd02ce0e18d0b1a1a01646978757037243041cd804322fe200a047c037000e412c868808f165a4b3a047d04b21a220b402a90d10166023c35c8037218e412c34c8247148102ce02a90c7006e412c7d980b32196041e0838e3f084e562c86040b3a096434408588b280ab02cc003904b0746015221cce8f03da1ffa1d1c0b30872001a059c0370842568471f841b218200d4003904b10e61fb43db918301723a3c0498b10806f001c82590cf006e02cc865869d0a42431c35d83a31c7e03f40f68fd304d23a3c4e5810d1ec50e8e8258037000e0e8c23690d08a43412c01b800708da015686881ed00aa3f4a236c007006e10e6596904a874707b47e982632002049e12285e8816700dc047c1fb000d00de867904b1f6608c404790c70166432c01b8e3f020f03f40199177171500de82580b3011e1aec86790c70d3e001c01b8fd304d23a3c08389cb04f6080470c8a62806f3ecc059808f219e001c02d9391000e412c86590c70d3e08c42d990d13072286c2e8887f079a0f5c8ac8875218207c47a085f3213600dca618d031df102ce825810b1fa60bc400380a5814a07f484d40a5a1720cb417a907c811f433c8258fb30462029471f8261006602cc7e9810b21961a745c590350fda187431187b721a2400405c808f22ad02ce019904b046216cc0038f410fda1fbc3db888304c602ca085c1f5000d02ce8c1983b128a4002052d0cf20963ecc11885b3000e342420e90c100760294865869d1e820e9c3f587ef094a1f1c44188210aee191432185f30eba151c30f86210e361b2cb6790d3115222c437d8521109a0a648578127028902967d9803b219e412c11885b303ea3f4c7a087ef110660ec868805585e2038c5864007a09636a40038055014a085c08590c701fe01bc71f8e050c560e8c86583dd012246547474091805202447c8872901650e8e6d4904b000e015405282170216431c0378e0503de3f4c0d1c26b21a24f4c586406f81fe109c86083d900de5584865406f805e07e40f7909b1fa6015c03787ab105e0e8c2da90d305ea458c83e410b842e106c21090c11c7e381401780f9021643449e98e8f012202cc3da915d0d7a068c865410b884238fc20d90c10fce042c86540a580aa001c6d4904b014a431c07f85811c7e00a405d87b50f5a10e486583dd000110e6003904b135a0154003904b1b5202942c08439048e4f4c2364439a096434441690d1209636a486380ff048e5fa4747811f0ba610e44ec45819b520294863842704a643041ec858107ee28e22c0c1ef1fa609ac3d890d0814b106c21090c11c7e00bc07c80bb0f6a457435e90cb03de3f4c13590d1100e26b202ac0071b52412c86780a51c7e00a411b80f901761ed43dc887522ba220c2c0900100aa431c34f85771062432c2d38bcc906338fc11b802901f202ec3da87ad03de3f4c02b806c8b0308dc31189a721961a742c04055846e01548688d0b1a1a201c86586bd2182103420c8b30900f1abc2ec88d508db3a3c0d1c1ef0ffd01561358bd500a9029686780072096029410b979f0bd236a40d190c701fe434408590cb0b4e0f745088877108a09ac2368fd30b63)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6642829003246a18742a792b710660d9c0a78b63068a2d841a685f7016118764ec90030a9e141495b89c12236296c91a8a632b2a18724ecc54f0a0a565491a9003256e446c1a289d922360c0c1bf8823104e21644ee955f13852776ba88ab314d527664198a7114fa26b627b80d131c5269e54e814f16c92696540814f169126665b0814f15311ef650987bd27b124e649c8ac886df053c1b747ad8bde1eb2456c8ad14c5261e1ba834292f70b8c0fd873892f320fc3c1494587721e3a491ca7313ce2a2248dd85b241522662a5897a905b0a1c1c048218a9a5bc2404c9f7029e270a402c471080252123e8c30115dd0d3638d834c8f5b284cb89927e8f5320147a682c11e291e4618e8e628d573684a5b464588c6601444b86450e41035e366818b0a9617bc22d87212e36225c44c87d1115e2f940cf8767027e04ec06b46458d1e246a321c7db11321c842f78b330316472a30ec7a914b90dbe1b2836f081516c68df9230889318fc141973b24da144cb664447868a245a0f9c2950685077e2a39204839303dc07e8d4c80df03ec6dd40578a8e5b3a02ad673104648e2016ca9f0ce229fa003d04b1b52015402b81df209636a4003814f00aa072486381f321961a8430e806f0392431c82581f321961a846d48007029e111c0f58fb31fe600b2223c1f30392431c82590cb0d4200cc003814f1b520f7459c83f707422d5c02a86451166109c1d48e0513a6102c9d9866516c101be02a81f30392431c8258033000e053c6d481df1fa6080c13590d100de102c1318247200107ce0ef917d00aa072486381df209600cc6d48007029e34346858fd304d643442ec806f0816098c8008247215a07fc22584491a5e42e43c881651ec507260ef80330391077e747904b130e412c6d48e8f01e600cc003814f00aa26647e981df218e20b49b49147023e27f4892948e83bf0154685882d2f9a4da422290b9083e21da019d04b1b520154019805781f203fc71f8421218d00ce02b90d103be00cc346904b1b52001c0a7805503e6190c865405783be513c02b41df8066412c02b8da91d1e261c747904b01e6077c865868d000e053c02a86ad218e0f742239001228e38fc7c887af10020a2421ac2170869111e74782652095077e02a86ab0b6100ce02a8057088e513c868904b1b52077c86587ad01f200cc71f47ada0960154a2790d10d2e001c0a7864384ce400430ed7e91246085c0168fb2888f412c747898700ae015431285e50c861a0a0efc057088e077c0f9c05703de07ccb5941dfa1a2077c747444780aa07cc1c883731a5d015e7e9904b10423f4c6d4844720962514865868d00ae001c0a780550d5a431c07f83dd04d23a3c30e828904c61ff480087ad228e20224a2c0550d56208230ec21727a63fcc30e8e049013572471f4447901236a47e98057000e053c02a904b088e431c07f826b21a201bc4a290cb04061a841ee861d051238fc5ed87fc928b0154697864386e642e2037d04b00aa085c9e98ff300de3812223c8091fa6111c70c8206888f412c02a88210c4a111ca0a45ad8c8616b2491c2472fd123560a78a709037189440d43a5805e0e92418c831120122ce5af814f152d21fe5ac814f152121de2ae95d08b5b430c6d283db217500b62d6802d22d120f627e86d90e6520c60a7895a8de30e741cf86f08fe318ac0e192a32ffd1abe31586ae8daf321c660822f17fd1abe3a88c2a8d171b6cc06446d88da330230ed48b29cd17466e68e35094e38f22d9c21d1cdd10e621c8d8b1c2203ec82043b18dae45ea178c5c330810296c738dde80ab029400390cf029e174402a904b03de07b48658da90d3a0bc40938e3f046e03e414487fb0f66513c7478029209603e486782371f5d0bc68678055014a07bc86585a70ba2412c34e81ed1b5207ac003814f21a216cc1cb826d1d1e0bc41d88e3f01d6044411b8289218e1ff41ee8875142116ce02a80a503de432c86785d10d66412c34e81eb2136001c0a78b570b623a3c85c832d20fa16cc0e98af5053e56022d9c007029e102ca1c823713fe269471f45b1a1a2077e136904a80ab174405281df0b62179402a8b6f234d015602a8fb28b63077c82580a521a216c4130826d1d1e0bc4b5245b1814a174482590d104da16c20efcfb3219e412c11880a50c3a4e44a27805300b63a3c6d480f310690156867904b046216cc003814f0d1a513c74781df00a91876003814f1f66433c82582310816098405290d104da3a3c1788f6280ab36a4016805485e3042417845d1a0020294825826721a220b4a278e8e8b6f1afcb2742f180c25a6205dc0bb0c3a362a083cf4b28d5038e00498ec814b433c7e980a52096038c0838e3f0b6e432c2d3869d04d23a3c17888770fe116de867904b1c7e08dc003814f04d23a3c17881fb03f236a41c8826b01f243442ec863106e6469c345868d0c2a1abc14490c70ba21ff4860915d07b22f7a178d04b04c20bc2083d04b1fa6041c1348e8f0b6e412c7e988310405041e82590cf020e1a34349869f21a2431c2ec88d51331068e10b8214820f412c1348e8f020e3ecc41e8da903fa2c1a083c85f03f2041a071cb0520950296003814f1fa6433c05290cb0b4e412c34e81a31c7e08dc134840b1d1e098412e87f11166038c043883281c703f486380e310411fc66868d0b1b52) (q (ReplayFast.packedGroup 6 0x256c4ae830d0c2e2cdc4708b4308ea1004226868b157d0b86058871106ca102c18680ab05c606dc17082e50afe592c3cc94d10f210b96186871105c2102c2ae80ab0c2e523c17298ad063a398cab78f29092d0b8628582e112f605f224bcf2309ae4ac2172c497102e039472f42e381621c4418682e505c66032172c0b1010e1c44186980d05ca51ac56540b180ae02c2405cb1926f51f96055882487cb1f94055880b029e1c6c1f2882586ca28fa405c71b07ca4cf4b84886d105661bc3f2c71b06be0f94058461d96b614fe0a78a9280af0d7c02b89a707cb0f9402b82750c3a13d40a783450606344490f86c91ea22a2c29f92dc8c3b015c1f2814f01562a4a1f2c05701560d7c1f240579016015c30e835f14ca20944e687e500e62a22412d717105249040558a91220e5f24491480b80ae18741af80ab068a29940db8a910a86112445987e51512054c27f880b05fa021ca1b925f127629ca405c909298e13ccc1a8a728fcb0d1453280ab1522150c4d947bd85023d4202bc0572e1221b4415861d06be0d14c33970910c2453c0d3851f0ec74a9c36490070ec51eee57e8a6080af18741af80ab068a298418196d506fe144c28f882523ea015c3b38c51150918760a7835f0f7a25944b180ab16b21d5c30e8a012a622d4424e84ff13ce05542a98b3b0ade13cc3dd8b468c3b062c0a7861d142622cc3e6914f034a472c0669565168d1f4617082088f7b5de43de835f0a96053c055834503161f4424691110fb61f3c2fd91f5033a067c09c80a9061a021c08f96b305c61f4c9598b4c8fa713c4365934709511f46055814f03161bae37589fc8f7b4c1c055835f029e0d143e3863f22221f6c8fa8765069a1b2c2a98b4c8f7703649d847458d921b2c3a247ad815e343a3c1c45f14fd18762a5861c8e8b401c2b847438a965c244da88628dd71f9450946458c7e44a4b84464380563dda31ec21d2031187650b88630f9e47d49ae45f79c6640f411b90b2898746cc4c14491829e02c2220c2830502272a21fc6cb2a010ffe79c8f2504c63d1a1e9c49131390ef641c8a98827f292c4978a6c820b26c46ac40d1860a22d2055c10501a2053c05585052b2a48d42a79003256e446c3ab813f101220cc4fc8a0103161c4455c413f820a1d5c068814f01561414aca80e90a9e15b422b923520064adc88d8559027e0ef45a38b3312a262b4a1e818b102e0c7c13f94db015e102cc4f836506322d24577886f159a464c4538b40877b446c801854f0a0a48d4aca80ab01a204143ab813f029e15b422b92b70ab20ef438898ad102e0c7c0c5843f0f0e595420584c3313e0d94a028b3d15da0ffc8f9853d093a2cd21ded11b2006153c28292352b2a02ac06881050eae04fc0a7856d08ae0d1459d818b087e5d443c3840b0f9a1c0c38a989f06ca202c5b284ef0a9622540ce8139302504fe0a78b5f16722d1438888da82772ce45a2818b01ad0416068814f0156153c282856d08ae565480192b72236041440489f9140a232450083bb221e280c795864709322e1a082c0d10316053c055854f0a0a15b422b9595246a400c88d834502762d2c5a38b451666254409f89a5313e0d9c795840b15de2d0405782850932050c2778105110a0f4c48e413f8a0a5654801923501a2053c09d8b452bfa2d2a09dc0d1029e153c282856d08ae400c2af8345027610fc2058365033104ee068818b029e141491a900322362d8c59c80d78f06500c49340d181561414aca854f0ada115c80192b72236035c0688a651382296c52e87d30e221d5c09f40d181ae02ac2a785050ada115caca923520064adc88d875701a2270c41989c5139a1c4455c80d9027503462829595246a0d140688a7d050e033c92981aa81a3035c055854f0a0a15b422b92352006446c1a280d12ea2208c41640d181a21d5c4598a710e2204fe3c3813b8a3a501206bc54f0a0a15b422b9595246a400c95b911b01ae296c52e87d3115a0eec22088430fc606aa06bc505246a153c80192b7068a035c419883913a1035e1a2805481571414aca854f0ada115c91a9003256e446c38d861d029e17dc0558aaf0f7a035c40485ef313e102c072881704f239e206bc0d70bee02ac30e854f0a0a15b422b9595246a400c95b911b0ab20d140a7818b0e961ef438d8aaf313e102c0578285087e2bbc59992c90bde1eec4e940d786ce02ae30e818b029e153c282856d08ae565491a9003256e446c1a289d90f5a0dc410b80ab101227e44f288cb118e280c3758acd01ae191a055c18b029e1c6c3228b4915de2ccc4a789530fa2152cb1286cd09ee17bc321870713a61c8489887cf11322f9444b85170e861d140cf863d027604fc42880ab077a0efc9c74645aea222a406897230316053c59e8aed0a961b3418087670eca146c32247ad93b218740a7854f0a0a565480192b722361eb440489f90bde0d945f7840a8f5b276430e814f0a9e14142b684572b2a400c88d80b1029e10fc5a487ad1665276630e814f0a9e14142b684572b2a48d480192b722361ef64198b392e4a2d123ddd57d1c2d17de30e855f068a066430e854f256e400c28295950316053c2fb89f9140a1c141f145f793b218742a790030a0a48d4aca856d08ae0d9c0a783450162053c3dd8b4b16920d342fb47bb829e03443de87bb16d1276630e855f068a) (ReplayFast.packedGroup 6 0x2184b84972d09e62e123ccca0916022c1c3ab83730aba0c2cc5581530fca13fc1b2849d071e401c37a8799010a01ec0b1808d0f365ad49238b9f25820cf4873917e8f33401c3ab855d31560d9424e828f09ce056c3cc8acb173e0ce4960863118552c1e504830b31560d94c1f8b0496032824580875706e662ac126830b02a613fc1b2849d072e1c2444a81d31546594437a81632d692c0650498ab031615145c88cb516012c160c5854517a22c06bc48bc11ede28c250fd559143d2b3e3709628959b0234a4b45c983161514a3f85c9115222c48a792412f620692371cf15053e3c5a1bec3a9249a1b8c24386d906f9260e0c598a910c11c2618581d30e124cd209ec0cf130504ae09e812a95930dcc1b29598957b0cb455cc65d04b12ade4358564956727c4ab189f4955f4dcc5194a1b8566547a50ac5fd12452846251856e941354c42b849e7811a53da490d34105e6248216ac4ff051e2af4ac142cb85aa0b2c38449dd8b2a166c3418f8693b30e84a6049b58cda485a304d8ff0c11196e3839184887b10f44e342d981a60b6231bc65b25c118262848637090a154c1d4924d0c1210b4b97956b13111d8e09c87632c9526ce2338f6c936311845a2410f821e412a4bdd5871e9d254e7ab8f4f05ea3c924a8c009002a05024a7c68f20b5251e9a98eb2927735dc7a380f91bcd24be2698715233d248ea0b86132c96172c0f08ee7001207a4aff492183ae1692480c49d179d231e27e88c691b713d494686c928f1235e308971c919711942f794de918f17f42bb8ba28d571a34355409181da02422c0c6050b0118261cf8608916b02ac8654637a8ea18da099c52f02651d0e11b8742915b0d948c748a78632345a220c14f0881226610b94388eb70d940cc42f38eb60bca44ac3652d351b8e28386e2910b4b0c071485186ca30ca41ec70f10791d363798f1a8aef1c3c2bb42ed86ca0bb2174c36505d10dc61b283708d8f1d34363484386ca57ea416c3652d5d209605598088fcb0d9492c47d386ca2f223e8c59124c1040613f81008f7b13645cb4791842e336a0c9c01d03251d8e1b289208c132c743044637963a18da175c36505d50c5618a8c148be3128c2f841878eb6061a099c4a3026518b626f862c8e873f745d8405780ae2c3a375c3652da11a2e02b961c8c8b02ac85c461d86ae4b7a226c31318f9111e8c9885c86df2ea4662873886cf03348e496b286cb0d9c02b435f84fa2902170c6f3169d02c620084752e9254a499440578156015c170844c80af02c4170805706be0b92058c2e1068a02c41b2868927ce55da058c2e1068a0d941af868914ce15140c580b1059e280a058c2e106be299c0c5854501620dbc4d38705260a0f8c43089a52f7a2b3c24083bd8cd203342e9436f85c20d7c533831105c20d7c05883452b0204e44a38bd316790b861b780ab00ae0b84223836f05c2015c055835f16b90dbe170835f077a0d141b782752fe10dbe055933714c10bbe481814f12b90b8602b83450a860dbc170814f05de0d945238a9f09ea508a177c2e1029e015c1b78543068a0d9452382ef13a262ac3de84ed15190bbe1b782e1029e015c17798ab15190bbe1a28311016213b4915851f23b21b2434542e180ae0dbc2a180b1068a0d941af896b12da102c534818b05c22d9cb84874310c2218c502883b0f9e17ec8fa849b033e04e4054848d0fa62d5424e84ff0aa649441778b1d13ce1b242b78b3f254e2d2c28d8e7685c3015c1b7835f05c10dbe2a180b1068a0d941af836f0816053c8ff93c30d92290c9099373147a13cc0a9861d14710dbe1a2836f0c891a2e043861326c21f444b8464586be1d041a28645196a1d8c5324645996a484cc558a5e8c3b4d849ed453f9952344cac44223844634dc67b44978bca1ae2248c8a9187222c21b7c275187502c605580b106de11361af861c86df02c402b80ab06de0d7c5ae8447829e2a521f2d1e70ec90ef624887e486df0d7c058836f0156298422387c686df02ac058835f06de1f1a058c05701620d7c172835f01620d144cc83bd14ce0f944d397d325190f96c55949f16a50ef60a783bc85cb2da40a78aa0816302c41f2844d0e82481c460882b117e49041a2814f06ee0d9452082e506065bca226c741068a235a1f2c0b1029e015c54d80570162053c1a283650892291a172c8b33156441c54340b186be02c402b82e105ca4cdc53142e580ae02c417087410a860d141b2840b0c7e570c90888a885c329a40c598ab24562d52058c35f00ae0b843a082e509ea02c465b8a6281631d042a1834506ca02c2172d67714c90b861a28b6714d22d8c27a83652516102c431863f23ea1d94365834d0aa60812058c6450815015e1708057015614fc058405780ae0b8405882e5029e02ac480890311350b96058814f05c21f941bb80ab068a11243e342e180ae5fac02b80b1029e0ddc1a2836505c21a244cc82830702496c27698ab15150b862a1814f068a0b8452082751ea213b4c558a8685c3150c0a7827d1ea213b422498ab1479015e058814f00ae0f941b28a4281630d7c17097eb01610b8e76f9053094e41aa170c3e501560b845ac8b5716b629840c5836508161bac04380ab0e22142c1b2840b0c7e062c2a5830d068a069c3ed87df0f9e47d441f819d027250dc17198890e710b8e388850b0062))) (q (ReplayFast.packedGroup 6 0x4aea559236820b5f8498c82c281e75bfc08280f301f2370a094cb91215d035ea7d8b2119762e8202dc313027a09348f180d7052204a40e988a7315615c42a4849914121c6c14c805b06260ddc5bc899f144a268c4ce89a1177a13bc0c591110e1a24743ed87dd077e1f3c2fd8811015a0bac14582f705f604ac18381e3102a26440c0879d00f655d2126d00301ae0dac189960f0252074c02d8b6f049a0c544f3835105d228243458bb9177a2de40c581692d0261cc0c08acb172611cc3d842e986ca074c1744315849a25dc5dc8bbd176a0a9e383889e849b28bc5129563146504a606b81d3062609348f182a70a0604a41b542a780b62a4c12691e301ae016cc5588690ae10936189813d00b6035c8cd8c3e81af0c4c09e8b6f00b60c4c1268581054e0c544cf8a2513462ef40c594ad176a51641a88b1324ca10f41798b7901ae2e4a18ac2a706260d8402d8a090a8a12942bb893f062a184c55c964b155e13cc505896f2d1224845b543158a8a225457584f311750a9e285831300b6243448789cf15422a4c91b87e3118252a454c94590c260c54387964b08ae24845038a80849b0c4c1b0839716de016c61f89751646267c4d18bb9177a066438383010316069c3ed87dd0fc617ec42c881111824bbc17b82f9295215c415381e3176a13fc1a88725040e080447f8b1d00f60934928497580b62dbc61f89770a8a25d24bbc545112a2bac27a8bbf26222f124bacaaf09ea13cc5178b832d1221ec5cd48bb9ede2dfa44aca33295a28aa434c4ed16911f662c986050e264b323cdca5714122c8a3b1c69b208504a63a293a50fca140c3a2812923b91d1630297b48e132b4439d41298a9e02ac2ac964b0c1a1c2413082570252103cae847098a9e02ac2ac8421082209640e182110666102237acd491a36129c629464185623c3a19fc07f2cfd0cf6317917f004a0cf414a833e80b70c4c09e805a849b217437d8b9f0499122603d9200849b45fc89a820f10d104f605581b3072d016e126831306c219040e9805b0c265fe4a7b964b02ee17f202dc64103a6122412691e300b662ac45385710626152c1b0933702790d9eaa188be827b074c5138bb716f6062c09e80cf04fe11a427787db0fbe536c2fd87bf015227ac1b38257065a39d2320c489049a478c02d8b0f03321d041ab8935126e19043098c1928b219a458986b28c83122402d824d23c6066455b8b0f23c62e2c0cc4489849a016c50498ab00b609341b0848915720c4c50484fd0c26505c2fe964b06c25fe48f1854b0c82324c1898a0909fa184c21e85fd2c9615dc8f19689027a453c43085cf16da25dc4904641972a0d5c5d6904b006605a40f6857d1fa656fc13490731d1d1226126805b23c6122465a8a091306285c2e797e31702115c1d4808d23ad1226504854b172a324c1ab8641145a1c74506424d8e8a122402d879b1386228402d84890e8a1e6c4bc89c303a60d94189824d06a21bd4174c153157a0ba237acb910fb1093624481d3049a0c4c3b1849d09fe054c44a87090dea594403d81632a7e5ad44ba47638912074c02d831311761f642c387629387074c12683650626282424e815305d20cb4197833104b2464412b4979a502122245dc68b02721f64450d33717751f662b890af0fb2211a3cdc36b09111d168cd848996de016c583874516de016c244879b266e27d2244c36115721f2c504818b24ea26e432e848914611e6e99b98fd0f351d165b7805b160a2c1a02dc3130e8a22840e988bb0c2653dc100805b2722184c32e86b291772dbc45d89c9152a2a443a08705222d22ee50f88bb27862dda45dca9f10d62c02450cb6f0e8a0c4c45d85810626184cc6f964b28b210f4381870f1142240c4e48a9514de248491b8a7b12f21f7a450c8a127464a2445f84f323a248dc4e148a193a2244c53b892111422a0a45dcb6f0e8a0c4c5978a951522294490592a5060222ec27b881114de4bc430a8acc965f2dbc5bb85430f9613d4551d37314b1287e4e895631399279e30a89e68e8b1d145978313143e325c59787411392272c2a1870d2416565c45c88bb138647d4408808d114e185c0e98207137e078c17c82fb05362e3250fc745165e1d045c293cb117e49048e892372e1227223a2d1e30eae287c1b98313170a1d1464f8a8f04fe033c73a902f2b4a5aa4180818114a11d163ab8373139213d4b8487070f9621944df8859154617b43a2871e96df0d845b74b8b86ae2e2a583cb0703312e5665a89f4972304e43454b8d854251fa5c5d5fd163d2cbe4e88a95165e2a6a5c3c3450eb52e164e68a9d15222a5c597c5431edd1e6e5dd8bc50f362cba5bbca9f139a325c54e4a1f86c20dcc3ab8a1e96d313442728184969315045574b4188d65ca255cc1bf03862ae2598c5390a5210b4129842a965b36d46d684a71ad52c4620d934c961f06645de835716492c361ab8198960f0d5c9254ab793da0d5c5124aaf956e2aba580c4f50aca5c24289851124c62a8250fc01f0026002c00d8a1e8fcb4c64a5c4799831628241b2815306161f943cc98ab214e595cbc4815314622c0427093da9463062c93a8a31170a033c27993b08f3728240a9830b0f3262ac1b296570f3609343f2818b2f122c060c5854524ea069c518914f10c249cc3048b848f3728240a9818b0a8a4a3c5e89111229e) (q (ReplayFast.packedGroup 6 0x2b6a0c6c0812b760634a52818e831b0204c55818d010256ec3448cb50071063601c81a5010256ec3448ab106ae06340d98139288906ceac08038834b00e40a7840b035e0204a52818d810256ec0c786890aa648fc2c286c9007206941ab818c834b04e401c8be510c65f8c22b81a50ab610042ed842d0c7202a442a8764834b152c5f287db0316126c0d287d73036278a0c7c68900e600e45868aa8831b4cdc55841498072053c20591e3010300e40408149031a1a240c78b0d155a4e14558418f831a020401c814f0816063c0d984a5036a270c4d089de8367053c34489e70df6407c7bd418f829200e4040814f08162aa456e830106e60c4c851418d8072053c20592af029202043ae839315522b7401c814f081606645708661133e15542bd83010319052601c93070072020455681490d120d5c0c5927515d2053c2058a09034e5604650914f027206bc43089df0b9e250a0a4c039029e102c0408aad14121d340a488dd029e102c9578ae9031b5a8415183131f59052601c814f08164a4c2798ac514120204556874d0abe0bf4046814915d20d8c019829b1a7a078c0ff4149829e4abc205408180e600e40a7840b01021a243798a09255e2b84a56949915b5020601c814f081601cc5648081266e2b82040c75d029e1e642054073963600e601c807323c6020451c826b007201cc18b8f590365020601c8081147e291c3868073031a29042798465137a1a24bf9899f0a8226d2040c18f00e709ac0d980732a0e28fa039ca43059a00e438384f504d606cc18990a7010e04e4185868900e628d4a72899f09fe1d3403b8aca80e706cc0438039214e291c135818d148223ac473808100e605244cf85410cda485c22b845f024659e451d430b8072290c18982cd148e13d413592a526e228d2166c03906e600e443886890a8600e438384f504d6063452083132cb60e3c51a83450d9a0c04b9588ab0d3e40ba0c6c039036606bc0c68a4300720c5c1cb83650a1628520c6c039031a28fca4c8689059a4f0c52342cd84d600e4166837307290b3601c818d147e526434487cb00720c2c51a426b807206bc0d9418da75a06ca01cc039147e0634521818f8a0649ac0d9418d807228fcc6181b2807306345218039031e1a241358a47059a28ec1af84ed13d6267a1afc74117ee5cb2166c26b148e00e40c68a43031e1a241669421036613cc8bc8a38859b0b340d9426b881600e40c68a4303661d5c1358a3b1e7a0b365208465275628e2135c757031e1a2447588e708b2117c51c8a410a0e1844a1e8c17289219dc33981e505fa48cc4cf82cd243d063e473818f14822ad447588e7031e290493c899f036609ac51d84590cb2235c51c426ba20e2184523845724120ef4bf3418f88ae06cc47588e708be119451d8a390aae100428394812fb254a45148669133e4f7c1d592092216291a0c6c3d508150516187836e807309ac523840b007228d40a2868907aa290c388887905fe267ca41886110da453c4158383123e06aa0a2c40b04d6291c01c8a3506965f8c436882b06fe0e041828a432fd60d7a01cc1b311d623a447288e705320f5452183110a161c44a19889b31561a24520899f2fc62184431886d10ce453c2fd882b1116069c0d5818f031a09f4ab391f914764eac51c8a072b9650a401c81452e9a1f12503c6c90ebe4e7248fc27d01b229049bb8a3a84d709ac48f8c7f0d11247e3799493133d09ae2058a3505fe09ac51c8a3505fe06ccc3498fb1482078c48f426b9dca63ec13595cc937b150cb2941b3937a283451f81b3147211e643597c88367287c52189bd0a0e21ac50f8a43141a28fc0d989bd220e281c4cf846b075211e45204a1f941a28fc27a89bd246e453c43097c929c25cb451c8a4116e61a22506ca0d13ce63bc0d94a0d83662834c798a42941b4aec4de4a07a9065f8cbe49817133e1a2451c97d9148506ce5068a07148e28ec4de80d301ca06cc50f97511045287e4de839304f623ac473838307020d2c51a83031486226c92b8a408367102c0d98e64941b28ec4de9689147d281e51d89bd0ce2281c96a8a3e940f26f406983930e824ee4ae249eb9476239c2308459137a60d451c49c3933e44fc4e189e78366102a4e1c99f1386053c56f49c3a5762eaa4d0c40b06e659a427c80eb0a9a15b495c94be933f15c4205814f14792486490893e933b5e7c10d8235203126460a7837713320d2c529498392be053c48248ed9252053c476445d88c6117459c49798386534a4bbd2d120de43e435090f092eb0924a4a496f98b631841348c12929f253c82b90610d22418a4a7c94f0d361a54834494f929e416249fd0e50d321a7c87a49218d2e1a8487648bb843637142538e02914f08cc1138ec7094e3f7a44fd36304363baa44acf211e8e086479c486990d208b411d8f4290d33c4c11a8f1c902b08fc83647b19bba377c1168dd88f3b0adc7bd4633813e18d4319853c8e4b12742a980c52e651a2e1158fe8887b37c48d28f7e814b639cac880a4877f123456a437d84c63f3a1b0c0c70aa60df202dc36100b50dae2a986d2858f0ea424382c680b7016c189983e862b1c4c5c442c38aae1994b3382c2860f27345048a2285d7244c50489a885d328244df42c38e9e5522126c46f1ad906064e88a09144d016ec4f805a827b2a6c5479563152d) (ReplayFast.packedGroup 6 0x208a106c14f14a506d6293952c810340f47fb821f2165007e18981af1fb500660d7805b0626429c043801f0032020456540d1ab8e068406881b5062e3f6a0dad5c701d106860d780e881a3571c0688b1f293203a60748af281a3571c0748af300b60d8c0688aff0ea224d4c1a85572c620684bd190a6834302241898aca81d3053c52840d18022155cae383cd126a034452881990ea203a45858475080254a40d09329018a28420d0cb9d034201344a340e988b603a20d0c0110ea2155c2b784752d090346ae380d114a103a60a78af300b600e459085ef25f22c92068c14f255e2bca040d6592f49007e008801312a1006610397a703fd004600c8081003e564c48192af1226558c00840198032007c2aa8081255e00441cd80d109ea1bcc36986c9251603a44329477129103a606895350021034600c801f0de6007c04092af2b26016c01c893701970d4c0cc4081803e0044074839b01a20684040811d06422e72040c0cb029e258400f80190aaa0044040839b06161bcc36986c92c321c1c0da8cc305de15145a041a18196241c479839f003e0064074855b01a21d2c7df81891d2a0042068c0cb034223cc483827d034223cc1b78019003e004437980d111dd068606581a10fc906d600c8a45036d0686065814f12c200441b787050032007c2aa839b2c1a52cc4a682ef0da615145b840cba8ea007a011c4f92b29007e04096ad0031004604080110046266a008c23d00b60064008801f036a032c1664023847a016c040890b034226dc00c859b0b3e008c00f8799266e0a5c4dc837321ce14a41af41a1810206844cd959304790686040890b047a151495789b918d2512c22b86691f0d006600c81a1059a506c1909600803300641c781a08033068400c88d1073906861068081003206842cf858d0dee08f41ae88f312d2256410a912f12563dec77b8365036e0c8486981951ca10d760d0823d003208340a7835c847b0204485814f12c9085610681a1003202040a7820512d21b2c4b2420d85de06860d089030342016c01c820d047a085431f8906842b016c2cd858d003208f4333805b0072167c040858d00321bdc2cd801f21fe25041b28215054508f610681a10b3e16342d1823d163259a211ec5712426244a106c1a10032243a0d0c05b0072006450489a306b202044cd892d0ae2167c2c686f70022008c106836502ae24dc0f092ef0286212c76081a1115e08f43b2420d80b600e400c8a0913460d64040899b125a167c2c686f721a5006604083930756053c00c899b1412259200cc3ab029e0e4c00c820d05de25b4946818b10c2453cb4a96730352258418580cd1fb1083600c820d2932277423a80e8841b016c008859b003e032c10687e487570e4c00c80811226242cab1890287270064a3a838fa9661f9200cc393071e240c01180190022007c03a92af11e6441c436882b0102242c23f9863120d0e76074859f073a1634a64810522710e4e2c6859501d215ac04083930c324abc1c78907121623cc94b8c08871f4abc0a780e900220e744ac855707564ce41668471227219941c7942c875754c417743938aa25be2106c21501d20e7c1ce820c871f0c842b9435f842a3102190c11702121bc214dc05b0a7e00e2040c32105360204074859b0b2a11d47c391e30d050c8614d808101d211d419093b511a10c8604080e908ea0a6c37880cd05de0c844b088f32bba2534232898c8643020407484750536053c483827d05de417c232897c85d736541ed90528537526c1c780e9010238bc14d896d277e64541758321063e240214dc38f073a03a40408e2f09020e7c1af895d29320a6c4d189030e82062c3c7435f871e02042ca801903d20d7c02d844d277d0d7e4798cb506bd0e3e0408955029e23dc0a780811c5e244c1bb82ef09e625fc9b9436f92da053c489435fa8ea25a2185c8c5029e2332135c23b1f350836996931908aa1ab402d80390022163412e8d2706ca07820d9c89f0af1020604080e915a606ca040c08123c61f92040c59f0b461634040830b041a053c462890f05fe0d2c135929f05de4bb4bdb89071016244a106c08106be142c074896926f223cc2a580e9031649d44b687571e7a0832185c08106be142c074839b073a0c2c479892b12d2152ca52895906de0bbc909896d07be08321b7d37901d10c2e1af850b01d2053c46288ef26f2008c0a780190022007c1cd94a500ea0bbc435910681030d7c8ef839b2b764a7c1778081029e256418580e90e224ddc106408186be477c177875d01d2231447988fb2926244c38893772866241c04088ee86bf0d7c8f181b286bf09ac0db430ba92625b2135c26b05990976700825d00710b36074839b073e629a151c99d2f3e3fa4114906c85371c344d4426b836603a4008839d003e006423f80df0196016c89c929f041a053c48188c51ede241a106c8cd12c23dbc4ae41b381d21f94239932c834b10848ee418f80563d8479689e11e7506369f3837e829360bc790408189da15042b2886d10560a1c2d4820d070501ce2288453080e138c1e39233028900e603980390292063a01cc18d0072053c205808114125fcc8f1818b034e453c430928b09e60ea449c418d810200e40a7840b23c6063401c814f08162824039818f95c201cc01c814f08164cdc38691110d121f8ca4c88c123de)))) (q (q (ReplayFast.packedGroup 6 0x4b4c20f806502be021c0b488930e161154047814f080f523cbfb89fc83bf0d9422686f92ffe0d9401d837104a2101c22680ab0d861b242c98139042e003c31c81df222a468437d83cd087e60d422941df86ca02ac1a285770c2e149c0cc8a93152a2a1453784ef03bd149e23f852710fa2a2a293c76511622134a7491ff151911fea44820488ab3e6c81e829d2055102e851840b053a424c1338ff088a706dc4bd444d880e164c01d837104a20d9461686c5301a5b5c9268f4b266910fe7d68f452149102e7c582671f81101e01d837104a20d948828c2d002200ec1b88365001e111c5d3436d86ca210c1b697a087cb33cc64d829d19c50f7e1de853d1a920adc64c43bd99360adc6a543ab9fee099c85a439b9eae1e74790436f8a161ce206bc3650156035a105c345041508be66393491879082e504875a8077004402d864f00720d94007803b1086170caa682d72f4213f431286270c56154c3e88223084e602c600862700b63c8cc8a958e8077016c1b2836f041608bc210839b059a00ec79492450c563fa4808869920350e6e6168ce9064a0c9c191882d197e464201dc22f084e1084105836f00b653441b282cd25a200ec315839b0ccd00ee7c5900d202200ec80a439b884e105c21483290656584cbc5857107361bd44b9853d25a61574340422f86de016c01c83650156088c315832906560c8c9228667185a1cd42e282cd045e154c2b8879b087e2c845048a54845f08641cf822f19aa4154833853d0076103c82f422f845e3034724853d0d42103c723439f99323e6c7dd853d0d42103c7dc42199936303c1178cd684170dbc02d80390416088c213842904320dac1cdc05b06ca003ca7f80190019086602d80390416088c83d8571158208647e18fb7094e3b0a1b7c05b0c9e00e41b2938322ea539c40f836f0ae22b041cd821d073b39444d58e448737407476884a72019073e65e8cd5043a303201dc5b900760f5ca8e81ce86df154c91f954d0981005e1b78dfb002e129c6ff436f843e08ac70e435d86ba0dbc14f87431d8d0dbe75a8dfc86bb371c10f822b053e3832190ced5046e372a177cdeb06160a7c17742c5858a0c8483a82ad21610c8616282b9053e423a185d0271c4e08747f7425f80b600e4115823704be3fa2177cdc71d9d0b167848ee905423bba161c05b1a4e00e2120cf812bea3e720e0c38d1be5042e6108ded1e6a090471882ab1bdd037e055923a802f58dc701400f8216070400b800f12ce24a406f88f1037e07141ab958102721fd2085c0170382042c18c896280430c64177400f802e070408589631252037c0df8021001e071447882c312ae055c27681430616560416288488587070400b88f101be042c4b18929037e0714372989905850c2e0df81c524e23ab47548957055647b2085c0170382042c4b380df09ea24a40df81c511e244bc946895710c621943e788592efa0b0e25e813909360d14934410b8382005c49487cb01bd005e190810b2c8a037c085854305860d141908017029e0bfc48497c12f6e529c27989110d92305c47a410b82160c2a161c10b0642037c0a7890d06960b0c4888757073647f2161c34b038606fc1ae410b829e037c08582c307aa2422162c3450d921e92085c0df0642005c0a7875111fa042c27697c085870c840df81c50dca49c416282c286bb12442a195c30c72096200bc1c111da037c00b834b029e241413e8543029e49bc41c828d0702062448884ed042a1d5c47e80d9093a2f3c47c4017802e0c2e0a7890c858706fc0e280759e423d3c1558f7a802f005c0a789050642053c06f89110022053c2d0859d037e0bfc88195631186242404383191611005e00b83d501bd005e00b801d829e242200bc14f01be07040df8021001e00740e2801711da241443c815700ea60b42768541068a0a32085c345068e18dc01c40df86de037c0a7830b038223b41ae88c30eae02ac1cd810b121a0d2c13d87e08217037c0a780ab06161d5c0e088ed07360d74461810b05850e6e0e181c503120d02161c0df038223b417f92bc821702ac14082c30071037e0e0895b01560e6c46488f101be233c22b818b0156070c0e28fff034e1f7c06787bf264e257c9ec8c950071037e0e088f10316232449481bf003a071400b896706ae152c0d387db0f9e067406f8139019e042a1cdc1c112b624a41aec1b106b90e4ec4f803886bb44fc05581bf0042003c0e2815706ba3ae21c7ce611ba90c2e18581c10b42070c0df858f038a23b441880ab04b20d7c1c78eb907261bf439881a4872702acaab835e871f05ac89f8d2486df0704418430b83820c2c19081c106be20c41b7838f0aa24adc16195a6871f07044788b0d12cd0dbe0df81c304b218e40e28cb30d92053c17f89111f0600e4161890d06960f9490542c3802216842cb858f05850d7e0e181bf2d223e1401c425984b23dfc01c435d8b42163c37f91df0df90c860e088ec861702ac41841c18626016c0e0830b064206fc01c81c311290c86007801d19dd0c2e0df805b0072070c11142ef8c260802166c2cd003e400c58f423d926200e2106c5872ad1007e1068af5047a27bc00f81af1652294c99b8ca1165508f611e8b29041a2bd49578b2b2ac62c9cbf99493162d08f611e82cd841a2bd211ec23d16564cdc529423da3c6327c5934215afce) (q (ReplayFast.packedGroup 6 0xe2477d3d500711d663ac803884e709cc01c47538ea600e20f3c21703cd23b610b915e8caf195c01c48eba89a00e2474d1cd0071239ea8d80388ef7085c3bd4885842e2212472c2171f1d237610b8ce691b3085c67048d7842e528a468c2171855233e10b8ba4919b085c7734891912200e2006c21700190b5e10b82d6918f085cbf448c59d7a00e245dc21731a112c610b84b09163085c79448ad842e22b2457c217270522ae10b934e914f611401c4635842e18d244fd37500710ece10b83b29137085ca774893842e59ea43ec2172d3d030e061803890e34e5401c486b842e4f4a434c21722ad215e10b958c90ab085ca78484d842e46522f4c2170bd1211e10b91628ca3194401c425184a200e2129c253007107560ea803883c3085c0f0424f849e00e21b4c3690071091612280388493092401c40c9819200e2125c24b0071091e12380388487090c01c4211842200e2060c0c10071074e0e980388c97192c01c465d8cba00e2130c2610071096e12d80388cc7198c01c41d783ae00e212bc2570071199e10b866686e3085c1b840bd817a00e2107c20f00711f1e0a780eb0f8e0b3417f88470fa11f1e38088b306061f1c1c18847a7ca208a41ec5d70e82053c2a785050ada446caca845714e244f453e413b815a17443a385050bae298c88d95950275143628680388ccb199401c483194c60b3440fc0cb0725202e2f689d88f8f053c4c24749950e053c5a747478e8e17444198baf0159031e06380388e8f17440568833318622ca2ebcb63029e2a6a109c2130049174680180ac87a34fcc4168d050aa6026a056ca8f015a2ed43e3805b007244443ed87cf0032284c510439985a60b442e840ad951e1f1c9578bb70aae202c97e8bb3132600643798a210ae213c424c891d0a92062c382855727ca498ca2588970f9a211c2eb87490e8e02b492e86c909521c7c2d583d10731202e3e3805b00720b345478353255e06623f8c347245d1f963e38999059a298c4c88a630a861c4417f97c1294e13cc364985914e11f5e1a995808f4b62ac2b887d7141213b42a09373153512fe02d8039097e1e923ebca8f1f562eda3e8c08f07051f160a791072f922a1cbec8a708f7b377411a8de28f4b15c43cfc79f0f7a08cc11a8e431c96129c6e945d19c121e94b1a85d1043a3b242538ff88f7b0b8c11f8e1c8f4b229c45d8e1c8f3f58d42e882371dea42fc25390cc8f3b21a47b08f1904623cea039c63108a9004600880728e4b0044392479b802225e21b0c01106c10cf6008833c8f2f004442b42d580220b520a2c01102891e3e00888c681630044058477980221fc2059c011016515be008856e8c77004431d475b802245421a4c0110691064e00881928eb30044ba141e5802207923a9c011174d0536008814c8e9f00443de474380222e8a398c011154d1c2e0088f548dfb004493246f580222ff2316c0110c591bc600887968dc700449ee414180220502356c01128f91a260088b028d070044a0e467780223cda339c0112cf118de00892f68c5f004497a461980222b8a307c0110ef1176e0088b088813004420445b9802235c22d4c0110f3d030e00880c28b4b004466245a3802250022d0c0112b5d167e008917e8b3b0044307459b80222afa2cbc0110e9d165600892328b1f0044956458d8022474a2c2c011254515e600887528a4f004431744e1802244d226ac0112225115600885a4804b0044012444d802212342a9849d2f25102e2a396ec835f0d640cc4019810e609418981af072e0d9400c43df863a0c6c66943bd810e081a0c2c4cd09b606121d5d1471b050db60ac87a686ab016ca4a41df9f623ef411a8f988323139426a935a81970a6406540a186aa0d1c533405f8022138426d805f22fe0284012417990322cdc5a1845b16ad00fe0c881df007e00ec1b8825106ca05e20c8c191093a00fc01d837104a21fd41928327247e200c6798c9b056a3152178c2f113761b8a178cead1d5e0a7475441df807e00ec1b8825119d1064601f803b06e209441b28ce90fea05c62e197d4807f00ec1b8825103be00fc0b88208807f06440ef803b06e209441b2803f06da0bc4384436d86ca1beca6e8c2c807f00ec1b8825103220d940ef873b0df630b40988157007e08220c8c011032213f40ef803b06e209441258365001e1cd441e82f10e76137c93291050c4a102c1b6439f877a33ca0c8c03b06e209441b281912a9a09568828c2c832300ec1b8865104a209542c987590322236401d837104aa094405586510eb206442c9855303be092c31c8681089a0f7c36486c3096e11541f2842d0a720eac29392d1073e0a7484945278f8e26644598543060a585c5b143df80760dc432882510cc6154c1b2800f185a0c941ef841306d50f7e00887590b2610241ef8cf2889b164c01d83710ca20954128875903221a042a9824b081e106c1b58759093a1b0c1f2853d0817115418f840a8323154c1b280ab080224041928191185a1e9c2168475087f06dc2298f5683bf00440ef85d90c4a10fc1b2800f0b76323c2d2443f8022077c2ec8365001e16ec31285a50c5e1c5421f879527020c7c18d89010df6495221fc01103be17641b2800f0b7618942d28715301a00440ef85d906ca003c2dd86250b4a1c5401d862f26960dc412880ab0d861cb43ca9381063e) (ReplayFast.packedGroup 6 0x2ac54a810f26ce1d2c2ae80b105fe053c0558345152209d438387f10fc2208c4138189101e216417b828b068618d47df92ab1509043e05882ff029e0ddc055834506ea0c7c3a8831b063a09d4c6687f114f6208c8a7880f0356043c548870705f209bc65e8aa4821f0d94007850b0e2250fc363867d0cfe1b8c2c695b3097103a638680b105fe5bd2058c365015602c408780e88333161c3ec410f81560d94058801913da0d8c591834514a206648f18b21021e02ac058836500b60d8c591966923c22944334867b0e06062c58580d9035a1f6c69887cf15fe284cbc089ec81630b3c1b2828314920b3c1b282830b522be42a1828d15ee0ed457d80b113ca0d142e4818b0d922654578924d2ee22bb409c91cf0b9d16a61b28283059e0a3457b83b515f602c44f283450fae0da42a280af031626540cf8af10f9e5f6443185cf15d90ed61b28283059e02c44f283b515ee16a464f8af88b530d9414182cf076a2bdc05889e5068a1f5c1b4854503161eb21dac283059e0d9405889e501560ed457c8369036e22647a343b585060b3c1b280b113ca1d5c2a197c715de3cf47b782cc81630d9414182cf01622bdc146d307051902c61b28283059e0ed457d828d001e18dc16680b107c216a2058c365059e18dc1668283076a2bec14685a905060b3c1b28af109da12641da8afb051a24741dc922315da0eec058463786ca0a0c16783b515f618dca4f8af08c6f0d9414182cf076a2bec146818b0a8a0d145e8958126422be21dad8ad059e0d94141828d0c6e2bc4285800f068a0c6cac083b503cb07943174637aa620a321dac139059e0a341b2887906e20a0c27e849d0eae003c1b08553076a15bc5768819191902c60588aee8b5332d457c428d851a0b3e1b285a9059e00644df42cf86ca0d8c2d48a57059e478c64f8a548b5300641a2805b059e15743ab8a090b520dcc1b2800f0aa618dc8f086f109a6195428a829a8c6f0d1402d82cf0aba1d5c50485a906c618dc189803a8c6f154c02d836501560a6c457851509f652722d4c18b0a8a02a4479819f09d64ea2167c01906c60d9400782cf14ae29644df949324ea043cb448a4f031216a452642cf86c60d940c582cf13ea49d44f942cf8316151402d8345059d043e02d836306ca0d1416682850c7e043c01d906c892322bc219428d85060d94524428386ca20f40a78a55001e0d141468a5927ce06341c082fd05060b3413a990506d221844548a572e5a5f8ca3f86132f2e13ac22b86c90e7229341a8868885070d940a7828d14b20d149f3838105060da452b85430e8212443b492490d265ef2146c14f06ca18dc1bb8371107a2954007834500aa26fc14684ed09e6293c1b08a4a851b0d940a7863714ae150c41e8a55068a0a34bf582cc8c6f0d9441e814f14aa003c1a29367063621e431b8a4f059a13b42a0828c907b0d14b824831a20e293a3ebc36506c62922076ccab1b8203b470a47d18b8e199a3e3ca5d04fa29f23e2d06b20ba1a6c8324187830e23423d2c5c7121d1d1e88393f710c10c3e18785a50e691c96606823319a90b8e1718a7b08b629ba171c46508be29aa00bc01705c5175e4a789210d3a24fa2e8c5910806168a2d5c6012d7107ce12181f28ab722bc215444d8b560f6c84c43d19c56375c1568e5086cf3b8c81582ad20e109c6043811e81630d9400784010aae196413880b1018a1d44251856e827b154cadb8481080254a4adc855b0a4e1134392976a8277441c36896e8803f007c2e8813b153604f4170d4930ae104f600f85d102762a6c386855f027a00644e597f315321d049449689279a13cc53e80cd224a29c209dc13b059a007c2e88a090abe1bcc3cc87a51786558c5df413b8276007c2e88a0900b60b841b38bc3003228b450987cf10c646a4be48b8086cf062c2a2805b27ca4cdc3e69303003228aa170c01f0ba204ec504855524e20b8465b84eb16fa0ea425d42e1803e174450492711782236c25e413b8272007c2e887d700b5007e00f813b15ea298c1708b6106ae066400f8a6305c22d8465a85d685c3007c09d8af514c6175c3a8870d05c2062c0d395630fb61f745af87cf10220d9c5a784ed1092286c4fd43678aaa49c437281390efa0d14ac042e1803e20c409dc01f14c60d9c09d818b24560b821b3c01f14c60d9c2eb801f16c21d0490385d6803f0f443a3814f003e0f5454b401f8bae0f4400f87470f8a053c37987c68f8b175c1e8801f0e8e053c54c98ab24262a1a00fc3d10e8e007c0a785d70f8a5edc54c47c58bae0f443a3883d031a0f443a3801f068e0e4a1e8c3d10f8a1f4441ec2ff003d1f463e2814f0fa20c0c54b47d187a2175c0a798ab0f8f524c54347c587a2175c075814f0f8e2a5c3e287d08f8f03ac0a78ac30fa11f160a788231052485492087c515ce2a621e8c0ad029e175c41e87c71531085e10b83d0921f085c8c04633842e18ca01ccbe100711e6e3cd8038877f0efc01c436186c200e228ac2170a2910f610b843c92175f1401c433d867a00e21a8c3510071242659880388f2f1e5c01c4907962200e202dc05b0071241610b89229207085ca6848fd842e4bea47dc2172b4d038e10b80e28d5f085c3574845908a00e2327c2170c9d23e610b97a48af7085c2bd474d842e1d3247bc21727e523ce10b898885e70bcc01c46e98dd2))) (q (ReplayFast.packedGroup 6 0x1ed43dc887511065ada010c7fd0ff621d442d96b6803702c402d87cb00365ddc532401b80b602c43e584f3167613b45a880b914ca006c1268b468037016c058818b0fe60d143e5958116a204e48d495e5167500561b2801500360c6403295bf3052621a00dc01501620c640108159245204c40368021063200540ac9229029604bcc5998c930fa006cbf5850b0912017c05c83650b9607b409680e1028e5ee43ec86bf12de17c20a3c365001e1dd4a2c862d0d6504b605c8365001e04b438586750d6504b61b2805b2f721b041ba81f280430c6400a850b09120d940078797002a142c18c848900be02e41b2800f0042082412d8085014f083c012402183aa0c641b295bf002a142c2448365001e009402d8065014e083c2cf97eb00be02e41a8837500420d0c04a852704b61c4c09683c70cf217acc6783650f4e1faa096c12d01c9029e00783e11a0a518a010c3510a1612241b2800f01624d5c2cf820f068614b429b80a7049e0084178820902be54fa096c0870dd1019602f8015017201942e581d50a1612240a3812d19124dec00f412d8a160d9400783690b3e574c38484b50c59019600a806d0161017e00a805f06ca60a4397936d2451017e397801500be02c40be81fb0fe9017e1b2800f0c0a183429386130c2e1cbc39680150162340c02f84b500ca01b64bd8f5680cb07540fd8157025a62ca02fc0b9016202ac02d805f1eae114c127949c80bf12241b2800f3192021c0ac87590072017a029c0530d321a7c87e4053a1de1a4c87840298a160c6408384a6802b016c05581b7063200e400a808701620d9402980650052090c19185db0fea2b2c36c916680cb014c1b2836900b602ac18c8581036e00e400a80870a1602e400787570e2250f439d89c70d0a16940de86d900ca516c1278475085d014e1b283690632160400a800f0b12166410886ff00521574c56831f0e8500a602d80ab036e02e400f837521b24014826869f21ae04441328e96802b016c05581b7010e0c641678029002a056c30981e90b560efa014c50b06320d9400783e10bfa0be200ac36500b602ac18c81b7010e184c10481d528626074c14824f04860b3cbf5868d01d6142c05c80150f4e055c252824b0d66513c1ba953f00a616a402d837501723584014806d0f561ebc3d9882f10021b8c1d290550512053c00146e39d264184828889d1fc116a66b085a9005e01b43d5882f074a3a4c70b45a99b7e380c1328e12802b0d9418c80870c260824a1885cb059e142c00a814b094f1f640f4447f86320dba154c5852ffd099e0b7820284a341541eb905e849714b4297898681eb1fd405840f181ee03c46a940ed81ea03b2037cdc101fe01ba05cc65d017105860588773071d02e60b0824b04a202c405c85a908fe0aa4768826704c609947868ec5289e395a23fc0b104a205842d4824b1f16099c13182651f823df4a278e68855302c412881610b52092c1548ff104ce098c13290931f9a513c74340b981720d9423f87730b860c648b0447f816209440b0831b08fd05ce3d494911d61058605c817302d6058412584a710863adc79c8c7b1e8e0d6c1318f24894f02e40b584a70d8f0c6c7b244a784a20ef205cc0b106d200fa01ac03500b645bc25388370f7202e4344c14f281118de64d83a71a390aae6718c9b0556352a2e7c41f23c91726361980a8b53354477144eb8a4e0d0a03ac16b00e90ef603a80b0871f0e3c7d283bd212911fe86e8fb505823bea1dec2c11dd903be79f8de101de397a1c2c407070a44ac1dac37f136227fa1c2c0ad22560dfe1bf8b4308c627f21bfc46b08be27e21b0c0b1068a11fa171c179029e0b8a17bc6d924990a3662b8c370552318a0f2c0ab01d227f20c6c149016103a605882ff06ee02ac1a281e505ee5c14146831901d206dcbaf40e983ca053c1a280b105fe0bdc0c69705051a03a41b2800f2f82487c2798a8d06c229da17cc10703d10bde0f280b105fe053c0558345122a2a52167c61306320ef2141c14b00490796074814f016202ac0f28283152259141b48a92850703a41b483452e0a079405882ff029e0ddc4d385432f82487ca5384f315121b249268a7283cb053c0f280ab01620bfc074836915260d148e08513294e1b44542837f1046453c0c487571202559c53d41e581620bfc0748369068a0dfc41492411046203c8e085130312159c1418365001e0d1405897c109d60bfc26282f7051607941bb8757029e02ac3f294cd08be0b3c48082e2859f0d943ab80e9029e003c480836113890a0e05882ff068a0dfc411880f2f82131417b828b09e613ac41492412382144c2b3921f01d20da48a781ab019a053c1bb8365001e02ac5458a6d294e1b2431787e508be449453c40e981620bfc0a78377068a03a414182cf0e220dc443c97c1243e13cc4e38a6c859f0d1405882ff01d20634141814f06ee0dc4be0921f09e62a34bec8a76850702c417f80e9068a5c14141828d829e0d140c68a9e85070a0c1a280e92e0a02c417f814f2f820dfc2798823229e06ac0668a73101a3e9a141c34501d25c140a78a97059e0d1407480b105fe0e1414697c1104613cc8a78283287606aa167c34501620bfcb90428d868a03a4b8280b105fe053c1c2882924821e0c2b34283868a03a4b82810f829e29ca074c0e9021e0ddc1b8410f829e) (q (ReplayFast.packedGroup 6 0x16ac436882b10c2453cb9d80c70356559c0668a4d08ea09c22efd5670b3629322d5c00f220e4a6c2d58a4e8903053c07580d10eae1204528943d01db295407693e88903053c24085d187aa2952240d37b01a3053c52c8481059a03442e88a4b08ca19b477245d181a21204166814f14b217444df97d329ad1746068814f0ba22184418800f3069174624082cd029e2964bf397d12f7a03348908a4c81a317440a78a5901a2295c3a08a5109020b348b893cd019a449452698f701d917462e8814f14a212041668a59137e63dc5268a4b08d2177c31c88df0152622a2efc14f09020b345c78a588ba3053c2e840d181a21204166814f137e04ac52c4481829e12049918a508903053c52c85df019e26fc06c8a4d090203342f588612f7a19a42e945eb801e441c09e8a4e8bbf053c00780b12fce218488385df149e295c5728a55260a144c28896f70351177e9dc8ae68bb71404aca45d1ab8e29422d5d83514950c56a1f931d062a19f42c643af875249349ac83af0dba100c22a45a98b121742226c711125d00be017844c807f00fc05841a183620682050c3530141160e3ae87988a7307dc46645178032630a258c8ad017101ce0e1807285e7192c17944a79a4e096a24bc1a300b507160e286c308a911263a591bb162a18bca1e87112635040e13f8102827f053c09f4141801e050220fc34f0891103e26f874e880b1f5400f42579ffa095a1dfc3bf0a32145c93143bf8e1a214c95042619be209821d2c527235a11520afc15f13810e1e599814f14d50d7665e835d043608a4667435d9982087c6804343829e0d641a98af8821f043c59d432185322c32185ca75029e2cf2177c67127721e3216bc8c50f92227a125c5df092d07760ee8c81192208d464341dd83ba08b411d8cce83bb34041188cc0839314cc298832103ba33fa0b3ca5b06ae2cf20afca05266e280a077c0ef02be36dc07e8e5a82bf03dcc1e40f18c6a21a4c07406f80de36bc0e480f0828f14142b640f181e23572076c1b1137d01be076806e816f02dc3d88233080902de3d88f3b04723c4a048c3110eb5009e2cf8340801321542e5836511762364457804102be08ac17c9357004e0e94bdc86c10012051c05b8d69179602441c341478e363b7c0a3868d0c260d0a05bc85506ca057c17c83a5278e5ee42cc80b705fa22ec00588d90162059c16b824a82cf08ac309868d00121c6c0af8365115e21540b38efd0d7a3c0a0b3c22b0c261a3400482f906ca0e94bdc86c1004e172c9ab871b115e236442a81670d7a311c6e7821d01223b2a0b3c00905f20d941d297b90d82009c2e5935711b221541ae8c490121002617c8365074a5ee42cc93c702be02dc45d800b11b202c414f800905ae068c18540099176010405b82fd0456184c346885506ca22bc0af82f9074a4f1cbdc80b1053e0bbc20786c10b32009c38d800b11b2172c20f821d077e0ca4434884d02ce0024b098708881f1c6c8139023028e1a3430986bd20490bbe17c83a5278e22ec02082ef1b110e961158365115e215491f42ef804e0d942e582f926ae057c45d804111b24f1cbdc8d9d17ae3554360821d1af6024619480090a79009e17c822b0e3602dc45d8041004e002c1b288af11b202c442a85cb0a4a1724aec82ef028e184c20783a5053e02446d78d891b3636646aa8583043a367c4348d7a81230a7c3468091204a1af481140918d1a107c10e80f9077e231ca5786470286129c84190871d060f6404844a78d7a17e41ee9080883f389435e8e22877f3fb435e8fea874b22ec020822b10aa0d9445782ef028e184c207868d0e36002c46c86b910d20d0c1ae83870d7a3b2c10e8dce870f359410e8d4e86bb3b3410e8dd086873b746b386bd1db107260e48cab1b5d0bbe17c85250b9621541b288af0b92057c05b82fd11b20bbc0584167a11236748429027211a059c74242f982be02dc17e836511b202c442a877305f2211c177c63505dd0be63ba876f0ee6057c05b836511b2215442382fd01620bbc17c83290a7a337c14f8c4c85f3337414f8c4a84570d9445d822b163a1bea125c1a305dd08ae05b80b101560d14364824b06c60bfc5ac8a650e9a062cc478b5082bf057c115424b816e0c04058422b8c7202dc1b288d9016221542e5884706b9057e19180b706ca236442a80b1045608dc0af422b85fa215c058415f9c560a7c6eb40b784960dc40af836511b202dc3b7877505f241b41b288d902be02dc3b7877505f2387c1158fe906ca236405b815f0ede1dd417c8cd719aa18d429e42f985f20c8c17c831d21b20d0c0c3823718050d0e11b8c04864334b4695853c863f332c666853c85f30bc411b863c85e3382c10f8e4c8497092c1c6836511b2057c144cde71eee08dc7a3424b86ca23640af85f683e70c84777400990aa0d9445781471176010400481f2839332ac0e4415f90aa0d9445781471176010400481f302bd051e3b98365028e193c91f97a083e71dcc1b28553083e1bec1b88613206e57fa0afc3650ee602dc42a8371117612c436085cb115e172400580b111da057c1a140b78a5202dc3b984b10c9e12c435f83650af6516437d415f870e1e4205bc8bb0a5214e405b40738bb201ca0a3c3650ee65a2c16b412d8c6a10c2070c329030d0196463811e80bf1d2c474402181fa0084144814f0006) (ReplayFast.packedGroup 6 0x1603f81d1000a0d9405a81f703f25d2c0dd82da816b074c002c1d1000a013c2e6807f0a2202d43ae849d0a62128426b8523099a22bc37f81f903ee0bd4ba583fb1216106c2418cd5040e07243688d3b18162fa469980f90d3a20ca0e4c5350a4602c4166837703921a7414642078c8e1d24143940883a30014027807f093a128c16e815680ff0cfc00281bf06f20d94457824f017201fc0e8820686f311b41bc849688db0de4002804f037e074c4ed807f8a62128c29183eb00fe1e5c2184379867e06fc25081bb0ca21674b55433f800a135c26681ef03da0fec20d804f2fda60741b2849703a502d600280b506ca22bc1b48005016a0d94457824f0a62148c05c843107d60744ad1890b067d0b7ebad8a0304fe2d8205ac49d000a173425084db016a0de4ada82df08da1bfc37b82e731410b7e002849d2b6a0b7c42a97ec88db14cc473437986f2135c26688d286f302d416f849d000a173425084d9099a0de439d86f686f3001420d853325c10b7e00285cd0a66135c26681f705be07e41fd935708364b8205ac0b503f2001405a8379061a22ba1bcc0b50a6614340fb85310a465d2c485800509ae13341fd848708365d2c19fcd351a7e33545f58c0d0d3a03e451542db85b617e41fc407d997a0d74213807c816b02d4bcd82d109b64f6a17ac4d7099a121cb6140b58a6a14cc05a846d19e2001429980b50a1a016c66a85310a460bd4ad1843112160fac241800717d630341bc80f914050bd629980b50a6a18b205accd5000a013c0df84a3099a06ec1ae82db016a08d46728cd917fe107404c8025067e07bc17a8ca28377001426b84cd084e106c03e8cbd0376181c46940b5800a013c0df84a3099a33ac66e835d05b6301c20e8099004a02d419f462d848a0d02305c2db17fe17e6603823517f50b6e2fc82db198117e6119823f199d11b6123834087f30d94236428d980e34040ca8c4a806b07dc39d400589ae133400285f9006a22ac2e0910c806b17e4002828d090a06fc29884a109ae148c2668433112601041fc859d0c9a00d22fcc0050a62135c29184cd0bf210cc886836500fa32f430381ba8bf30d94002828d090e108442f835c892f34fc685823519a9024e65e807d80fa2ffc10d8bfa80fb089c10e8cc0806b45d40e74005800a5c9c298852300fa10cc332849d09420014bd08497048e32f41468483093a2fc46358c73186e024c01a40058a62148c03e8433048e02e4bd78004892f0a34243805b090606da002ccd5000a303203ec1bf0946135c26d84cd0f2e01f41fc849703f244ca24bc245049e14d4299849d094630a4a7f428d89ae13341fa81fb07e500be07c8279005d06160c29639061a5c9a110c22110be182c65e94e706ca319c10d8c5e8443315c11080b1105a0dc41468c3706460b040158c730ee631b2110c4970bf208846334497892e182e42f802b18d917e68a38cbc845b08b436b45f78012505a1ccc3650732095a2f8ce071c36086c71d45eb981a1aba2efc2772bf1174664c8c9b0a7908b65fd822d17e917262e482330d421a5c86245c98b921a5482382391f2d172682082391f2516aead080b10ab70c8c616451180b60c240f0427584ea09e44ff44bf9126156a0d7c1531de1063e0d7818e892f31b462b823b18cd124631a843d092108861108c56891f02ac2a895ea8903002c0d1437781a22922174c62b092d004e9918012835f06cc0d78233045a086c78894e71bb506be793822704423774a738f128343142c2fe40138162004c174805b023b06bc7f9401385d20c4c174805b034222bc08e80b104ee10f4240889b03c2161c2c4860b0346004c04c81e9040e123c0b48376891f016c3cf86a7097d1206174805b034210f4058811d04ee011c224443d91da002cbfd41a185d202c424783352cae4834174805b03420ba402d811d01d602c4288843d09011446174805b01625682247c2e901620e4221ed147163a10f2240c2e90ae22824b1d84ed154511f62e184270b91112682588151c3d0dde02d8f3b1bba08fc7a142e981a202c4174920f15f10ba6068932315e629241748cb52fd62bea174c0d10892034457b84f5023a02c491b9563229e2bec43094bb2e5a2be208ec11d091e0344174837715f6292457997eb260e2bda1bbc0d105d20ddc224d32315e50dde06882e9149202c40078cb515f20ddc5788ae52ac62bda1bbc0d105d254c452442e9803204720d7c2a329ce3ff20d0ca51035e2c8a08ec0d113ca04744f992af034204744f980d113ca02c40078ab315ca0ba208ec11d03434c8c4f6411d81a2279408e89f52cd2478c33d89f1137e4dac4f4411d996a26fa076d67310c24c14289851108f903460d082cd26460684166814f023a295c07689bf01a20ddc52881b72d122bf45268ad314a906860a780ed137e09ec06892bb246e5b1c52a87df05fa222c3888757287a574c4e386690bda30d4525411d829e03b44df827b01a2003c95d96c714aa0bf4388850b2ba6112418a85ed0c2e0b345269785149503b60a780ed14aa0ddc08e83d5034103b60a780ed059a03443888ad3149a036424089c71495120607682cd01a21d5c0a7848f14a2116427987c281db053c2408a5101d603b40a78481175e2942240c14f0ba212040688757029e003c05885ab10c2453c2f58a572b3e0ec42ef45eb829e))))) (q (q (q (ReplayFast.packedGroup 6 0x316415b8c6486bb03a4015434385fe0c0453242f1a38e2982166c6170f91006e0558a610036299a162c0ab16b2006c4d342ad858a0ab411b84c11f410ab61568dc885372a240a78b5084bf053c13e8a9883d7004c166402f995200bc1788e4d046a38fc18e8e40805f08dc119821d219e4064058800921fe00bc025832306b900be11b8233219e0d9445790e1001243fc058821d203207842e0832321ee424415090b303ee07ac6d8802f1fad02861a180a106ed09061b8825f002e1444058838d01ea0904288801705360a6604c801911ed097e0f980170a220c8c1b88365094e006400695be83e7005c0588371071a156c1b8838d002e14440588f89195e0adc7ce40178a2202c41b28009115e0dc41c685310a4610cc2b881f3002e0a6411b8323058907ce28883710a62148c219838d0012237439a825e802f02c400b83230982265c0f944c189820ae414f902889833b841508ed284bf02c406b825f21fd10ce298852306ca22bc28883710fd60e241c680090162154c2b084330982134c200840311f223743ca85870d02007c12f906d304e43da298c37106ca22bc004800f115616242c586f50a6215e61b580d7816215c406b86d10d9e282454e45618aa61452298c36511560dc400485c10a2215842f4853121fd1586b349149003d14c60049071043e4072291c5110a460bc470f452386e20e3400480b10646394471982a11c550ab61568e29053e38c2156c2b9055a388214cc0b1043a08dc14c451186e20e3401d450d8a7a17441608c5285330a6480b85111d9e23e42c588af201616d42868deb054244147f7450d915e14348054511853222bc80585b505723fd4286c1f71b0a07e40f590131f8a3f8c1ed85d50f4209e42fa44db86e2130e3a884b8897b028c6c6449f80a641b4837869120bd126e6a08cd70462326a24bc11b141e0bd607482f487d31bec2528f69092e3c841f48918892f3c847b48d77103a3dca070c751063a0c8c070446d8a160c643a2445d837e070c12c444d934a116c185425588ba2d142348b32828700ac0588932805700ac50189c106ae062c12a89fd0fe61f2c3238a01089a050c09c89fd1406152c4ff9111229e21842b091a913ed11364fe9581138109564e0818b0056280c1ab854b02be0a640998a0130da1c1c2a78abb04aa04e48da4255940627041ab815f026628040c592c90c8e127405582990aba127c6909199089a164c99191a910e627fc4fb825509ee17bc0b28cfd077228da12ac9ff140227dc48c85ef212d07962fe845482875fac0af402b9382050c5008707053261b40af874b11920954323846d068a02ac0f28369036e532c2a2849b027246a427f874d097a27dc60f8773119600ac4ff831d0de111b62aa8a011382057c3a591110fba21643be86c908da13dc27a89f7223627f2236d33f14010efe88e87950c4a161212ac14314022704383829930da4fba0a1c15f0e9604cc4fe88790c8e13b44e081432b0221241a283530d9214320afc15f13fa281412a815f13fa27042a283bf0c8e281417a88c9266e31a4a258a030cd22b941c243bf82be27f4276854126e628120afc15f077e125c32343bf9382281423698f313f20efc4fb929d1d2227fa1dfc46d31e627e450284ef07760efa236c4991382281450084f12896247433483b9098627dc1dd846c8987270494e89ff295a281224bc55f1382057c379881f13c911b6a6489f88047446c0118aef06ee153400982cd256e11b44f2813303161e2457d446d95ee2bb40118aef0a9a4adc4d689e48747269c1a783a2888b16143c94443829e2a04bdb8a828823273c0e889d08747269c1ac8a648123142c048437984723032015c02b17b231bc479435da1220ab4785433f9fe23b44156901c85eb072450241bb815606ea16ec08d2edd0b6e0238510837b36ec6de821b1b7104ce2a78132806b07ec01a4133867e140c055856d037a04cc12c82610aba62b420895d08267140c388945705ba172c0de85030ada0cfc1bc91e3175e0b6c99187110156157434182f50c0a07bc30b863b0af20d7412e80a9008e026caca84110a7a062409983a3004a51ac09c8443029e03440478fc9061626943c389ce8887205c73f82df011e152c261819a86bb187c222887685eb0b7439782db0b961b6c0558503067e0b9c17a85af08a90bd62c887550c7607ec039825d008e18640c141bd867e0de416e82db0156128429084430b7a06f4039935705ea0d740e944438a061c44a2b43798156213a19fd8f30eae0c6428187110e764c8ca1e91db2d7508b611686d7046608e46404317907e110a16ec86f27ae0b6c05581f90c0a183431d82dd05eb18c4312825885bb0b6c9eb86050c1a18ec991850325b10b6e0e181bf0a0602ac1af828d834a0962105c90d029e259a103c817029e1fda0e8c14f2f6e50849e180d109da2734c55864683930724058834501d20744103828d0416280ca44864726425602105c1c903a2081c2a283450f0a0d8c105937309e65604aa08a0a851b0724103828d06c6558c517428d839203a412ad5631401081e99b81d181d207240588365068a270402d8363139e1d0490388b923ea51fc36498dd0da2273432383170aa65dc42bb857b04a90726055878503772e1c4e441a1862e068402d98ab120902d603d802480ff053c53b920914dd) (q (ReplayFast.packedGroup 6 0xc7400b8323048641fc058406186ca005c02d800d03761bec27f885d02161c64061849d0646090c12480b103e207a40ad806100ce125c274816b2d4d05be00b80c30486099c923816e81870d9400b805b0376003442e82430186592a085c365002e016c0dd831d0486501c88e86f9021615fa0b7c0170646090c0c6410b86ca005c02d81bb063a003437d94070e2a090c124849d09ce1be427f816f302503d634f8f4681c302c46a585d105823152014c00b03dd005e0708017115a038400480290a7d038600b81ba8053005c0dd802906ca0034a9189748053127407a810b0dde1b743ba80292a72133c0704029813200a4403410b802e0dc207ac0f502160c8c12080090319042e24e80090ee61dd424d80e081eb1274004832b002e0dc419184b50ee60c74194849b030d00a6b3e807328c9005e00b9147002e05cc085831301620d1419181e501ea002401480d71e1e1e8c14f909481eb0c4c085832301e9079600b803b064602c42fb87f483830d9400781e482170704006810a83cb15dc27e81e48383005c0b9c7770ee64972085c01702e60d9443e8219021505ce00b836510fa0c4c37d85aa8217005c2a9849d065618ac4684029802e0d94004873d2ff5005e0068017045614fc00b836506c65a2c4ba4017802e0c8c05880290382042a014c017064602c414c8ebb071a05ca00bc1bb062606ec02d836306460c740588395002e00a415688dd0d6610d447f40298052217a0ddc1bb04860dc41b281bb04860cac21e84b886ff519ca03435b8aae12420ddc3230162005600a838e82df15740b5816f04ce0d6c0dd42f581620d943fa97d519d10a5e820938d208d07ce24781f30c56003c14b846d0b190a5e3a880de83e702ac08e41ef9c1e068a0d0c62b0ccd052e27c8551015615643a59295127a1454479825680eb00bc224406984663922029d0550466391201fd0b7057e3bca014c36529ce07841e7401580ea30b2006c50b01620c64014800d0e6a4ba40c181fb19d100360148319001a00fc0298087002a02c41b283710a721dcc3b783df2376007c17a82850a7e052c66a979111f9014e014831901620d94a188159002a56fc00487f4807f016c0068029063200241b1805b016200fc12083df07290036014831901620d94a2c861309ce1c3c4b8805300b60d8c00481a12f4223942538caf0c52003414f82971f01014e014945909ce25c4a318035815606da014c46d06320d94007802909b2137c01a806903de1cac372858d0412012c02941ef806a00a4387836508da0c6400781ee80d300d4014870f06ca11b418c800f010a01a40f7c7350c1a1ab2034c4df09b20d9400786e50b1a014e0ab812f0b5100d6014870f06ca441426f84d908da0c64007803502d2021403d859f00a61cacb2597b90b9612d41d2837e80a70c64058873503f630b201ac0290e1e0d948828711027211b418c800f016202aca15803528a61cd40f9801f007e183402d879b185a012c0f781b7076201a408880530d0e0dd406e81c880d3016c18c87350c1a1c3c236879b06ca003c27180692bd207221d8c0b125fe40ac1509070806b0c64014872b0412215400a40298632142ca2c87370762130401483192ba61834285873706ca122400a88f9159500a6014831928b20ec401f850b0e6e05a401a84a7063a0e541b8801480530c641d89459007e142c39b802902d200d426380991cc60052263c0290a160c6439b808711ee0052014c3192ba618341b2800f08da0ec4285873728b2131c22a86d929fe0564c598241049e00a40ff44c7808a0c64ae9860d06ca003c23683b10a4e142c39b94591c1e12d430c98b30983090400a43b1938e142c18c87371a0651642368365001e56ec3ba858d0ee61dbc1d894ff105a011430c812f098262cc1b184c7022e4faa263cbe30b511306043816925a6100c72a842a8763142c18c87370ee61dd44e38d0328b202ac1d8808729390ec61b289c70a160c6439b8d032b763d2c1b482f915950c3e32683b10dce0c3a25ec21b1b0912ce259869f0ec512ce861869d2081114e0de8e6d044e39ca183c30708a608cc1138f2688a7636479d4307b1ae37720c0c181060e28242058a2485a32fc462f823318cd08fe11f8f611e8608cc6f1423f85a208fc3de42d19e7608dc6ef422f85a25d720faccbd03ea086c117423b8476016a1ccc23318c108ee11d83990ae108ee2a98a1c83bf5a5c0ef823b046241221dac36b1a090dfe0a884ff09110d8602088928393167c27541bb8236283c1ae413b81620d140dd81c9027628ca178c3b506fe02b2065c0cb01d20bc453240cb81620d8406543c38da630921d7c3650da61cfa1d3c68721e10e7e27d83af075217fc1e14283893a51520a5c0b107ca350464d83232fad030e26080b901620d940a58c2d0646030c39f825a818702ac02d80b1029630b4191839f098202e41b2910505061b1424e8131001e096c05e80c309fe131a141c1b70735052e26083650b7a46849ab93090df61be48b084b50966052a0a8c1510505052e05883e5094a130405c805b06ca003c05584bd074e05440a58453004a131e2c7815b098d0e9e7d683a7214913060588ce90b7a02e41b280f522c21dd445341e1808e17040f0435d86ba02c2178c0b10156297c1788a68897b026c25e825a886702c405581b718ea) (ReplayFast.packedGroup 6 0x41e2052c14f0316280c05780cf04ee177ca6d80e5013e115c078409ba64645d202bc0090aba1d5c055806702661414479854f2646274c03e809b00ae451c0ee4057801215743ab80ab00ce04cc04d8099100e1414479854f2646274c03e814f228e015c0ef968711a1015e02b898a8137002428288f30a9e4c8c4e9828d00fb002447d80e310be235c0238027013608bc5cf807d03e9019e00480a5036e032c033885f0365032e05281b704421d5c2ae842901360382052c1b701560294004830700120a248ba80b6814b00240db823f036e635406f809f0156053c3ab80a52d4603bc06540a5836e029438a87170e61037e3ab80df10d21e4a06fc7150e2e00240db80a50e6208fa055c0ab0eae157406f81b704425e44070c8d700cf019c8a3804081bf02ac0db855d0aae00241688009060e1abc11f40d7801252ea052c009037e070c05240ab80121d5c282855127ea59b421080818012037c2a8966d0156170c9fa814f06be035c250852101020fe495c859b102e30440ca8bec81af00242a8966d0aba1abc7fe40cb94060d640a140c390d217940c940b980120ce499180b9091a1ae405ec86b04e102e600480ab036e63841d18f6281630024ad040ab80122154ad0800910aa3e7a040c1f3050501b60048ff280cf06dc44a40638012504a030c0091ebd01760ad805d0305011600482a2808300240db879c807717a435b40358bd21ad2017ca1906dd006e004879c802f00241ba8338801b01d4004c00d002e016c00480e906d2006a004c017005e00d41b494110162053c00b805b01562d6c004834503164b245a68365001e5e1c27b9835166d00d6983802f802e053c02d83690589005e01a83710ea202c41b28557002e00bca7384170ee600ec0b0832501c246442868d488077005c0178427006a0dc43b9836529ce002406285570ea202c441683af07860aac8c8402f802e00d41b8875106ca12e446c806680430dac0ab40178186002401a837106ca22bc5ce87510042005c01781cf1a320be40b7887d00760c942e79435023d00ee00b8063016100d600c80098042005c1b2800f0082011401a805b07120e341b1822302de00bc004803b115e21f42e386390de21cf42b88061027500d601a80458082379c0108d77008a0d7407c8f46808b005cc6a805a80830204020806d008a003401080b106ca31e463d80b928ce05f4980814905fa4dbc18d84e906fe13fc37d80cb06d102e679080211aee005c79c8365017a02e41b48f772342188c0dc868d07d102f663d801701ae190a040c0450d8e01040368045077901b61b2824f11b2539c26d4045806a0106006801706ca003c02d80e300820e241c6836304820204033806d0852109c32a80450216458442e81c88103016c006836511b2539c457857902ed01b6058836500ce33a43fa842908f9010602d801706ca190ca738174804305c40b4808102d602c41cd808102d60084020817102d202c40558173087d0086010817102d203f4040803d02d602c41b280bd028204c40364171816202040b587f502e205ac18d90a282e302c4040816b0fea05c418d8fb482e302c415a808102d61fd418d8efa81fb02040338081004203f4089817481fb0204010804102d603f41b880d70ee610ca07ec081008205ac05884b119d1035e1b283710ee2085a040c02102d6005c1b2824f29ce0204010824f03f6005c0b880fd01ae087c80a40fd86ca0084a73824f11b201040b580b101fa215a0b8c0b10042093c1b294e711b205dc1508041212203f61b883270971035e0588021049e0d94a7388d902ee0ae415088ab0b12161c0208017001e087c34e8ed11fe20dc4193822f3002183c00f40218042005c70580d71c3e098c0f68df881af00840b58e33016237dc15a8dd702d2379a020c16b0042005c1b2800f0162016c06b8c0f1c6601046fb82c3056e0a747288c310ee60c94aa781710f1e00ea020c0d700b601040b740d780b60d9401e80fd11b2539c29c88af02ee061c46b83b507660d8c06b418781fa016c1b294e7002e044c3214177802e407487f821f20e103f607e806700b503f60b58429084e03f4085c0b119d20ebc61640fd8842016c0b58365001e02c42e188430ee600ec32480fd02160f947918177042e23dc29d972f0f1e34120bbc1130729019e00b8f9d00ce3ea20bac017112905ae0ba801703e20ffa061c0170446030a010c017015205ac05c802104b505ce05898292b7905ae01080a9002e088a085c3652a9e0704bea40fd81620d9417a87f50382553a061c0b904b50086054804102de02e402d81fb002e02c40fb81ed0186042c80a9019197a3fa47e38cbf0d3a169c1348e711e7204340b48ed105720a7c80e8ff10d860c940b9816b20221aec07e8021060a27fa0b9c169001a05dc8a58553097505ae1b283eb083210343e4853d001a1dbcc09410b815207b4020816f02d63f2c1378e7f02163d1a0b7c365112600ba0b5c263043a07b41328e6b1e4a042e02d80ab021a06da061c017207a3fdc10e80b904b607b41be4067802e3e746a18224805f005c017906d0d16387a031c33f07a208741b3406195822cb407c839c802f005c1b4806706ca005c02d800d03761bec42e810b0e32030c030816f03fa0ca41918137093a129410782430492003c0b587a702a2125c31b806280cf))) (q (ReplayFast.packedGroup 6 0x4e41a9819c8427002c52d9337167e1d5c2b741d980162cf49058b3e83a3002c0a782a314ea073c08781d106ee5facbdb8a7683a3002c0e7810f2fd6002c0a781cf021e0744c558a6c83a30294151814f14ea484c53b41cf87aa029600580a5166d0726b4a96e28367002c1c3419b89e6053cbe4972d139d064e00581b72e810636005814f031a273cb4489a4831b1e140e89689088662ac06841818e2219f433f8595301905de13e88b682eb1ac40714173843a07c41ec826682e3002c52e846314c505be0b7822a8297052c06f416f858206ea0b6c00b02be0d2c4e741678016059c1a5830a8283002c0a04169a1160a9478340f981c203e40e440e384d6038c1ec81c0807f00fc159864082970af415d8f0e81bf3f0c06f82bf1d8505060db818e823b002c61140a180160282076c14b22ca174a051c00b02f20b8c0a78a7114fa11640564091829e29f203ac86d10565922014c0b1001600a43e985cb05d200340d0862b0aae1db4468805b8e4a0892014c1930052154c248402983260d6c014889a803304ec2ab91470065002e00c800a806701d4051822c801700cc005806d00b501f63a8832280eb01d409d40338066002c058805a80eb1abc05182248067451c019406d80da01d40d980de80eb05d4b49406d81c205d48364033801601b402d400b80b6002c019818d06120b6c2c48355028100ce005885f02ee002c21482c5228e109c2e394e7071606fc02d88d7035e025c2b8803300ea103c236850b0e6e0b4c13a40758852109ca7381af082e171c03a864902de235c04b81bf00fa102429983310c0205b465282ec80eb1f44313816f00f900ce02d82c3108e4972005d003058a0dcc03a81810066002c0ed823b037e016c076858302d219240488c9f023905a60d082e8823b325c54f40ed801608ec076811d031628242a298ab02a646a456c8b82823b2a8454e98ab05c103b611d811d01da2a8208ec00b00b602bc504855309fe31dc20d82e9118e2dd2019c00b061206340c08075058a08ec08e837300b600cc0b492db152505a631c837300b60ba419a8333118e18ac0b981cf06b205c2019c1d903b606fc02d803317722a4c91b98ab02d202bc0c587db0ae204e43e78549033500ce0ec81db037e084c019816884272284548416990a20a44236946b0a4e165410980268067016c0b4803306b2325c54a418180ea18e400581db058a08ec1b981bf00b60ba419a833322ea18ac0488c2f039e060432341cf85d218d424e85530a7a073c607823304590b261138fe483cf14f43b681e682db05b447f815d0bcd08ee3a892af00b601d432c864d0aae007c1748279039f335466b88d0823b01d400582c900b60474196832f0662073c68c880304750a5e3ab83be8013002414b433f801216b219ec0090fdd0b4600482d086730024259430f80120c3a195c00910250ca600485f0864f002422e41dd80120772192c0090b9102de00480b685af002416b40bb801202ea013c009004d0c8e00492e0863b00243bd431b80122292189c00906bd0c1e004833c860b002448342f9801210e217ac00910890ba60048ffc858b002498642c380123ffa15cc0090af90ade004966c84bb002412e42b580125542156c0090ced0aae004982c84c3002413042a38012483a150c00925ad0a7e004937e853b0024aac42998012597a146c0092941095e004825685070024960427580121382138c0091fa109be004877c84d700248604267801240fa12dc0091eb509660048780849f00243bf424980124312121c009208d090600490c8847f0024868423980120962118c00919f508b60048d0c8457002477c4229801233d2112c0091a15088e00490c284430024821421f8012412210ec0092081085e0048d5683eb002479d41f3801235ca0f8c0091b1507be0048e8c83d300241a041e580123fea0efc0091cb907260048e3e8383002486341bd8012432a0ddc00921a506e60048e8e823b00241c8400b8012016c03a889300160ba408e41b38462024a0c9c0090239063e0048f62831b00241cb4187830e12f46ca4187845208d46bc4075801201d402d41838012182a0bbc0090546016a0bac23504d505ce004904b250e38fa0b8ca95081615c20b7c00929b105ae00485570b2e05ac36f877c82d700242cb84d525c10586043976e829710049cd414980123d720a1c00904ae108412c41418012063a003c009000d04ee0368392803b00744b141278522163a07ec009259d028e0048f8511da028c31a85570ea2174411c8c0f0bd503c607880fd07b2361c10d8d96821703c407e83d720ce086c80a40fda0aa086c80640f1a0be086c8084033801200ca074c00900ea049c15140e3801236a2070c0092095037e0048fb2816b0a4405a40cba806559a055c411139102960a78a6e81370f3468140938012433a033c009093a1574b3686af0295015e004814f0eae1574055806700ae024c065809b04c208b4315854f11a1026e004814f0156019c02b80930196026c07080df1c72029431f8277264620ca070c009029e384482280af2646280c31f883281bf02bc991827481971d5c004825704ba032c0728817037a16cc22940cb8ad61e942a789248127002402b80670156053c3ab8359140602bc0c580a5019e09dc2ef825d04ae024ca6d80e50b8e115c2b5890f1556) (q (ReplayFast.packedGroup 6 0x126a0b3c5550dca09ba09fc08900cd03561fb806681970ba40069175016101c62928537049d00b60468066803b0074282802d2b2a059a00ec00b0196053c0c988b304fa04fc115923107020bf40e889a70746150c1a580d1003a21848a781ab019e03540e989cd010e08246cb8f9b0bda01c441a9622803b002c2a180cb029e007494d9107299a019c14d9835139908ae0168167104620a48a79241253606aca1d806683a3002c0c988b3027e00b40b380cb029e074414d86f306ee0d1c1a19103112227320e8c00b1166032c0a7910710c2453c2768751005a059c913922b035627340c480cd08022a9423a97988327002c09f802d02ce032c0a781d10cd208ac14d81930102269c2a1823b139a08f403384f30aca21848a7822c847b00b40b383c109f6497a11dc13f005a059c06781ab229e2184be4912b00cd064e005822b0536032c0a78a9f0326002c0168167003a04f2115c13f0196053c276854104564dcc54f422b845604fa116c23b03550746065814f027e00b40b381d1153e19ec89580cb029e04fc0e88a9f045a002c065814f027e074454f829b045708ac883423b819a5592116c00b027e019c2798081134e5cb4115c861229e06ac066802d2aca059a0e8c00b0196053c0168167003a4824bde829b10c201fc45f91d10356033c09e89cc80ff1e343c584c529d900b600580cb029e10dc03f813f03b222cc0e8802c83b3036422f866f13010746005855d00fe04fc06c80d7134e150c0d5914f10c256c4033800b00fe04fc00e910703a1029622c89d680ff002c03f81d909060294033402d805a2a7c109d7950a3e06720ecd89d03b2036421b8e9e83b3002c03f80cb029e118c22d89cd07a6019a0e8c29b306a18220e7d17100cd06962418066833b0364bca892707c6146c3ef84c9062d032e00580cb02ce06745008a65003a069409f9531053660d4af280668197032c0d2c00b033a571c500419f8e82275438689448197032c033813f09e6002c9498a648197002c532887b1166176c09f9285019506760058a65003a067409f818b034a067c22b846b08ce22cc03381cd16ce32d4a068b65229e0e7c43091070535067e005819d14ca04fc0cf800b034a067407581b7036711bc7b641a58016067406780eb036e04fc532816701ca118474e8e5f0cde22cc242800b02ce29940ce813f08c2067e6468066833b002c5329323116657dc0b3866f033a062c88d950500cd06760059323116611a40bbd11b00cd059e0058a7f029e2d1a065c00b029e007450b91072536032c5004155b06a019a09fc00b10fd043e200948100cd040e3a8824e8197019cc1a829a814b032c47040818e964a5400782ac80ff4c8c4594075830218ea033c08100fe019c03a88d4810301d4033814f010101fe0e8806680eb002c081880900fe02942358067029e01d4087813f22e629d203ac00b00fe040c40480a508d6019c1438075302d01fe005806700fe053c53b8133021e0554081c00b00fe019c0a78a770206043c09980a502ee29d447a841f02ce0ddc1488311315629b427685630366021c0e996b30691059e005807f00ce053c53b827d0eae05dc081810f026602940b397c10fc2633427681890366240453641778016040c087813f80ce053c03f8a7710f229b409980a5220e21b44158861229e23d4ab3923103660bf428583148207019c28b81ce80ff040c0ce8ac700fd040e0d2819f00ce053c53881d9027e029408180d131561d1c5364103827e02940b38102827f04fc0ce913e827f0694033814f14e2067c53685470426482c45e888b03b204fc18882910a0623d40ce978f0912074c012820f0a9e4de406088a30366129c22b863902ed084e31f834f12350766005819f033a019c57e810e834b019c99181d0833f019c0a78a74833b01fc0d8800b1012019c0a7812b0101055695d880880ff002c0aa8067029e1e140e781d1021e29c4336807f14da62ac1bb834702ce1b9411e415580ce053c0aa82a3107229c20aac067029e040c052808100ce053c48b8a748207019c0a78a750e82157c0e88ad714e102069918a7080cf002c03388092b8e0762033c00b03b2020459a80671042043c1158b3f09f2153424e855912960a443ab8155261e00940ad82d480cf002c52d911100162bb4033816714b62cf42a58081166a033c0c581d90fb61f7c3e791f5107e067c0ce80a902724c8c8cc8b390d921d9c3b2851b0c72237c0d982552881019e00581d901022cd42a6861b021e08ac59f82b700ce1992040c00b14b6062c0ec8081167604cc59f940d0fc623040818b3d23aa4c8c59c4103801607640408b3b02662cfc3868212810307642828081001607641158b3f09e21c6c52d8549094a062c0758b3d26861b2c57681a51672015c88887db0fbe0c340e985fb0f7e1fe444590af0952040c09c83a103661bac99d41a5a6460762040c00b04562cfc52d80eb03b2002c3a58551056e0bd40d280808457002c52d818b0e0a0cec59e82138016033c52d818b03b258141778b3907da06ca0ecc00b014a296c0ec9307021d0766109800b14b6002c05291110fc623040c5894b2fd607641f0922b1669084e005894b0016084c8a7911114b5084e00588610f9a2ce40528a5b0a8a441c50b818b0ace2cd44048179093a62ac2a98b1d15da084c59e92711122) (ReplayFast.packedGroup 6 0x108403240af815e00ac13b80e0817314ac16a84be815f024c03280af03e207cc05181750672176406280bf01c616fc7d18425229a081c0f080b8840f024c19c81750bb218fc193814d0dda2214103833504f20872071c0af03e6038c03341f383e207ca103c597097107ce88d800683e302bc01a80e3024353f403340af891a0482032c00d05d202bc03281f1024202ba0f8c1f1015e07cc08f886b0d7107c605788c7023e1ac4090c48b000d03e60e08699047d02be01580f905f207c410b812105020a140578093045a07ce20d86b1090a0c6c03340ab8156090c34e824080c307cc03083db04b505b60f8816d044104860f88237042d03be09080ef00550626339802a8237046c507802a82eb05d434f8691048505d610e8693049105b61ed826682cf052412d83d700c1057e0ba831a81571a4c3478220811f0fdc19f806680af0aec22d845f00ce45c412540518782019a015c08f005608ac18680ab02be04cc00e823d00ae44443ed85fb00a221c447786c90272054c32385490ed50146047823d02be015c02882f5057d0146055932303d6023c0af8133003a00ac115823d00ae074c38391110fba204414582fb03c6059c149885905221d5c16285590a9e0d3438f84f109ee191c033849d31820b742ce91af00a20b2c01241678bda17bc16e806681a304cc00e408f811e053c0b3870d13a1023e06880ab011e053c99181eb183a059c4e840d181a2023c055814f13a24c8c64e81ea81a302ac09983030039023e0a7816713a21c34055932303d605b40c4808f01a10626055932303d64f9444b870d0e021bcc00e864722da0c0c94184f1088263ec033872703a6078c2f682dc82db053c0b389d101564c8c0f593e51046273c0b6874124ea03449e68519019a1fdc329986300ce0074410864709de4f3c4ea4167829e02ac99181eb0266007438398630606208c41385b1229e21644e281ab2506033488f8066815706240558167054607aa0b3c2070ea206240af814f13a22724391920902ce191a047c2ff0d1a057c0a789d1011e1252103c01d0312057c0a783d5139106260c482c1047a062c103802b045662ac9158646840f00740c482c1260e08f20c4c14f139206240d3d7eb07aa00720c4c14f1392230c0db81eb065e019c94d886110da453c41583d5034e06ac00e8189019a142c18c808f040e0d0c18a89ce8687142c18c8489029e230c20f985301a261ecbc780250f2e083cb0d432f83d6053c3ab808f03b2271419780d105fe4af469c818909da2404323432f87aa00740a788c30622060489542e38a02019a170d38b00cd07ae05182e080b3016402183068147571c051409181220ada051c1eb045a028c171833a8147028c196983485c707ac1169531015907ae051832d03d660d419741eb815a028c8838861229e053c0d580cd224a559c53e40a3815a0d0c00f814f05c6019c279832d07aa0074051847508020d140c485130a3e15944308757229e24040d58a87019a113c26884d7154a0c2c44681eb0ba60516388867d0cfe16540a24345815a007c0d3922b229e0cbc43088792e5a0c2a051c0ad029e019c2798a7d014615a4430914f1076069c28e961e868702b403384f3252608b2171c2e3068619a406680d90daa0ada171c66905c602b403384f3029e15a4430914f0356033406c86d514f90b8e056806709e6007c22b80a30ba603341a181ab229e2184b96830b287e0f541714343815a019c27993b10459005e541814f0559002e005801680af002c02b4041801601021a0c00b189d0cee0058688866f002c1a142558016095219ac00b08990b7e00582de8057002c015415f8016057a011c00b0045081e00582068417002c105433380160dda172c00b05c90cc600587c6865f002c3a4432d8016260a178c00b05e10c8e0058384862f002c2034179801605e2185c00b13310c2600587ba85df002c4d242ed80161aaa171c00b11650b86005883285b7002c40b408f8016023a16ac00b0fa506de00581b685a7002c47842c580162322161c00b12b50b0600589fc857f002c50142bb8016297215bc00b16890ab60058b4a8543002c5a1429b80162d5213ac00b169909ae0058b5a849f002c5a9424b8016298211ec00b138108ee0058a66845b002c531422b80162792112c00b15e50866005896a83a3002c1ba41c580162d3a09ac00b16b903a686a83d921ad030ea278202817b0a8487940ab8016057c0a780aa80771b0cbea8135038a178c31040358076192421380350a7614bc29a852911a20ba201dc03b001902e62f48238807702e411c841d007502e620e80e90d6d02ce1938427062500d610c80b3006a002c45781dd0fa6200a01ac219016600d40e840b3843203f410c85c5083600d405c80bd2fba180405982e8817b02f417440b9915e086421185c5083600d405c87c9061a185429686490d720ba406196aa817322bc10c84230826171420d803500164c8c18681bf01720b4c3708731049606dc4a940b9837e02e430085268173002c32c830d282e14b429982e9066e0bb4ae880b8843300d400641d18432104c29f8423100617441bc8224832712dc37f4035884e10740c985cd0b7e00d411c4193884e064c20e86bb0c0202cc0224193832607440eec49d000a1f220e8c42703b9064e0058427082a109429e87d3115e)))) (q (q (ReplayFast.packedGroup 6 0x4e402d80770a9662ac1128357236d01f6033818b0d1a053c07181792c11017e0a7870722221f6c3ee914f0bf62164430928d00de019c2f784f725061c7c18086c900be0894803827480df053c046806f067615242788661044a0c3402f84ad095204e41d0913303220d0202fc6c90d9601dc002805e80df14240a782c30aba12742a991a9075249340a986c90eae089418087210bda4c3c1e2815080b7001417a4053a95a062c0a78135043215149158f6f0e3a0cec023c1550055010619c8092807b1a7c3489038806701bc014c11f00550066047801e800b01f4014801906c20b5402d9147005200f4029802b0aae033432c813b0cbe1084213841703f60d840fb80b9000a201c04b9791061e079c3a5801d003e0a14810400583f6135c0028cbd2c9a113c03380330502086c12a8230806714d42998cc719920f5c18f40298aae040c01480330aae10840a34029806600a404a802900a60102019c0330053014c023885f054600a2023c2e9008e0c740df81db008a1084213864d02d6022c2c980670b3a0fda036c8c731a9014e03e865900a600a62ab80290ea209ba029c07d00a6109c033806d0226045c078d147011703c4032405380a6181c03e80530b760334045816b29cd022e04a807c80a701f40298427011503e66c083d707ba35fa05bd00f20120f646c1408b80da014c0898065022e01a410d83f700ce01f404580b701f20f648a3900e81f3451c80440b78226019410d83aa8117044c032821b022e0fdc033808b07ae0f748a38d7e8117044c08b91471b0101a61fb806700d2022c0908d9081170f5c1ee8d8e80d30fdc0b7806680a7014c019c557006601f2029c0530116014c24380f900f9014e033874d010e1f24032806900a60f6c05b416fa0ae364c1ec905080d3419c03481bc816f365c1198d5880db05bc05b819b00d905be32180b7810e02dc0b780b7033a109c0338065084203c20cec0b7084e02dc0b7819d0b7602dc44a81bf29ce181c0b5419d816e10841fb40b7816e0a220cdc74d0aae1d4412c88552c66511444d9523090102de05b85570336635416886ae80b7155c02d86af05d1066e16a836100ca0e645f9416f813223b208ed0eb07b6437a068d0f71b620f6c87040cd837e070c09d407f8576117c125407780ee053c0b7826b01a20b9403f802b019a32dca2584f3023a19b40338c850c22007a03fc077029e05bc0c5826b0a8a03441728ad905b259cca06806705de21843f1912b118219a403f416f81a24c8c18582e500ee062c0b782ef0cd606720b7c16f01a20b9403b912b0cd2512a0b7d5c702de034417293232d2a0c2a0b7d323061600ac13f80d105ca19b4033846902de0bbc44386a50c724c8c18580d105ca072405488de82df4c8c18580d105ca19ac10940cd81a201dc0a780cd04d605bc0c6d323003d05be0b7802b01a201dc17282a7003905be03b814f019a09ac28b801c819b0344172801d0e0a01dc2a2930510c248548a78077029e0344172818b0f1a06a4334811d019a5a549c9801e81a301dc0a780d104d615140b7806709e64c7a0b7c077029e03440c5826b02de4a4400e416f81a201dc0a7820b04d65fac185818b0a8a053c7b7922b005660d412740d181a20516ae3802a827b0f4c01540d180ee062c0758133003a444406787df1116446c0339323135a0c2c16f82ef08d217bca6d80a9288e237a03bc0110476082c03b82e50e1a4f9443080d11526558c883801d151662ac19982ff2c7e02840a2813d0cba09340cd8066828b01dc172823b002203445499563003a4f944309107151662ac19982ff31f6078c167818c81a34c8c0084077802201dc9918a9280ef00440d3823a80230044185807705de034496382e481a301dc177823b06160514015828704765d44b448823152659240684145861601dc177814503b22a4a03bc16f005608ac0a2807715250516008823b026606ca03bc30b047609f4115816f0056004410593e9003a081c033929b08ca5734430914f0356033417f850b06666324bc7814500ee1394420420788f608ec00893e9003a081c7b6422b802207447b241b3a7d200720b7c16f15260044c77416f82de11e4033416f861611ac0d9801180220b9411581b1005604ac0b7422b80220744172823b152606dc9e893e52ac6218400e910704562a2c54c82cf03c6601c69e82ff05160ccc14196f084572184883929b15160b1c03340118476004454981b1026600ac110d2bb0039004611d8011034e097a008c55f0022085e07581b6802308ec105802b07aa007428597eb0616076417782072756019c94d95cd10c20bfc8a78333035603340a284750021081e23293ab00cd05be9918a988297028403240df81be052c0b741f38a12019a0f8c13d05ad078614e830681d303a46d540f59e8e3db43508f7280ef61ec285831100ee009205acf6d01ea3dda042c085016902ae055809282e70bac830415f9ac63a641ed8ea08243413c1ed905681f3047c46382e88177121c03340af8ce61142047c405029e0bb2032c065015e109c05d808f000d038e150814f14f502568a3813a811f02bc0328421012a02ec051808f01c6181c2ec806701f205ca071c08f017602bc07185010a065b5a071d26b012902ee04a80af02be048204ac0af00ca00ac07180bb012a235c07e40e3815e) (q (ReplayFast.packedGroup 6 0x15409e8f211e8a3da42138081027504f67a3806d03f6094c09dc93b005501563468f6d08d256a42dd85bf00aa3dda09cc239084e095a07ec7e9039503be009833280db01b407e80ef31aa04e409588cf0276086c0a480f703bd04ee79880f71cb104e6b2e806481df451c46380ee81fb01b41448643013221a44d78125011e0042036c06d029208d410d82331ed63cc48a38de080db006c03682890c86026407e8035002221a44d740fd81fa08d40b381fb00c903f66538f6703f60f646ba406d81fa01b407740fd8036109c07e8167043604e48a38f2e82730f5c8a38f3281fb07ec6bb83d91ed1006e07e801a826b0a4401241258bae1ad400840ad834a0b8200fc401003d015631c863f00a9024628291dc80eb509c008405d82420624014405b818e00aa02ac0c7085d00c603e805100cd007e028844e8023017400f805b024a02b40a7801103d6085c57e801d0e22150c19697c70122033c13d8055132208541c182fd0a1600c43a28074824b01740f5801f02660882015c1250055048e091802a817702ec015412b827e00aa063c0c700550316062802a825312340154127891600aa090c47500550446088802a822f045c0154109821200aa08cc1190055045608a802a8107020c015407980f200aa06ec0dd005502fe05f802a8227044c01540db81b600aa086c10d0055047e26e9136819b03342d140cb800a032a08ec18700c9041614e8296820700140d04101800a1e92075c005121d039e002814a8143001405040e5800a240a06bc0051161034e002866481730f341db406787f6019a057c3f300cd02a61fa806681470ea40334097875a019a04ac3e700cd023e30a8066811b184403340898c0e019a043c60300cd02061f7806680fb141c033406f801e115202fc34f00c90176009822c80b7016c00f4053823a36ba023c005072500e600c92be80471a1c11f40178c2e019a009c0232646008c00b814f0316036401c802b035a1f743f188591182011c02e81352fd60074383808700be19a40378067077613dc265807d0932004c06b8275051e0c3403b815b1596014c0e9406f892654ba02fc18b004600e4015814f008e005c06c81ad0fc6230402e81352fd6007438387dd10b21f6c2fd8d3100de019a02ec67131d5011e0c5801701b2008caf298232456019c00e8205011247aa01cc01701b210dc07581b72e1d008e00b84370046053c0f580a301a600e405682f1131900e601181eb003e005c099801d223626b4033401780ba008c00b80a303d6007c0238067029e02b40db818b019e39949159823131a071400e8323224e0bdc0824017808e019c991805f10f6038c00b8cb50071017e0238067039a4c8c07197eb22225cc400e4047808e0176011814f264657dc15b4047808e008c02f805d09ee13cc00e97eb01590176023805f00464a4c07180ad2fd6007488887db0fba1f3c2fd885900fa004c040807700ba284c1ac8065010b021c015407d829e1984bc3807d04e901760a782c32fd60074040830d00ba074c03b8351025209d202ec15309fe1274186835103a619ec2ae82f30b0a2b3c02e845515960f1c0438085011a5a644204081800a09ca03ec08100ed017e0a7813509e64a4a023c04700fa017a046c1d3010a083c12b407d8f0a0744011801f079a053c5e9807d09ee13bc00e8275054662ac03b8321044901f60a782c3031611cc200807d00560a8c0f8807706b208a40cf407d8e1a033c073944b0772263a02fcbd301c5011e0118785031900e615180768047011cae380390046011c02f8067003a1a344e984f10a921c1c88887db0fba17ec42c807d00ee1b2c85794b509521c7c09c82fd101501f60a7800505ea154403e405f808e00ac01c802300be00e400e85ef00461a344e984f10e0e011c0e891110fba216432d871f00ee1b24412405f803a1a344e984f10e0e11a413f85490932062c0679111317a1914a6d87db0fba06549cf40398046011c0a7813303a2062c02f8067007200ac13f8469019e238c888812b0c8a536c42587df053602a40cb8195107e13bc2a788e10956201415640398046011c0d898a300ee0c6404394453192014c0ac88eb0071017e023813d008e04cc0a7911102561f7c2a78483107e1efc44581012f960ab2011c0470046571c27c814f270e565420d841d01ca0b6c7518dc30372065472b84b709863a9c3af80768047017c023854d029e58540d78023011a001433288a6811b019c2af868d00ee0c841ab8133003a24642f788b480fb1a348a196f901ca0b6c17686871d49017e88d804680a70d640324039829600e40ab4047829e014c023833b2a620b0c02f801d00b601dc38891110fb618741128311011a023c03e818108ea10049cc85d301b60a4409398f9015d023e18884870112465c30b924f07fa50dc1738160811b014c02f801d029e011c19d953100b601dc88887db0c3a08942fd854b036e023c3648095012e12bc1d0861731e20234a954097827258ba04ac02b029e54c488887db0c3a08942fd868d00ce0c5cae598bb027201acb16408f80a6017c00e814f008e0ceca98805b00ee44443ed861d275e0892023c05f003a016c03b854b011e1bb40078757012a3dbc38e8046812b1bb4007814f044a0d5c0a08b1d0aa61274c1a856f00f9023e02f801d249a019c38e814f2ee2) (ReplayFast.packedGroup 6 0xc64018806b22320db40be401580160c64000841d0836173439a8605059a0974007c5770f35002e00084570062074c023807701de0e8400e86cd0016004400781bb0696015427a955b10c621942fd94732852028c01d400f8016074c02380890df5002e00080310252085c000841d006201ac49d40018062074c02380ef00f60004005800f002a1aec0e9807b008e002c0fc807701de00743668074801f074c023807701de002c00e86cd000201ec007808f002243cc87f869f20e1003e0e9802d000201ec07785cd009e03d4023806709c61aec03b80af0021002e03d85cd009e03d4005802d002e026427180668017074c18c8001001e01ec2e6804f008e02e42a992b300de166403e8245018e0234bf58613005e002a046c077002211a405e406f83a617342bb806e800301ec01881d301de17340278047037e094c32e8651000202e400a83190dfa46aa00ac01100ee007436681bb21e60d2c2328054800301dc016808d003a1b3400a8db51ca200043948002811b1bf404c407b8b9a013c07a81d3008e07740df807b04a6023437d80b9059a041cbdc8319005a019c360803309ba50dc2d08802811b01ec328865d0b9a074c04486d908da01ba044c4b70146004401881d301de011c00e8b9f10ba21cc2f7808902d2001a03dc1d3008e01ec8d086fb0b6e2e7c04485530062173402780f503ba0234a3d8095233a00cc10b80c6812b14ac10b80c7086102360df808d018e030410b80f6811b06fc3f3809f016902260188085042e01aa03dc1d30062013c2e681bf063201ec05c809b0aa61b64a35807d018e1e5c10b988680f7074c18c85cd009e03d402381dd014600b400b97b900ce1b0426e8b69286e055c09787b711fe0494a2780328063173402780f503a6011c0ee85592646153c0a2807b063204cc04480a3005a073c0d280170062019c066808d09c6055c04a812f2f72047c3608803024902262a785cd009e03d4044856c80fb003c03e84308113173402780b903a6011c03d841b083a0c642bb85810f36097203dd323002205142a7855903a6011c03b80ef0b9a013c07a81dd003a1b340bb80b90bde02dc20e840d00f64acc8f8815d011243ea03dc5cd009e011c2ac80f503ba06fc98485b70a7a167c2ac807b233a03ca05bd3230022051423485cd009e02e407a804703ba02dc8d08b9f10ba56a477f8223054a421a05bc575264600440a284690ab24acc874815d011353acad4407d880601ba03ac089216d01ae0e980ef074201ac042802d03ee011c03b807d08ae0324be4854310da05fc3e080b7007a11cc03a40c980aa02de1a5827b03e901f6042802d00fa00747b6846908ce004402a97eb03a20a7a03ec9b300f9025639c809509d102d609b8024813f097404f80328143035407c80b680af25dc00840138026015a03fc01300fd02260098336810f004c198407d80260c22020c01305a5000e0098002807b004c15d403b8026297a010c00904461a5c12440159ca236d407d90f2801f004c0238fe7002201dc19985930b0e003c37f885d0c0a0494020866906960054217888101460aec343813301b2092c2a180a4802b011c007885d0632004c0238fe70022018c063800f10ba181409285e30bca01041998f7504020ac403e8469002a3c0477f869d1db50056023800f10ba181409285e300fa3f9c0088063048a164c2c386ff0aa61c4c2c8809b036a1ffc21581e90a5600ea007c0131fce00440238015036a1ffc217800f0666018c06480c70082028412281e9007a3dd415982b11e0a04c4010403d83ee09fc034400f8026164c00785910b4a022400a842f1fce0044023833300ee018c00e86cd018e11a487940159fce004402380150bb200f40318261018e09fc043403d802a17642c9800f0b2216947f3801103f200f400983370665005609280131fce0044199804700ee005405a85e1015f1ccc05740b580ee00443f680af803a1b3405e90fb0d3643fa00ac013008e0ccc2c980df220a0052050c013008e018c03b833304c20104063827f015e1f12031c0770142018a057c75f057a3e52043c013015e011c03b83331fce004409280b5010e17741a584692732509415d40af8026011c03b83331fce004442e801d0d9a1f1482e821f0bba17641a580fe802b164c2c382ab0326005203ec04700fa019c05781f70146066201ed0a9007a03f207fc013002211ac0b894c9049503f6855903281ef4d942dc40f583e613fc05c40cd89ca058c03340b582ea024a021c40126be198c21680430171026600b847e811b085c171943700cd01c62e38103048d01b632185e905110126036804880ab004c12540498092015404c8011011a01c204cc0550092005c07a405580924e5c7b6805500221194009824b04fa3d1a02dc359069e092a02ac06d0cba11dc024c0b500aa0044036805b1e42012432e8f7680b73d1c7b681fb1aee03fc02d40498c720c9c05a80550022023c300806d0cae3d1c0c78f6d038e08e413080491ed20f646bb81fd1eae0cac157801301f9012604c8c7b18f23db402480b90aa6031c20a80ff01ee35dc73295d100b102d602a807100db01b47a340718022197435d40559eda01540388f730d36034c7bb407180aa034c02a828d18f631e44d78071056a17640664055816a01dc07a8f6d1e8e01b434c8f790bb2))) (q (q (ReplayFast.packedGroup 6 0x2e008824701564da41348270800f000409380bb025200440018119022200240168143041204841019369022e0984069800b0c72115c008800702be09b46d9400d80ee03bc1a58031007a31c402a400b8bde0c6400e40098002045c09480ca800700040908129000618e400885ed024e115c05d80d300ee001c00495ad10ce222c351866f010d002613e8054800f01dc354888f248256b4bc280e28007000c063826103a6000409481210006031c12e861f04c2002401687eb024e02ec023800b247e09840fd80ef04ba187c0fc943d000e00fc00c93c7057242d2005c07701de170400e95a90d9a476c0fc800e80130004001802d018e1fac09081290176011c03b80090b8207e412e861f001603bc006801d2b521b348ed800f888e0064880400d8002000c090812900961814b93861f03f217040df943d001e00641178f4b02ae351c1088159002d002e00181d30013000c0638260800717b400081290022048405d812708ae001403b82790c7e1aa4443888f10764904ad680e300b60eec337843b0a1e2222000c013002a003400d80030a9e15cc00485c500461a1c075881b1a5e03b4000810d0405000e00d80150026003400883130006009c24f803b0016007c02b8423082601ec2e980752732036c00084e509ae0f1c12b95d100b256a40f0804d2861009e00680150036004c189800300fa1a1c6478cb900de0004076844b0ea6108c40d8d2f0402080c2f0804302f6127401b401b8006006c04280e88047003400d806b0021007e008801920de0234878401b83a200560068013003601bc33180150209006e006801301950036009801b05d2003404288c70051006e32e806e802b004c065806f0046006c038801500ae02140618028802b004c037801b00e20c4c33186510b0a02143bc801526961574014802b0896513c0b281fe8037004c03786630ca2006c03b83130006095c000837b088a009c2ec801503f607543a9840100ea007c02e40278002004404480a703a603bc1a5805508ca4044029826303da3f52011c013019601bc331865100220c4c00191dd0266133400e85ef0046095c000890906f641e401384448047000c0088133003a17bc8ee84cd0026153c065806f004621dc2098401004f005404490eb08b6021a011c013062601bc33186510551007e14a802680370014069806e80130974096806e8007004c004806f003e108c05680030eae000c009800900de006c331865106261112001c009003e000400d810f002601bc32e801101a601dc00c80231c9e43c47e0807f0696000a00fc01b021e0024009806f0cba0044331865106260dec0bb84450032007c1d3827d00fd007e00d810f0012004c037865d003241ba00dc009002601bc32e86630626006c00f840100a2037406d81f30256027c03380010272025c21185d9269634bc43b81e0803700240098015025603540008bf90271005610693810bb201ccb5d8095085d00260048013006a10bc17488c7009d002600280770026004413c8015003600cc004810f069e00c470d9063044e0c940388fe48067004c00a801b01ca5aec0808625003e095c06d81a28037004c12e812510d6013a00ac01104f2001403b863f002a10bc3f3825d1906060c0498cd1010200cc4358633069e02a200ac01104f2001403b85bb01ae040c087825703f6019402f803105920ca2009c0c7000a01dc0318013011e004400a863f04f2044c084805f003e00f401880d91cfa035c73d40158026018c063800500ee004431f82790036416406b810f0029006e0638013039e004400d80630132035c036401b800a01dc095805e802b09e40028077043a416c1a780308027004c7b6801300c6031c0028077017e044c084805f002a004401a80f10d6e21a414c4015800a01dc31f827920b2035c2e9803120b5004e03180c7000a01dc05f80130226042402f80150022116c01e85d310d2035c0224015800a01dc02f9323006a00549c988690115004e03180c70026010409181fb0035010699180c7000a01dc05f80c5119e039c02f8041002a037409a4013818e001403b801108ca004c46780650aea016a009c01108b61194063800500ee18fc031812300260d3c04980d70852174c2b980e280270044232801300aa454cada40138022119400980550ba6035c99d4063818e02840088279000a01dc31f80af017e03140518069084a02cc213813900c6418482c85cd0bde0f7405c801d023a01e40a64069818e02fc03480a3a28e21a409240a1818e00d405f80b100d301a408980af0216028a034c06500d2086c05040b1a28e21a435a40af818e02fc09580d5084e049443480448153153c04c40a781c206f435081c08147059c095409f83e604ac054409980aa1194087807e80df01bc21740958002129a046c45b08ca09f4150408984a2419a03ec00d020202c200bc6fd0c0a169400b9469079617ca03dc10305d101d61e480dd089d01be00082608007000c5f387b480af1ae402b406ba1b6413434c90d6809f04ac014403b8b8a16fc09240318cde00f2017d50b003900b6000830480431a341308239015604545fc40098042002435086990481005602a84590079002e6948cd70d32351a000c04f037e00c4000841b083a002c00a802d042e02ec042809b04ba51aca188159014d00b600a81d30016) (ReplayFast.packedGroup 3 0x128c2e7400b8002049c05d81210252004403b803d00aa00c42a180128013001c00180010252004405d802f0e2206fc2ae80070006000405d808531660c6423f81850a1612240be81590136215402582e70f2e055c01287570236322c04e85ce800f00240038001017604a4008800b03ae17bc00e81170626049c0908003023200b40e98047001a194437e9076801b01dc0778011001a05b40b9834b0d1e0052006c0110d3a0342005c0070012000401681110232000c0948011024e048405d84570016003c023807703a603bc006834b0d2600563b0803d00aa004e06c80a4801f000c833400b82da07bc005826503c9)) (q (ReplayFast.packedGroup 2 0x410b932308e20004008827f019e0fc473f40018002000c00280d30aae031c016833c8007001c0008129024200e40038003000204a4008812101760024005802108360214030400b8012000409080770286070c2ae80070006002c1a780c704c21d5c107800d0236575c101400d800201e4041859f004a) (ReplayFast.packedGroup 1 0x100060242000c0030002085c0244003800a000c00083f1019e3992002c4730002004413f8f470007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40814 : (runProg 6 (evenMask 217) (s40814,get4 s40814 0) p40814).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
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
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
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
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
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
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h23 h27 h64 h76 h78 h79 h84 h87 h88 h93 h102 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := (R u84 Z989 84)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u31 := (R u27 (R u23 (R u15 Z1589 15) 23) 27)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u43 (R u15 Z2395 15) 43) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u11 := (R u43 (R u27 (R u15 Z531 15) 27) 43)
  have good : Claims4 f s40814 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3550,(R (R Z7604 u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4865,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u109 (R u102 Z1918 102) 109),Z6068,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u84 Z2661 84),Z6962,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u76 Z178 76),Z3816,Z7712,(R u76 Z178 76)⟩,⟨Z1215,(R Z5176 u78 78),Z1215,Z1215⟩,⟨Z2085,(R Z6302 u88 88),Z2085,Z2085⟩,⟨Z2834,Z7119,Z2834,Z2834⟩⟩,⟨⟨(R Z377 u16 16),(R Z4170 u78 78),(R (R Z7852 u64 64) u128 128),(R Z377 u16 16)⟩,⟨(R u27 Z1417 27),Z5621,(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u107 Z2273 107),Z6586,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2998,Z7279,Z2998,Z2998⟩⟩,⟨⟨(R u76 Z614 76),Z4668,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R (R (R Z1649 u16 16) u31 31) u64 64),Z5813,(R (R (R Z1649 u16 16) u31 31) u64 64),(R (R (R Z1649 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2500 49),Z6812,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3209,Z7412,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,(R Z7634 u88 88),(R u65 Z31 65)⟩,⟨Z1100,Z4894,Z1100,Z1100⟩,⟨(R u102 Z1985 102),Z6130,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u49 Z2687 49),Z6982,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3863,(R Z7744 u31 31),(R u65 Z233 65)⟩,⟨Z1311,(R Z5192 u78 78),Z1311,Z1311⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6362,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2859,(R (R Z7166 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R Z403 u88 88),Z4352,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u93 Z1496 93),Z5644,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R u45 Z2312 45) u47 47),Z6660,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R Z3074 u64 64),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z696,Z4703,Z696,Z696⟩,⟨Z1731,Z5854,Z1731,Z1731⟩,⟨(R u113 Z2519 113),(R Z6840 u31 31),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3324,Z7440,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3686,(R Z7654 u88 88),(R u65 Z64 65)⟩,⟨Z1121,(R Z5098 u78 78),Z1121,Z1121⟩,⟨(R Z2021 u47 47),Z6194,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2756,(R (R (R Z7015 u31 31) u64 64) u128 128),Z2756,Z2756⟩⟩,⟨⟨(R u102 Z283 102),Z3886,(R (R Z7781 u64 64) u128 128),(R u102 Z283 102)⟩,⟨Z1327,Z5472,Z1327,Z1327⟩,⟨Z2206,(R Z6458 u88 88),Z2206,Z2206⟩,⟨(R u113 Z2924 113),Z7200,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z477,Z4460,Z477,Z477⟩,⟨(R u93 Z1517 93),Z5768,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 Z2330 45),(R (R Z6700 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3108 45),(R (R Z7338 u16 16) u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4758 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1815 107),Z5870,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2552 113),Z6895,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3399,(R (R Z7487 u64 64) u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R Z7678 u88 88),(R u65 Z126 65)⟩,⟨(R Z1147 u88 88),(R Z5152 u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2058,(R (R Z6248 u16 16) u88 88),Z2058,Z2058⟩,⟨Z2778,(R Z7063 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R Z348 u79 79),Z4044,(R (R Z7829 u64 64) u128 128),(R Z348 u79 79)⟩,⟨Z1350,Z5502,Z1350,Z1350⟩,⟨(R u107 Z2237 107),(R (R Z6530 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2982,(R Z7236 u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u76 Z594 76),Z4576,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1547 93),Z5784,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z6740 u31 31),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3178,(R Z7366 u16 16),Z3178,Z3178⟩⟩,⟨⟨Z934,Z4811,Z934,Z934⟩,⟨Z1859,Z6014,Z1859,Z1859⟩,⟨(R u113 Z2612 113),(R Z6926 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3465,(R Z7573 u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3560,Z7613,(R u65 Z19 65)⟩,⟨(R (R u84 Z1041 84) u88 88),Z4872,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u109 Z1931 109),Z6092,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2665,Z6969,Z2665,Z2665⟩⟩,⟨⟨(R u76 Z185 76),Z3827,Z7723,(R u76 Z185 76)⟩,⟨(R Z1227 u20 20),(R Z5180 u78 78),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u102 Z2089 102),Z6316,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R Z2838 u87 87),(R Z7129 u31 31),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z381,(R Z4178 u78 78),Z381,Z381⟩,⟨(R u84 Z1450 84),Z5632,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R Z6597 u64 64) u128 128),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u43 Z3011 43),Z7288,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z618,Z4680,Z618,Z618⟩,⟨Z1654,Z5838,Z1654,Z1654⟩,⟨(R u113 Z2507 113),(R Z6818 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),Z7421,(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,(R Z7641 u88 88),(R u1 Z36 1)⟩,⟨Z1104,Z4898,Z1104,Z1104⟩,⟨(R u102 Z1989 102),(R Z6140 u31 31),(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨(R u113 Z2713 113),Z6990,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z247,Z3873,Z7755,Z247⟩,⟨Z1315,Z5438,Z1315,Z1315⟩,⟨Z2176,Z6382,Z2176,Z2176⟩,⟨(R Z2866 u64 64),(R Z7173 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4430,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1500 93),Z5648,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2317 109),(R (R Z6672 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3078 u64 64),(R Z7321 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z4708,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨(R u102 Z1768 102),Z5858,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u49 Z2524 49),(R (R Z6855 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3337,Z7449,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R Z7658 u88 88),(R u65 Z68 65)⟩,⟨Z1129,(R Z5117 u78 78),Z1129,Z1129⟩,⟨Z2038,Z6216,Z2038,Z2038⟩,⟨(R u102 Z2763 102),(R (R Z7030 u64 64) u128 128),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u102 Z292 102),Z4010,Z7788,(R u102 Z292 102)⟩,⟨Z1335,Z5480,Z1335,Z1335⟩,⟨(R u43 Z2222 43),(R Z6470 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2946,Z7218,Z2946,Z2946⟩⟩,⟨⟨(R u76 Z488 76),Z4468,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1531,Z5772,Z1531,Z1531⟩,⟨(R u45 Z2336 45),(R (R Z6710 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u45 Z3119 45),(R Z7343 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z904 u20 20),(R Z4763 u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u107 Z1828 107),Z5960,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2556 113),Z6906,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3418,(R Z7503 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z139,Z3762,(R Z7682 u88 88),Z139⟩,⟨(R u23 Z1154 23),(R Z5156 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2068,(R Z6260 u16 16),Z2068,Z2068⟩,⟨Z2787,(R (R Z7081 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R Z4131 u78 78),Z7835,(R (R Z352 u79 79) u87 87)⟩,⟨Z1354,Z5507,Z1354,Z1354⟩,⟨(R u107 Z2241 107),Z6546,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2986,Z7244,Z2986,Z2986⟩⟩,⟨⟨(R u76 Z602 76),Z4584,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u93 Z1554 93),Z5788,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6760,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨(R Z3182 u64 64),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R Z988 u87 87) u91 91),Z4831,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1875,Z6022,Z1875,Z1875⟩,⟨(R u113 Z2617 113),Z6933,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3491,(R (R (R Z7577 u64 64) u88 88) u128 128),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R (R Z7622 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u93 Z1077 93),Z4885,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1973 102),Z6102,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2671,(R Z6973 u88 88),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z195 1),Z3843,(R (R Z7729 u64 64) u128 128),(R u1 Z195 1)⟩,⟨(R u93 Z1286 93),(R Z5184 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2093,Z6334,Z2093,Z2093⟩,⟨Z2843,(R Z7146 u31 31),Z2843,Z2843⟩⟩,⟨⟨Z388,(R Z4186 u78 78),Z388,Z388⟩,⟨(R u76 Z1455 76),Z5636,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2300 45),(R Z6620 u31 31),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3031 107),(R Z7294 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4692,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1673 u88 88) u128 128),Z5842,(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u113 Z2511 113),(R Z6823 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3255,(R Z7425 u88 88),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R Z7645 u88 88),(R u1 Z40 1)⟩,⟨Z1108,Z4902,Z1108,Z1108⟩,⟨(R u102 Z1993 102),Z6162,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨(R u113 Z2720 113),Z6999,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z268,Z3878,Z7764,Z268⟩,⟨Z1319,Z5442,Z1319,Z1319⟩,⟨Z2195,(R (R Z6398 u64 64) u128 128),Z2195,Z2195⟩,⟨Z2878,(R Z7186 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z440 65),Z4446,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1505 93),Z5652,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u109 Z2322 109),Z6680,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3094,(R Z7326 u16 16),Z3094,Z3094⟩⟩,⟨⟨(R u76 Z821 76),Z4718,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1772,Z5862,Z1772,Z1772⟩,⟨(R u49 Z2528 49),(R (R Z6880 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3359,Z7459,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z87,Z3716,(R Z7668 u88 88),Z87⟩,⟨Z1139,(R Z5122 u78 78),Z1139,Z1139⟩,⟨Z2046,Z6226,Z2046,Z2046⟩,⟨(R u102 Z2770 102),(R (R Z7036 u64 64) u128 128),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u15 Z309 15),Z4024,(R (R Z7795 u64 64) u128 128),(R u15 Z309 15)⟩,⟨Z1341,Z5494,Z1341,Z1341⟩,⟨(R u107 Z2228 107),(R Z6480 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2965,(R (R Z7226 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z500 76),Z4562,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1535,Z5776,Z1535,Z1535⟩,⟨(R u109 Z2358 109),(R Z6715 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7353 u16 16),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z908,(R Z4767 u78 78),Z908,Z908⟩,⟨Z1840,Z5976,Z1840,Z1840⟩,⟨(R u49 Z2576 49),Z6912,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3454,Z7534,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3773,(R (R (R Z7687 u64 64) u88 88) u128 128),(R (R Z165 u12 12) u20 20)⟩,⟨(R u23 Z1167 23),(R Z5161 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u102 Z2077 102),(R Z6282 u16 16),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R u23 Z2807 23),(R (R Z7106 u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z357,(R Z4150 u78 78),(R (R Z7841 u64 64) u128 128),Z357⟩,⟨Z1358,Z5611,Z1358,Z1358⟩,⟨(R u43 Z2245 43),(R (R Z6566 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2990,Z7255,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z606 76),Z4608,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R Z1571 u78 78),Z5804,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R Z2484 u128 128),(R Z6769 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3193,(R Z7389 u16 16),Z3193,Z3193⟩⟩,⟨⟨(R u84 Z1023 84),Z4835,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1882,(R Z6038 u16 16),Z1882,Z1882⟩,⟨Z2649,Z6937,Z2649,Z2649⟩,⟨Z3517,(R (R Z7587 u64 64) u128 128),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3599,(R (R Z7629 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1096,Z4890,Z1096,Z1096⟩,⟨(R u102 Z1980 102),Z6116,(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨Z2675,(R Z6978 u88 88),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z226 65),Z3859,Z7739,(R u65 Z226 65)⟩,⟨Z1307,(R Z5188 u78 78),Z1307,Z1307⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6346 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2850,(R (R Z7157 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨Z397,Z4330,Z397,Z397⟩,⟨(R u84 (R u76 Z1459 76) 84),Z5640,(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u45 Z2308 45),Z6640,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3047 u91 91),(R Z7298 u16 16),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R Z692 u16 16),Z4698,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5848,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2515 113),Z6832,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3262 u128 128),(R Z7432 u88 88),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3654,(R Z7649 u88 88),(R u1 Z44 1)⟩,⟨Z1112,(R Z5093 u78 78),Z1112,Z1112⟩,⟨Z2006,Z6174,Z2006,Z2006⟩,⟨Z2734,Z7005,Z2734,Z2734⟩⟩,⟨⟨(R Z272 u38 38),Z3882,(R (R (R Z7775 u31 31) u64 64) u128 128),(R Z272 u38 38)⟩,⟨Z1323,Z5468,Z1323,Z1323⟩,⟨Z2202,Z6424,Z2202,Z2202⟩,⟨(R (R Z2891 u88 88) u128 128),Z7191,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z459,Z4454,Z459,Z459⟩,⟨(R u93 Z1513 93),Z5757,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2326 109),Z6692,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3102,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4728,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1784,Z5866,Z1784,Z1784⟩,⟨(R u49 Z2532 49),Z6888,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3380,(R (R Z7478 u64 64) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3724,(R Z7674 u88 88),(R u65 Z115 65)⟩,⟨(R Z1143 u88 88),(R Z5126 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2054,(R Z6236 u16 16),Z2054,Z2054⟩,⟨(R u102 Z2774 102),(R Z7055 u16 16),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u23 (R u15 Z320 15) 23),Z4034,(R (R (R Z7814 u31 31) u64 64) u128 128),(R u23 (R u15 Z320 15) 23)⟩,⟨Z1345,Z5498,Z1345,Z1345⟩,⟨(R u107 Z2233 107),Z6498,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2975,(R Z7231 u88 88),Z2975,Z2975⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4568,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1539,Z5780,Z1539,Z1539⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6730 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7362 u16 16) u31 31),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z923 84),Z4806,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1850,Z5990,Z1850,Z1850⟩,⟨(R u113 Z2602 113),(R Z6917 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3460,(R Z7567 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3800,(R (R Z7696 u64 64) u128 128),(R u84 Z173 84)⟩,⟨(R u23 Z1205 23),(R Z5172 u78 78),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2081,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2081,Z2081⟩,⟨Z2819,(R Z7113 u88 88),Z2819,Z2819⟩⟩,⟨⟨Z365,(R Z4162 u78 78),(R (R Z7847 u64 64) u128 128),Z365⟩,⟨(R (R u27 (R Z1385 u11 11) 27) u31 31),Z5615,(R (R u27 (R Z1385 u11 11) 27) u31 31),(R (R u27 (R Z1385 u11 11) 27) u31 31)⟩,⟨(R u107 Z2269 107),Z6574,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2994,(R (R Z7264 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R u76 Z610 76),Z4652,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1636,Z5809,Z1636,Z1636⟩,⟨(R u49 Z2491 49),(R Z6806 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3205 u128 128),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u84 Z1030 84),Z4861,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1887,Z6048,Z1887,Z1887⟩,⟨(R Z2653 u20 20),(R (R Z6958 u64 64) u128 128),(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3540,Z7598,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3553,(R Z7607 u31 31),(R u1 Z4 1)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4866,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z6070 u31 31),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2662,Z6964,Z2662,Z2662⟩⟩,⟨⟨(R u84 Z179 84),Z3817,Z7713,(R u84 Z179 84)⟩,⟨Z1216,(R Z5177 u78 78),Z1216,Z1216⟩,⟨(R u102 Z2086 102),(R Z6304 u88 88),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R Z2835 u87 87),Z7123,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4172 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u27 Z1420 27),Z5622,(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u107 Z2274 107),Z6588,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2999,Z7283,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z615 76),Z4672,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),Z5814,(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2502 49),Z6813,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3210 u128 128),Z7413,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3614,(R Z7636 u88 88),(R u65 Z32 65)⟩,⟨Z1101,Z4895,Z1101,Z1101⟩,⟨(R u102 Z1986 102),Z6132,(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R u49 Z2688 49),Z6985,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3864,(R (R (R Z7747 u31 31) u64 64) u128 128),(R u65 Z237 65)⟩,⟨Z1312,Z5433,Z1312,Z1312⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6366,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2861 u64 64),(R (R Z7169 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z404 u88 88),Z4362,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u93 Z1497 93),Z5645,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2314 109),Z6664,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3075 u64 64),(R Z7307 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z697 u16 16),Z4704,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R Z1754 u38 38),Z5855,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2520 113),Z6849,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3325,Z7442,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3688,(R Z7655 u88 88),(R u65 Z65 65)⟩,⟨Z1126,(R Z5099 u78 78),Z1126,Z1126⟩,⟨(R Z2022 u47 47),Z6198,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R Z2757 u38 38),Z7018,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z285,(R Z3978 u78 78),Z7782,Z285⟩,⟨Z1330,Z5476,Z1330,Z1330⟩,⟨(R u43 Z2212 43),(R Z6460 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2928 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z478,Z4462,Z478,Z478⟩,⟨(R u93 Z1518 93),Z5769,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2332 45),Z6702,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 Z3111 45),(R (R Z7339 u16 16) u88 88),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4759 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1818 107),Z5871,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2553 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3403,(R (R Z7488 u64 64) u128 128),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,(R Z7679 u88 88),(R u65 Z127 65)⟩,⟨(R u23 Z1149 23),(R Z5153 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2059,(R Z6250 u16 16),Z2059,Z2059⟩,⟨(R u102 Z2779 102),(R Z7065 u16 16),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R Z349 u87 87),Z4048,(R (R Z7831 u64 64) u128 128),(R Z349 u87 87)⟩,⟨Z1351,Z5503,Z1351,Z1351⟩,⟨(R u107 Z2238 107),(R (R Z6532 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2983,(R (R (R Z7237 u64 64) u88 88) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u76 Z596 76),Z4578,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u93 Z1549 93),Z5785,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z6747 u64 64) u128 128),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨(R Z3179 u64 64),(R (R (R Z7369 u16 16) u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z936,Z4812,Z936,Z936⟩,⟨Z1860,Z6016,Z1860,Z1860⟩,⟨(R u113 Z2613 113),(R Z6928 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3467,(R Z7574 u88 88),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3561,Z7614,(R u65 Z20 65)⟩,⟨Z1042,Z4874,Z1042,Z1042⟩,⟨(R u109 Z1936 109),Z6094,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u84 Z2667 84),(R (R Z6970 u64 64) u128 128),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u84 Z186 84),Z3829,(R (R Z7726 u64 64) u128 128),(R u84 Z186 84)⟩,⟨Z1254,(R Z5181 u78 78),Z1254,Z1254⟩,⟨(R u102 Z2090 102),(R Z6318 u31 31),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R Z2839 u87 87),Z7139,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z383,(R Z4180 u78 78),Z383,Z383⟩,⟨(R u76 Z1451 76),Z5633,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R (R Z6598 u64 64) u128 128),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R u43 Z3016 43),(R (R Z7289 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u45 (R u15 Z622 15) 45),Z4684,(R u45 (R u15 Z622 15) 45),(R u45 (R u15 Z622 15) 45)⟩,⟨Z1657,Z5839,Z1657,Z1657⟩,⟨(R u113 Z2508 113),(R Z6820 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R Z7422 u64 64) u128 128),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R (R (R Z7642 u64 64) u88 88) u128 128),(R u1 Z37 1)⟩,⟨Z1105,Z4899,Z1105,Z1105⟩,⟨(R u102 Z1990 102),Z6154,(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u113 Z2714 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z249,Z3874,Z7756,Z249⟩,⟨Z1316,Z5439,Z1316,Z1316⟩,⟨Z2177,Z6386,Z2177,Z2177⟩,⟨Z2867,(R Z7175 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R Z429 u11 11),Z4432,(R Z429 u11 11),(R Z429 u11 11)⟩,⟨(R u93 Z1501 93),Z5649,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2319 109),Z6674,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3080,(R Z7322 u16 16),Z3080,Z3080⟩⟩,⟨⟨(R (R (R (R u15 (R Z749 u11 11) 15) u16 16) u31 31) u47 47),Z4712,(R (R (R (R u15 (R Z749 u11 11) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z749 u11 11) 15) u16 16) u31 31) u47 47)⟩,⟨(R u102 Z1769 102),Z5859,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u49 Z2525 49),(R (R (R Z6862 u31 31) u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3352,Z7451,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,(R (R (R Z7659 u64 64) u88 88) u128 128),(R u65 Z69 65)⟩,⟨Z1130,(R Z5118 u78 78),Z1130,Z1130⟩,⟨Z2041,Z6218,Z2041,Z2041⟩,⟨Z2764,Z7032,Z2764,Z2764⟩⟩,⟨⟨(R Z294 u78 78),Z4011,(R (R Z7790 u64 64) u128 128),(R Z294 u78 78)⟩,⟨Z1337,Z5491,Z1337,Z1337⟩,⟨(R (R u43 (R Z2225 u11 11) 43) u47 47),(R Z6474 u88 88),(R (R u43 (R Z2225 u11 11) 43) u47 47),(R (R u43 (R Z2225 u11 11) 43) u47 47)⟩,⟨Z2958,Z7220,Z2958,Z2958⟩⟩,⟨⟨(R u76 Z489 76),Z4554,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1532,Z5773,Z1532,Z1532⟩,⟨(R u45 Z2339 45),(R (R Z6712 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 Z3134 109),(R Z7347 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z905 u20 20),(R Z4764 u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1833,Z5964,Z1833,Z1833⟩,⟨(R u113 Z2557 113),Z6907,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3420,(R (R (R Z7511 u64 64) u88 88) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z141,Z3763,(R Z7683 u88 88),Z141⟩,⟨(R u23 Z1155 23),(R Z5158 u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2069,(R Z6266 u16 16),Z2069,Z2069⟩,⟨Z2795,(R (R Z7094 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨Z353,(R Z4132 u78 78),(R (R Z7836 u64 64) u128 128),Z353⟩,⟨Z1355,Z5508,Z1355,Z1355⟩,⟨Z2242,Z6554,Z2242,Z2242⟩,⟨Z2987,Z7246,Z2987,Z2987⟩⟩,⟨⟨(R u76 Z603 76),Z4586,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1556,Z5800,Z1556,Z1556⟩,⟨Z2479,(R (R Z6763 u64 64) u128 128),Z2479,Z2479⟩,⟨(R Z3184 u64 64),(R Z7384 u16 16),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u84 Z1017 84),Z4832,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1876,(R (R Z6026 u64 64) u128 128),Z1876,Z1876⟩,⟨Z2626,(R Z6934 u88 88),Z2626,Z2626⟩,⟨Z3493,Z7581,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,Z7623,(R u65 Z24 65)⟩,⟨(R u93 Z1088 93),Z4886,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u102 Z1975 102),(R Z6108 u16 16),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u84 Z2672 84),(R Z6975 u88 88),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u1 Z200 1),Z3849,(R (R Z7731 u64 64) u128 128),(R u1 Z200 1)⟩,⟨(R u93 Z1287 93),(R Z5185 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2094,Z6336,Z2094,Z2094⟩,⟨Z2844,(R Z7147 u31 31),Z2844,Z2844⟩⟩,⟨⟨Z390,(R Z4188 u78 78),Z390,Z390⟩,⟨(R u84 (R u76 Z1456 76) 84),Z5637,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u45 Z2301 45),(R (R (R Z6626 u31 31) u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3033 107),(R (R Z7295 u16 16) u88 88),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4693,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1674 u128 128),Z5845,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2512 113),(R Z6824 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3258 u128 128),(R Z7428 u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,(R Z7646 u88 88),(R u1 Z41 1)⟩,⟨Z1109,Z4903,Z1109,Z1109⟩,⟨(R u102 Z1994 102),(R (R Z6166 u64 64) u128 128),(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨(R u113 Z2725 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3879,(R (R Z7765 u64 64) u128 128),(R Z269 u38 38)⟩,⟨Z1320,Z5464,Z1320,Z1320⟩,⟨Z2197,(R (R Z6400 u64 64) u128 128),Z2197,Z2197⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R (R Z7187 u16 16) u64 64) u128 128),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z443 65),Z4448,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u93 Z1506 93),Z5754,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2323 109),Z6682,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3099 u128 128),(R Z7327 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u76 Z822 76),Z4720,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R u102 Z1774 102),Z5863,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u49 Z2529 49),(R (R Z6882 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3373,(R (R Z7460 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z88,Z3718,(R Z7669 u88 88),Z88⟩,⟨Z1140,(R Z5123 u78 78),Z1140,Z1140⟩,⟨Z2047,(R (R Z6230 u64 64) u128 128),Z2047,Z2047⟩,⟨Z2771,Z7044,Z2771,Z2771⟩⟩,⟨⟨(R u23 Z310 23),Z4026,(R (R Z7796 u64 64) u128 128),(R u23 Z310 23)⟩,⟨Z1342,Z5495,Z1342,Z1342⟩,⟨(R u107 Z2229 107),(R Z6486 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2970,(R Z7227 u88 88),Z2970,Z2970⟩⟩,⟨⟨(R u76 Z501 76),Z4563,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1536,Z5777,Z1536,Z1536⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z6719 u88 88),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R u109 Z3143 109),(R (R Z7354 u16 16) u31 31),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u84 Z920 84),Z4800,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1841,Z5980,Z1841,Z1841⟩,⟨(R u49 Z2578 49),Z6913,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3455,(R (R Z7538 u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3794,Z7688,(R (R Z166 u12 12) u20 20)⟩,⟨(R (R u23 Z1173 23) u31 31),(R Z5162 u78 78),(R (R u23 Z1173 23) u31 31),(R (R u23 Z1173 23) u31 31)⟩,⟨(R u102 Z2078 102),(R Z6286 u16 16),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2815,(R Z7109 u88 88),Z2815,Z2815⟩⟩,⟨⟨Z359,(R Z4152 u78 78),(R (R Z7842 u64 64) u128 128),Z359⟩,⟨Z1359,Z5612,Z1359,Z1359⟩,⟨(R u43 Z2247 43),(R (R Z6568 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2991,(R (R Z7256 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z607 76),Z4612,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1602 93),Z5805,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R Z2485 u128 128),(R Z6770 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3202,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R u84 Z1024 84),Z4836,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1884,(R Z6040 u16 16),Z1884,Z1884⟩,⟨(R Z2650 u20 20),Z6942,(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3521,Z7588,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3601,(R (R Z7631 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1097,Z4891,Z1097,Z1097⟩,⟨(R u102 Z1981 102),Z6120,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2681,(R Z6979 u88 88),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z227 65),Z3860,(R (R Z7740 u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1308,(R Z5189 u78 78),Z1308,Z1308⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6348 u64 64) u128 128),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2852,Z7158,Z2852,Z2852⟩⟩,⟨⟨(R Z400 u88 88),Z4332,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u93 Z1493 93),Z5641,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2309 45),(R (R Z6650 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3052,(R Z7301 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R Z693 u16 16),Z4700,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5850,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2516 113),Z6834,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3263,(R (R (R Z7433 u64 64) u88 88) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3680,(R Z7650 u88 88),(R u1 Z45 1)⟩,⟨Z1113,(R Z5095 u78 78),Z1113,Z1113⟩,⟨(R Z2017 u47 47),Z6178,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2736,Z7006,Z2736,Z2736⟩⟩,⟨⟨(R Z273 u38 38),Z3883,Z7776,(R Z273 u38 38)⟩,⟨Z1324,Z5469,Z1324,Z1324⟩,⟨Z2203,Z6440,Z2203,Z2203⟩,⟨(R (R Z2892 u88 88) u128 128),Z7192,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z465,Z4457,Z465,Z465⟩,⟨(R u93 Z1514 93),Z5758,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2327 109),Z6694,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3103 u128 128),(R (R Z7334 u16 16) u88 88),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4732,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1789 43),Z5867,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2549 113),(R Z6889 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3392,(R (R Z7482 u64 64) u128 128),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,(R Z7675 u88 88),(R u65 Z117 65)⟩,⟨(R Z1144 u88 88),(R Z5148 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2055,(R Z6240 u16 16),Z2055,Z2055⟩,⟨Z2775,(R (R Z7056 u16 16) u88 88),Z2775,Z2775⟩⟩,⟨⟨Z330,Z4036,(R (R (R Z7816 u31 31) u64 64) u128 128),Z330⟩,⟨Z1346,Z5499,Z1346,Z1346⟩,⟨(R u107 Z2234 107),(R Z6502 u31 31),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2976,(R Z7232 u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4570,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R Z1540 u29 29),Z5781,(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6732 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7363 u16 16),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z924 84),Z4807,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1853,Z5994,Z1853,Z1853⟩,⟨(R u113 Z2603 113),(R Z6919 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3462,(R Z7568 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z3810,Z7703,(R u84 (R u76 Z175 76) 84)⟩,⟨(R u23 Z1209 23),(R Z5173 u78 78),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2082,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2082,Z2082⟩,⟨Z2821,(R Z7114 u88 88),Z2821,Z2821⟩⟩,⟨⟨Z366,(R Z4164 u78 78),(R (R Z7848 u64 64) u128 128),Z366⟩,⟨(R (R u27 (R Z1386 u11 11) 27) u31 31),Z5616,(R (R u27 (R Z1386 u11 11) 27) u31 31),(R (R u27 (R Z1386 u11 11) 27) u31 31)⟩,⟨(R u107 Z2270 107),Z6578,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2995,(R (R (R Z7271 u31 31) u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨(R u76 Z611 76),Z4656,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R (R Z1646 u16 16) u31 31),Z5810,(R (R Z1646 u16 16) u31 31),(R (R Z1646 u16 16) u31 31)⟩,⟨(R u49 Z2492 49),Z6807,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3206 u128 128),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u84 Z1031 84),Z4862,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1888,(R Z6054 u88 88),Z1888,Z1888⟩,⟨(R Z2654 u20 20),(R Z6959 u88 88),(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3546,Z7600,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3557,(R (R (R Z7611 u31 31) u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u84 Z1039 84),Z4867,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z6072 u31 31),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u84 Z2663 84),Z6967,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3823,Z7714,(R u84 (R u76 Z181 76) 84)⟩,⟨Z1217,(R Z5178 u78 78),Z1217,Z1217⟩,⟨(R u102 Z2087 102),Z6310,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨(R Z2836 u87 87),Z7124,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4174 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1426,Z5623,Z1426,Z1426⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6590,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u43 Z3005 43),Z7285,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u76 Z616 76),Z4674,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5815,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),Z6814,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3211,Z7414,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,(R Z7638 u88 88),(R u65 Z34 65)⟩,⟨Z1102,Z4896,Z1102,Z1102⟩,⟨(R u102 Z1987 102),Z6134,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨(R u113 Z2708 113),Z6987,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3866,(R (R Z7753 u64 64) u128 128),(R u65 Z239 65)⟩,⟨Z1313,Z5436,Z1313,Z1313⟩,⟨Z2155,(R Z6370 u31 31),Z2155,Z2155⟩,⟨(R Z2864 u64 64),(R (R Z7171 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z405 u88 88),Z4364,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u93 Z1498 93),Z5646,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2315 109),Z6666,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3076,(R (R (R Z7319 u16 16) u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47),Z4705,(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47)⟩,⟨Z1755,Z5856,Z1755,Z1755⟩,⟨(R u113 Z2521 113),Z6850,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3326,(R (R Z7443 u64 64) u128 128),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3694,(R Z7656 u88 88),(R u65 Z66 65)⟩,⟨Z1127,(R Z5100 u78 78),Z1127,Z1127⟩,⟨Z2025,(R Z6202 u31 31),Z2025,Z2025⟩,⟨(R Z2760 u38 38),(R (R Z7021 u64 64) u128 128),(R Z2760 u38 38),(R Z2760 u38 38)⟩⟩,⟨⟨(R u102 Z286 102),(R Z3980 u78 78),Z7784,(R u102 Z286 102)⟩,⟨Z1333,Z5478,Z1333,Z1333⟩,⟨(R u43 Z2213 43),(R (R Z6464 u31 31) u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2934 113),(R (R Z7214 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z480 u12 12),Z4464,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1519,Z5770,Z1519,Z1519⟩,⟨(R u45 Z2333 45),(R (R Z6706 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 Z3113 45),(R (R Z7340 u16 16) u88 88),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4761 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1819 107),Z5872,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2554 113),Z6904,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3412,Z7497,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,(R Z7680 u88 88),(R u65 Z128 65)⟩,⟨(R u23 Z1151 23),(R Z5154 u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2066,(R Z6256 u16 16),Z2066,Z2066⟩,⟨(R u102 Z2780 102),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R Z4129 u78 78),Z7833,(R (R Z350 u79 79) u87 87)⟩,⟨Z1352,Z5504,Z1352,Z1352⟩,⟨(R u107 Z2239 107),Z6534,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2984,Z7238,Z2984,Z2984⟩⟩,⟨⟨(R u76 Z597 76),Z4580,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u93 Z1550 93),Z5786,(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6751,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨(R Z3180 u64 64),(R (R (R (R Z7376 u16 16) u31 31) u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u27 (R u23 Z954 23) 27),Z4828,(R u27 (R u23 Z954 23) 27),(R u27 (R u23 Z954 23) 27)⟩,⟨Z1862,Z6018,Z1862,Z1862⟩,⟨(R u113 Z2614 113),(R Z6930 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3488,(R Z7575 u88 88),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R (R Z7617 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R Z1067 u29 29),Z4875,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u102 Z1970 102),(R (R Z6098 u64 64) u128 128),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u84 Z2669 84),(R Z6971 u88 88),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3830,Z7727,(R u84 (R u76 Z187 76) 84)⟩,⟨(R u27 Z1258 27),(R Z5182 u78 78),(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨(R u102 Z2091 102),Z6326,(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨Z2840,Z7140,Z2840,Z2840⟩⟩,⟨⟨Z384,(R Z4182 u78 78),Z384,Z384⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5634,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u45 Z2298 45),(R (R Z6600 u64 64) u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z7291 u64 64) u128 128),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R u45 (R u15 Z631 15) 45),Z4688,(R u45 (R u15 Z631 15) 45),(R u45 (R u15 Z631 15) 45)⟩,⟨Z1663,Z5840,Z1663,Z1663⟩,⟨(R u113 Z2509 113),(R (R Z6821 u31 31) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R (R Z3236 u31 31) u47 47) u64 64),(R Z7423 u88 88),(R (R (R Z3236 u31 31) u47 47) u64 64),(R (R (R Z3236 u31 31) u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R Z7643 u88 88),(R u1 Z38 1)⟩,⟨Z1106,Z4900,Z1106,Z1106⟩,⟨(R u102 Z1991 102),Z6158,(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨(R u113 Z2718 113),Z6992,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z258,Z3875,Z7759,Z258⟩,⟨Z1317,Z5440,Z1317,Z1317⟩,⟨Z2178,Z6390,Z2178,Z2178⟩,⟨Z2869,(R Z7177 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z434 65),Z4436,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1503 93),Z5650,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2320 109),Z6676,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3092,(R Z7323 u16 16),Z3092,Z3092⟩⟩,⟨⟨(R (R (R u15 (R Z750 u11 11) 15) u31 31) u47 47),Z4714,(R (R (R u15 (R Z750 u11 11) 15) u31 31) u47 47),(R (R (R u15 (R Z750 u11 11) 15) u31 31) u47 47)⟩,⟨(R u102 Z1770 102),Z5860,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u49 Z2526 49),(R (R Z6868 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3353,(R (R Z7452 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,(R (R (R (R Z7666 u31 31) u64 64) u88 88) u128 128),(R u65 Z70 65)⟩,⟨Z1131,(R Z5120 u78 78),Z1131,Z1131⟩,⟨Z2043,Z6220,Z2043,Z2043⟩,⟨(R u102 Z2768 102),(R (R Z7033 u64 64) u128 128),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z300,Z4012,Z7792,Z300⟩,⟨Z1338,Z5492,Z1338,Z1338⟩,⟨(R u107 Z2226 107),(R Z6476 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2959,Z7222,Z2959,Z2959⟩⟩,⟨⟨Z495,Z4556,Z495,Z495⟩,⟨Z1533,Z5774,Z1533,Z1533⟩,⟨(R u109 Z2356 109),Z6713,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 Z3137 109),(R Z7351 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4765 u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1837,(R Z5968 u16 16),Z1837,Z1837⟩,⟨(R u113 Z2558 113),Z6908,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3451,(R (R Z7521 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3764,(R (R (R Z7684 u64 64) u88 88) u128 128),(R (R Z162 u12 12) u20 20)⟩,⟨(R u23 Z1158 23),(R Z5159 u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R Z2072 u38 38),(R Z6278 u16 16),(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨(R u23 Z2796 23),(R Z7095 u88 88),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨Z354,(R Z4138 u78 78),Z7837,Z354⟩,⟨Z1356,Z5608,Z1356,Z1356⟩,⟨(R u43 Z2243 43),Z6558,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2988,(R (R Z7247 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R u76 Z604 76),Z4588,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1560,Z5801,Z1560,Z1560⟩,⟨(R Z2482 u128 128),(R Z6766 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3189,(R (R (R Z7387 u16 16) u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨(R u84 Z1018 84),Z4833,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1877,Z6030,Z1877,Z1877⟩,⟨Z2628,Z6935,Z2628,Z2628⟩,⟨Z3495,Z7583,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3581,(R (R Z7626 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R Z1091 u87 87),Z4887,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u102 Z1976 102),Z6110,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u84 Z2673 84),(R Z6976 u88 88),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R (R Z7732 u64 64) u128 128),(R u65 Z221 65)⟩,⟨(R u93 Z1299 93),(R Z5186 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2095,Z6338,Z2095,Z2095⟩,⟨Z2846,(R Z7149 u31 31),Z2846,Z2846⟩⟩,⟨⟨Z392,Z4318,Z392,Z392⟩,⟨(R u84 Z1457 84),Z5638,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2306 45),(R (R (R Z6628 u31 31) u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3037 107),(R Z7296 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z688,Z4694,Z688,Z688⟩,⟨(R (R Z1676 u88 88) u128 128),Z5846,(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u113 Z2513 113),(R Z6825 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3260 u128 128),(R Z7430 u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R Z7647 u88 88),(R u1 Z42 1)⟩,⟨Z1110,(R Z5089 u78 78),Z1110,Z1110⟩,⟨(R u102 Z1995 102),(R (R Z6168 u64 64) u128 128),(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R u113 Z2726 113),Z7002,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3880,(R (R Z7767 u64 64) u128 128),(R Z270 u38 38)⟩,⟨Z1321,Z5466,Z1321,Z1321⟩,⟨Z2200,(R Z6404 u88 88),Z2200,Z2200⟩,⟨(R Z2889 u88 88),Z7189,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u65 Z446 65),Z4450,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1507 93),Z5755,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2324 109),(R (R Z6686 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3100 u128 128),(R Z7328 u16 16),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z823,Z4722,Z823,Z823⟩,⟨(R u102 Z1775 102),Z5864,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u49 Z2530 49),(R (R Z6883 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3375,(R (R (R Z7467 u31 31) u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,(R (R (R Z7672 u64 64) u88 88) u128 128),(R u1 Z89 1)⟩,⟨Z1141,(R Z5124 u78 78),Z1141,Z1141⟩,⟨Z2048,(R (R Z6232 u64 64) u128 128),Z2048,Z2048⟩,⟨(R u102 Z2772 102),(R Z7045 u31 31),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u23 (R u15 Z317 15) 23),Z4028,(R (R (R Z7802 u31 31) u64 64) u128 128),(R u23 (R u15 Z317 15) 23)⟩,⟨Z1343,Z5496,Z1343,Z1343⟩,⟨(R u107 Z2230 107),(R (R (R Z6490 u64 64) u88 88) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2971,(R Z7228 u88 88),Z2971,Z2971⟩⟩,⟨⟨Z505,Z4564,Z505,Z505⟩,⟨Z1537,Z5778,Z1537,Z1537⟩,⟨(R u109 Z2361 109),Z6720,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 Z3145 109),(R Z7356 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u84 Z921 84),Z4803,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1843,(R Z5984 u88 88),Z1843,Z1843⟩,⟨(R u49 Z2579 49),Z6915,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3456,(R (R Z7556 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3795,Z7693,(R (R Z167 u12 12) u20 20)⟩,⟨(R u23 Z1203 23),(R Z5163 u78 78),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u102 Z2079 102),(R Z6288 u16 16),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2816,(R (R Z7110 u31 31) u88 88),Z2816,Z2816⟩⟩,⟨⟨Z360,(R Z4154 u78 78),Z7843,Z360⟩,⟨(R u27 Z1362 27),Z5613,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u43 Z2248 43),(R Z6569 u31 31),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2992,Z7261,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z608 76),Z4616,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u91 91),Z5806,(R (R (R Z1623 u79 79) u87 87) u91 91),(R (R (R Z1623 u79 79) u87 87) u91 91)⟩,⟨(R Z2486 u128 128),(R Z6775 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3203,(R Z7392 u16 16),Z3203,Z3203⟩⟩,⟨⟨(R u84 Z1025 84),Z4837,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1885,Z6042,Z1885,Z1885⟩,⟨(R Z2651 u20 20),Z6944,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3522,Z7593,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3602,(R (R Z7632 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1098,Z4892,Z1098,Z1098⟩,⟨(R u102 Z1982 102),Z6126,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u49 Z2682 49),(R Z6980 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3861,(R Z7741 u31 31),(R u65 Z231 65)⟩,⟨Z1309,(R Z5190 u78 78),Z1309,Z1309⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6352,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2853,Z7160,Z2853,Z2853⟩⟩,⟨⟨Z401,Z4336,Z401,Z401⟩,⟨(R u93 Z1494 93),Z5642,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2310 45),(R (R Z6652 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3067,(R Z7303 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R Z694 u16 16),Z4701,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5852,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2517 113),Z6835,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3317,Z7434,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3683,(R (R (R Z7651 u64 64) u88 88) u128 128),(R u65 Z62 65)⟩,⟨Z1114,(R Z5096 u78 78),Z1114,Z1114⟩,⟨(R Z2018 u47 47),(R Z6186 u88 88),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2745,Z7007,Z2745,Z2745⟩⟩,⟨⟨Z276,Z3884,Z7777,Z276⟩,⟨Z1325,Z5470,Z1325,Z1325⟩,⟨Z2204,(R (R Z6446 u64 64) u128 128),Z2204,Z2204⟩,⟨(R u49 Z2902 49),Z7193,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z466,Z4458,Z466,Z466⟩,⟨(R u93 Z1515 93),Z5759,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2328 109),Z6696,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3104 u128 128),(R (R (R Z7335 u16 16) u31 31) u88 88),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4753 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1792 43),Z5868,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2550 113),Z6892,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3393,Z7484,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,(R Z7676 u88 88),(R u65 Z118 65)⟩,⟨(R Z1145 u88 88),(R Z5150 u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2056,(R Z6244 u16 16),Z2056,Z2056⟩,⟨(R u102 Z2776 102),(R Z7059 u16 16),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z333,Z4040,(R (R (R Z7817 u31 31) u64 64) u128 128),Z333⟩,⟨Z1347,Z5500,Z1347,Z1347⟩,⟨(R u107 Z2235 107),Z6518,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2978,(R Z7233 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z592 76),Z4572,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1544 u29 29),Z5782,(R Z1544 u29 29),(R Z1544 u29 29)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6736 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3158,(R Z7364 u16 16),Z3158,Z3158⟩⟩,⟨⟨Z926,Z4809,Z926,Z926⟩,⟨Z1856,Z6006,Z1856,Z1856⟩,⟨(R u113 Z2604 113),(R (R Z6920 u16 16) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3463,(R Z7569 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3811,(R (R Z7704 u64 64) u128 128),(R u76 Z176 76)⟩,⟨(R u23 Z1210 23),(R Z5174 u78 78),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2083,Z6294,Z2083,Z2083⟩,⟨Z2827,(R Z7115 u88 88),Z2827,Z2827⟩⟩,⟨⟨Z369,(R Z4166 u78 78),(R (R Z7850 u64 64) u128 128),Z369⟩,⟨Z1413,Z5619,Z1413,Z1413⟩,⟨(R u107 Z2271 107),Z6581,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2996,Z7274,Z2996,Z2996⟩⟩,⟨⟨(R u76 Z612 76),Z4660,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R (R Z1647 u31 31) u64 64),Z5811,(R (R Z1647 u31 31) u64 64),(R (R Z1647 u31 31) u64 64)⟩,⟨(R u49 Z2495 49),(R Z6810 u31 31),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3207 u128 128),(R (R Z7410 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u84 Z1035 84),Z4863,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1889,(R Z6056 u88 88),Z1889,Z1889⟩,⟨Z2659,Z6960,Z2659,Z2659⟩,⟨Z3547,Z7601,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3559,Z7612,(R u1 Z18 1)⟩,⟨(R (R u84 Z1040 84) u88 88),Z4870,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u109 Z1930 109),Z6086,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u84 Z2664 84),Z6968,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3826,Z7718,(R u84 (R u76 Z184 76) 84)⟩,⟨Z1221,(R Z5179 u78 78),Z1221,Z1221⟩,⟨(R u102 Z2088 102),Z6314,(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R Z2837 u87 87),(R (R Z7127 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z380,(R Z4176 u78 78),Z380,Z380⟩,⟨(R (R Z1439 u12 12) u20 20),Z5624,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u107 Z2276 107),Z6594,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 (R u27 Z3009 27) 43),(R (R Z7286 u64 64) u128 128),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨(R u76 Z617 76),Z4676,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1652,Z5816,Z1652,Z1652⟩,⟨(R u113 Z2506 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7419,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3616,(R Z7639 u88 88),Z35⟩,⟨Z1103,Z4897,Z1103,Z1103⟩,⟨(R u102 Z1988 102),(R Z6138 u31 31),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u113 Z2712 113),Z6988,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z244,Z3868,Z7754,Z244⟩,⟨Z1314,Z5437,Z1314,Z1314⟩,⟨Z2175,(R Z6372 u31 31),Z2175,Z2175⟩,⟨(R Z2865 u64 64),(R (R Z7172 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u1 Z411 1),Z4368,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u93 Z1499 93),Z5647,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2316 109),(R (R Z6670 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3077 u64 64),(R (R Z7320 u16 16) u88 88),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R (R (R u15 (R Z747 u11 11) 15) u16 16) u31 31) u47 47),Z4706,(R (R (R (R u15 (R Z747 u11 11) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z747 u11 11) 15) u16 16) u31 31) u47 47)⟩,⟨(R Z1756 u38 38),Z5857,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u49 Z2523 49),Z6851,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3328,Z7444,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3707,(R Z7657 u88 88),(R u65 Z67 65)⟩,⟨Z1128,(R Z5101 u78 78),Z1128,Z1128⟩,⟨Z2032,Z6208,Z2032,Z2032⟩,⟨Z2762,(R (R Z7026 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R u102 Z289 102),Z4009,(R (R Z7786 u64 64) u128 128),(R u102 Z289 102)⟩,⟨Z1334,Z5479,Z1334,Z1334⟩,⟨(R u43 Z2217 43),(R Z6466 u88 88),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2942,(R Z7215 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R Z483 u12 12),Z4466,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1530,Z5771,Z1530,Z1530⟩,⟨(R u45 Z2335 45),(R (R Z6708 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3117 45),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z883,(R Z4762 u78 78),Z883,Z883⟩,⟨(R u107 Z1827 107),Z5956,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2555 113),(R Z6905 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3417,(R (R Z7500 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,(R (R (R Z7681 u64 64) u88 88) u128 128),(R u65 Z130 65)⟩,⟨(R u23 Z1152 23),(R Z5155 u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2067,(R Z6258 u16 16),Z2067,Z2067⟩,⟨Z2782,Z7073,Z2782,Z2782⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R Z4130 u78 78),Z7834,(R (R Z351 u79 79) u87 87)⟩,⟨Z1353,Z5506,Z1353,Z1353⟩,⟨(R u107 Z2240 107),(R Z6538 u31 31),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2985,Z7239,Z2985,Z2985⟩⟩,⟨⟨(R u76 Z599 76),Z4582,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1552 93),Z5787,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z6752 u88 88),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨(R Z3181 u64 64),(R Z7379 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u84 Z972 84),Z4829,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1866,Z6020,Z1866,Z1866⟩,⟨(R u113 Z2616 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3489,(R Z7576 u88 88),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,Z7618,(R u65 Z22 65)⟩,⟨(R u93 Z1076 93),Z4883,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1972 102),(R (R Z6100 u64 64) u128 128),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u84 Z2670 84),(R Z6972 u88 88),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z194,Z3831,Z7728,Z194⟩,⟨(R Z1279 u29 29),(R Z5183 u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2092,Z6330,Z2092,Z2092⟩,⟨Z2841,(R (R Z7144 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨Z386,(R Z4184 u78 78),Z386,Z386⟩,⟨(R u84 Z1454 84),Z5635,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 Z2299 45),(R Z6618 u31 31),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3028 107),(R (R Z7292 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u45 (R u15 Z633 15) 45),Z4690,(R u45 (R u15 Z633 15) 45),(R u45 (R u15 Z633 15) 45)⟩,⟨(R Z1672 u88 88),Z5841,(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u113 Z2510 113),(R Z6822 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3237 u31 31) u47 47),(R Z7424 u88 88),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R (R Z7644 u31 31) u88 88),(R u1 Z39 1)⟩,⟨Z1107,Z4901,Z1107,Z1107⟩,⟨(R u102 Z1992 102),Z6160,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R u113 Z2719 113),Z6997,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z261,Z3876,Z7763,Z261⟩,⟨Z1318,Z5441,Z1318,Z1318⟩,⟨Z2180,Z6394,Z2180,Z2180⟩,⟨Z2872,(R Z7178 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z437 65),Z4444,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1504 93),Z5651,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 Z2321 109),Z6678,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3093,(R Z7325 u16 16),Z3093,Z3093⟩⟩,⟨⟨(R u76 Z820 76),Z4716,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1771,Z5861,Z1771,Z1771⟩,⟨(R u49 Z2527 49),(R (R Z6873 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3357,Z7457,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,(R Z7667 u88 88),(R u65 Z71 65)⟩,⟨Z1138,(R Z5121 u78 78),Z1138,Z1138⟩,⟨Z2044,Z6222,Z2044,Z2044⟩,⟨Z2769,(R (R Z7035 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R u23 (R u15 Z308 15) 23),Z4016,(R (R Z7793 u64 64) u128 128),(R u23 (R u15 Z308 15) 23)⟩,⟨Z1340,Z5493,Z1340,Z1340⟩,⟨(R u107 Z2227 107),(R Z6478 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2962,Z7223,Z2962,Z2962⟩⟩,⟨⟨(R u76 Z499 76),Z4561,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1534,Z5775,Z1534,Z1534⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6714,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R u109 Z3139 109),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z907 u20 20),(R Z4766 u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1838,Z5974,Z1838,Z1838⟩,⟨Z2575,Z6910,Z2575,Z2575⟩,⟨Z3452,(R (R Z7530 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3765,(R (R (R Z7686 u64 64) u88 88) u128 128),(R Z164 u20 20)⟩,⟨(R u23 Z1160 23),(R Z5160 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u102 Z2076 102),(R Z6280 u16 16),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u23 Z2797 23),Z7098,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z356,(R Z4140 u78 78),(R (R Z7839 u64 64) u128 128),Z356⟩,⟨Z1357,Z5610,Z1357,Z1357⟩,⟨(R u43 Z2244 43),Z6562,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2989,Z7253,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z605 76),Z4600,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1563,Z5802,Z1563,Z1563⟩,⟨Z2483,(R (R Z6767 u16 16) u88 88),Z2483,Z2483⟩,⟨Z3191,(R Z7388 u16 16),Z3191,Z3191⟩⟩,⟨⟨(R u84 Z1019 84),Z4834,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1879,Z6032,Z1879,Z1879⟩,⟨Z2645,Z6936,Z2645,Z2645⟩,⟨Z3496,Z7584,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3598,Z7628,(R u65 Z26 65)⟩,⟨Z1095,Z4889,Z1095,Z1095⟩,⟨(R u102 Z1979 102),Z6114,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u84 Z2674 84),(R Z6977 u88 88),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u65 Z225 65),Z3858,Z7736,(R u65 Z225 65)⟩,⟨(R Z1304 u91 91),(R Z5187 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2100,Z6342,Z2100,Z2100⟩,⟨Z2847,(R (R (R Z7151 u31 31) u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z394,Z4320,Z394,Z394⟩,⟨(R u76 Z1458 76),Z5639,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u45 Z2307 45),Z6630,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3042 107),(R Z7297 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z691,Z4696,Z691,Z691⟩,⟨(R (R Z1677 u88 88) u128 128),Z5847,(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨(R u113 Z2514 113),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3261 u128 128),(R Z7431 u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R Z7648 u88 88),(R u1 Z43 1)⟩,⟨Z1111,(R Z5092 u78 78),Z1111,Z1111⟩,⟨Z1996,(R Z6170 u16 16),Z1996,Z1996⟩,⟨Z2731,Z7003,Z2731,Z2731⟩⟩,⟨⟨(R Z271 u38 38),Z3881,(R (R Z7768 u64 64) u128 128),(R Z271 u38 38)⟩,⟨Z1322,Z5467,Z1322,Z1322⟩,⟨Z2201,Z6416,Z2201,Z2201⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z7190 u88 88),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z455,Z4452,Z455,Z455⟩,⟨(R u93 Z1510 93),Z5756,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2325 109),Z6690,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3101 u128 128),(R Z7330 u16 16),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z827 u78 78) u79 79),Z4724,(R (R Z827 u78 78) u79 79),(R (R Z827 u78 78) u79 79)⟩,⟨Z1781,Z5865,Z1781,Z1781⟩,⟨(R u49 Z2531 49),(R Z6885 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3378,(R (R Z7473 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3722,(R Z7673 u88 88),(R u1 Z91 1)⟩,⟨(R Z1142 u88 88),(R Z5125 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2049,(R Z6234 u16 16),Z2049,Z2049⟩,⟨Z2773,(R (R Z7052 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R u15 Z318 15),Z4032,(R (R (R Z7807 u31 31) u64 64) u128 128),(R u15 Z318 15)⟩,⟨Z1344,Z5497,Z1344,Z1344⟩,⟨(R u107 Z2232 107),(R (R (R Z6492 u64 64) u88 88) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2973,(R Z7229 u88 88),Z2973,Z2973⟩⟩,⟨⟨(R Z510 u78 78),Z4566,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1538,Z5779,Z1538,Z1538⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6722,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u84 Z922 84),Z4804,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1849,Z5988,Z1849,Z1849⟩,⟨(R u49 Z2587 49),(R (R Z6916 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3458,(R (R Z7563 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3799,Z7695,(R u76 Z172 76)⟩,⟨(R u23 Z1204 23),(R Z5164 u78 78),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2080,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2080,Z2080⟩,⟨Z2818,(R Z7112 u88 88),Z2818,Z2818⟩⟩,⟨⟨Z363,(R Z4156 u78 78),(R (R Z7845 u64 64) u128 128),Z363⟩,⟨(R (R u27 (R Z1383 u11 11) 27) u31 31),Z5614,(R (R u27 (R Z1383 u11 11) 27) u31 31),(R (R u27 (R Z1383 u11 11) 27) u31 31)⟩,⟨(R u43 Z2250 43),(R Z6570 u31 31),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2993,Z7263,Z2993,Z2993⟩⟩,⟨⟨(R u76 Z609 76),Z4620,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1625,Z5808,Z1625,Z1625⟩,⟨(R u49 Z2490 49),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3204,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u84 Z1029 84),Z4859,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1886,Z6044,Z1886,Z1886⟩,⟨(R Z2652 u20 20),(R (R Z6945 u64 64) u128 128),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3531,(R (R Z7596 u64 64) u128 128),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3603,(R Z7633 u88 88),(R u65 Z30 65)⟩,⟨Z1099,Z4893,Z1099,Z1099⟩,⟨(R u102 Z1983 102),Z6128,(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨(R u49 Z2686 49),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3862,(R Z7742 u31 31),(R u65 Z232 65)⟩,⟨Z1310,(R Z5191 u78 78),Z1310,Z1310⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6358,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2856,(R (R Z7162 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R Z402 u88 88),Z4344,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1495 93),Z5643,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2311 45),Z6654,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3073 u64 64),(R Z7305 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4702,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5853,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2518 113),Z6836,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3321,Z7435,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3684,(R Z7653 u88 88),(R u65 Z63 65)⟩,⟨Z1115,(R Z5097 u78 78),Z1115,Z1115⟩,⟨(R Z2020 u47 47),(R Z6188 u88 88),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2749,(R (R Z7008 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨(R u102 Z277 102),Z3885,Z7778,(R u102 Z277 102)⟩,⟨Z1326,Z5471,Z1326,Z1326⟩,⟨Z2205,(R (R Z6448 u64 64) u128 128),Z2205,Z2205⟩,⟨(R u113 Z2921 113),Z7198,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z476,Z4459,Z476,Z476⟩,⟨(R u93 Z1516 93),Z5760,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨Z2329,(R (R Z6698 u64 64) u128 128),Z2329,Z2329⟩,⟨Z3105,(R (R Z7337 u16 16) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4755 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1793 43),Z5869,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2551 113),Z6894,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3395,(R (R Z7485 u64 64) u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,(R (R (R Z7677 u64 64) u88 88) u128 128),(R u65 Z125 65)⟩,⟨Z1146,(R Z5151 u78 78),Z1146,Z1146⟩,⟨Z2057,(R (R Z6246 u16 16) u88 88),Z2057,Z2057⟩,⟨(R u102 Z2777 102),(R Z7062 u16 16),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4042,(R (R Z7822 u64 64) u128 128),(R (R Z347 u79 79) u87 87)⟩,⟨Z1348,Z5501,Z1348,Z1348⟩,⟨(R u107 Z2236 107),Z6520,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2979,(R Z7234 u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z593 76),Z4574,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1546 93),Z5783,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨Z2435,Z6739,Z2435,Z2435⟩,⟨Z3176,(R Z7365 u16 16),Z3176,Z3176⟩⟩,⟨⟨Z927,Z4810,Z927,Z927⟩,⟨Z1858,Z6010,Z1858,Z1858⟩,⟨(R u113 Z2605 113),(R Z6923 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3464,(R Z7571 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3813,(R (R (R Z7711 u31 31) u64 64) u128 128),(R u84 Z177 84)⟩,⟨(R u23 Z1211 23),(R Z5175 u78 78),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨Z2084,Z6300,Z2084,Z2084⟩,⟨Z2830,(R (R (R Z7117 u64 64) u88 88) u128 128),Z2830,Z2830⟩⟩,⟨⟨Z372,(R Z4168 u78 78),(R (R Z7851 u64 64) u128 128),Z372⟩,⟨(R u27 Z1414 27),Z5620,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6582,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z2997,Z7278,Z2997,Z2997⟩⟩,⟨⟨(R u76 Z613 76),Z4664,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R (R (R Z1648 u16 16) u31 31) u64 64),Z5812,(R (R (R Z1648 u16 16) u31 31) u64 64),(R (R (R Z1648 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2499 49),Z6811,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3208 u128 128),(R Z7411 u88 88),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R u84 Z1036 84) u88 88),Z4864,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1890,Z6066,Z1890,Z1890⟩,⟨Z2660,Z6961,Z2660,Z2660⟩,⟨Z3548,Z7603,Z3548,Z3548⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40814 ok40814)
