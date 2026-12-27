import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s32837 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228021) (lf 936856487249707076) (lf 57349)) (node (lf 303139) (lf 954849988058529820) (lf 303139) (lf 303139)) (node (lf 1135012671898681516) (lf 14161674320) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1810525) (lf 1062930883168108564) (lf 1810525) (lf 1810525))) (node (node (lf 79791760605869320014209028) (lf 918841537642201128) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 128104447385737) (lf 7084324430306089467934) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455614661) (lf 1062965523690389572) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547813) (lf 15973367858) (lf 16443547813) (lf 16443547813))) (node (node (lf 5301854223) (lf 8264825971336519286800) (lf 5301854223) (lf 5301854223)) (node (lf 2886000655) (lf 7600923344060025405484) (lf 2886000655) (lf 2886000655)) (node (lf 131405666967755) (lf 6567707499954620760076) (lf 131405666967755) (lf 131405666967755)) (node (lf 7315726417) (lf 1062952877159186468) (lf 7315726417) (lf 7315726417))) (node (node (lf 810731505810817156) (lf 927825091356753944) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702322573461) (lf 7822347340931912024140) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002017000365523092) (lf 91268994875406) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549853) (lf 103365904629808) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1597587) (lf 954870333050617872) (lf 1071984268622495824) (lf 1597587)) (node (lf 99517145063557) (lf 900814488306286620) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953559217) (lf 950373881590972452) (lf 12953559217) (lf 12953559217)) (node (lf 16980353229) (lf 96768029491236) (lf 16980353229) (lf 16980353229))) (node (node (lf 6198790635083801870468) (lf 878307492533633076) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129205167038635) (lf 7822257243650597011486) (lf 129205167038635) (lf 129205167038635)) (node (lf 5302231115) (lf 9002677715489687502856) (lf 5302231115) (lf 5302231115)) (node (lf 7047028777) (lf 16376103028) (lf 7047028777) (lf 7047028777))) (node (node (lf 44531361898509) (lf 6862900443329807499280) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737416605713) (lf 8264979113515059462196) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535523123217) (lf 129751768203276) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727329415221) (lf 9002812839971183280166) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10671546503) (lf 6862945483724127797272) (lf 10671546503) (lf 10671546503)) (node (lf 3825639465) (lf 122608164077576) (lf 3825639465) (lf 3825639465)) (node (lf 2023647) (lf 1071953477867274254) (lf 2023647) (lf 2023647)) (node (lf 3285391) (lf 1098982774495150128) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221568645) (lf 94568939094044) (lf 13221568645) (lf 13221568645)) (node (lf 1035920284480454790) (lf 954865381221548060) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 125908377215173) (lf 1044951123838697520) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990885) (lf 107763280150566) (lf 1990885) (lf 1990885))) (node (node (lf 11476787339) (lf 918839882200645667) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416805) (lf 9298167906335885885470) (lf 59926672416805) (lf 59926672416805)) (node (lf 3984911095072614334532) (lf 6493992579054663139336) (lf 3984911095072614334532) (lf 3984911095072614334532)) (node (lf 16040943819) (lf 6494001601647080685604) (lf 16040943819) (lf 16040943819))) (node (node (lf 114910844559503) (lf 9297933711458680799248) (lf 114910844559503) (lf 114910844559503)) (node (lf 1466419) (lf 7822284280641524072506) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 7231889365801174908940) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104664461525) (lf 6567833617236861780010) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118757524684936) (lf 8264952076524132401176) (lf 118757524684936) (lf 118757524684936)) (node (lf 105016045559979) (lf 950367282910494732) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564368537) (lf 127553281785876) (lf 14564368537) (lf 14564368537)) (node (lf 3277077) (lf 936853188043735090) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208351879) (lf 138551552344092) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128485) (lf 954876376337989660) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503794375) (lf 129756532932664) (lf 15503794375) (lf 15503794375)) (node (lf 7047258181) (lf 97868346441776) (lf 7047258181) (lf 7047258181))) (node (node (lf 95117487743109) (lf 1135020368882270286) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390243469) (lf 7822284270745919422504) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 1044909887320424456) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590605) (lf 8707655926492527198244) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013723795) (lf 7822320286348798918672) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 9298059838636526469184) (lf 1482805) (lf 1482805)) (node (lf 1990867) (lf 882782497342423052) (lf 1990867) (lf 1990867)) (node (lf 8255266875) (lf 882808892466692138) (lf 8255266875) (lf 8255266875))) (node (node (lf 414347110381682700) (lf 8265042148516679974936) (lf 414347110381682700) (lf 414347110381682700)) (node (lf 9224227824150619963546) (lf 14966620196) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827037) (lf 9002776801278559600660) (lf 1827037) (lf 1827037)) (node (lf 3227973) (lf 129755123646520) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1062963873886077008) (lf 1138821)) (node (lf 1351843) (lf 810740295393411100) (lf 1351843) (lf 1351843)) (node (lf 105565935583390) (lf 1949907) (lf 105565935583390) (lf 105565935583390)) (node (lf 6510321693) (lf 936852086518841364) (lf 6510321693) (lf 6510321693))) (node (node (lf 92919001325703) (lf 1134999476013858856) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560081976655523119240) (lf 7822194193255813709854) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107132035269) (lf 1099008065611399276) (lf 128107132035269) (lf 128107132035269)) (node (lf 57181517430822) (lf 13153894456) (lf 57181517430822) (lf 57181517430822))) (node (node (lf 113809185431687) (lf 774698303697944592) (lf 113809185431687) (lf 113809185431687)) (node (lf 2818883598) (lf 7527172396562072010796) (lf 2818883598) (lf 2818883598)) (node (lf 113813078204559) (lf 9002677717688710758412) (lf 113813078204559) (lf 113813078204559)) (node (lf 7248609360) (lf 130854635733028) (lf 7248609360) (lf 7248609360))) (node (node (lf 954862087049461892) (lf 6198817661073102192664) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702322458773) (lf 8265096221399022469198) (lf 134702322458773) (lf 134702322458773)) (node (lf 680007) (lf 12617629710) (lf 680007) (lf 680007)) (node (lf 16980353213) (lf 1062946276330897456) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1409359877) (lf 774708756306296856) (lf 1409359877) (lf 1409359877)) (node (lf 6641602578041397330052) (lf 1008900880973791260) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1614019) (lf 1098994318561935396) (lf 1614019) (lf 1614019)) (node (lf 1826975) (lf 12752027684) (lf 1826975) (lf 1826975))) (node (node (lf 7379454317793767399558) (lf 1008905283517022260) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1053944578930204834) (lf 7600923336363444011038) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15772262603) (lf 96766150443016) (lf 15772262603) (lf 15772262603)) (node (lf 128108608430249) (lf 114362363281476) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 26939175837705) (lf 7822131135164449013776) (lf 26939175837705) (lf 26939175837705)) (node (lf 3288670225) (lf 7822284277342989189172) (lf 3288670225) (lf 3288670225)) (node (lf 5436448841) (lf 6567779557548658819084) (lf 5436448841) (lf 5436448841)) (node (lf 13724904574675183108148) (lf 1044926379994841126) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 252215324504653832) (lf 9297915701458217795608) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 3825541145) (lf 130856044789768) (lf 3825541145) (lf 3825541145)) (node (lf 2023575) (lf 882808890587643918) (lf 2023575) (lf 2023575)) (node (lf 3350935) (lf 9002947953457562779696) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 105564055535644) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663461) (lf 918839882200645660) (lf 26940786663461) (lf 26940786663461)) (node (lf 125907840311429) (lf 116010422566962) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990887) (lf 15973269542) (lf 1990887) (lf 1990887))) (node (node (lf 7453250302387237781643) (lf 927847087293972544) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 486415151055273996) (lf 7822194198753371848744) (lf 486415151055273996) (lf 486415151055273996)) (node (lf 3984911095072614285324) (lf 6494001586253917896712) (lf 3984911095072614285324) (lf 3984911095072614285324)) (node (lf 9224444023324234301610) (lf 7674593222366639472676) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114910844559497) (lf 8264952072126085890064) (lf 114910844559497) (lf 114910844559497)) (node (lf 3959840787) (lf 8265042167208377647162) (lf 3959840787) (lf 3959840787)) (node (lf 114912724066449) (lf 792710503989641228) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023667) (lf 8707655929791062081578) (lf 2023667) (lf 2023667))) (node (node (lf 1946378259) (lf 7822257240352062128152) (lf 1946378259) (lf 1946378259)) (node (lf 138001394393267) (lf 14161133582) (lf 138001394393267) (lf 138001394393267)) (node (lf 1777865) (lf 6493992585651732906004) (lf 1777865) (lf 1777865)) (node (lf 3227941) (lf 9002947954557074407474) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7305658333200028598407) (lf 864780749256523806) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339370061833) (lf 1135023662652096540) (lf 31339370061833) (lf 31339370061833)) (node (lf 15503777927) (lf 122608701374532) (lf 15503777927) (lf 15503777927)) (node (lf 7315693605) (lf 107763951239216) (lf 7315693605) (lf 7315693605))) (node (node (lf 774698310208405636) (lf 1135023665269669972) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304007577741) (lf 8265042157312772997160) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960629901) (lf 936852085713534984) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135037413930598604) (lf 846774597486788644) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 29139004497941) (lf 9298077826646756917264) (lf 29139004497941) (lf 29139004497941)) (node (lf 29140480991253) (lf 9298077853035035983936) (lf 29140480991253) (lf 29140480991253)) (node (lf 4280059004650550607940) (lf 104466222252044) (lf 4280059004650550607940) (lf 4280059004650550607940)) (node (lf 16846315707) (lf 130854501564458) (lf 16846315707) (lf 16846315707))) (node (node (lf 50579481198604) (lf 9298077831044803428376) (lf 50579481198604) (lf 50579481198604)) (node (lf 106115557187757) (lf 14161412144) (lf 106115557187757) (lf 106115557187757)) (node (lf 1810587) (lf 855780696156143636) (lf 1810587) (lf 1810587)) (node (lf 3162443) (lf 1098986069003108408) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138823) (lf 107212047613968) (lf 130857722937452) (lf 1138823)) (node (lf 1351717) (lf 918826688060915740) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 950356289404665892) (lf 1581121) (lf 1581121)) (node (lf 8389369933) (lf 1071971070456234004) (lf 8389369933) (lf 8389369933))) (node (node (lf 92918464454789) (lf 900814494413422636) (lf 92918464454789) (lf 92918464454789)) (node (lf 1400875) (lf 7379508364282998194206) (lf 1400875) (lf 1400875)) (node (lf 128107132035209) (lf 630578718380752904) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257831) (lf 1949752) (lf 15638257831) (lf 15638257831))) (node (node (lf 711647915559436422) (lf 900799095143366672) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 401453) (lf 7600977387255553949740) (lf 401453) (lf 401453)) (node (lf 8781650092566125265038) (lf 96766418878476) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679219) (lf 846773498109362214) (lf 7852679219) (lf 7852679219))) (node (node (lf 204823) (lf 7084261376612771282968) (lf 204823) (lf 204823)) (node (lf 1098977826827436180) (lf 14161084424) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827033) (lf 846766899428884494) (lf 1827033) (lf 1827033)) (node (lf 9335178535360133824700) (lf 882808892869345328) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483134469) (lf 918841536568459288) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 900818886352863260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 122608164356138) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510313560) (lf 129753378816036) (lf 6510313560) (lf 6510313560))) (node (node (lf 2885804043) (lf 878307492936286266) (lf 2885804043) (lf 2885804043)) (node (lf 1417261) (lf 7822320294045380313118) (lf 1417261) (lf 1417261)) (node (lf 15772246155) (lf 12751798280) (lf 15772246155) (lf 15772246155)) (node (lf 15638012073) (lf 127557308317776) (lf 15638012073) (lf 15638012073))) (node (node (lf 360314359609671692) (lf 8264898028930557345808) (lf 360314359609671692) (lf 360314359609671692)) (node (lf 106114751766673) (lf 9298077846437966217268) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436448785) (lf 9002749775282748817420) (lf 5436448785) (lf 5436448785)) (node (lf 16443662549) (lf 104466222465062) (lf 16443662549) (lf 16443662549))) (node (node (lf 396347555212083208) (lf 7527046284777389129752) (lf 396347555212083208) (lf 396347555212083208)) (node (lf 35737953443865) (lf 14966423564) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973385289) (lf 90169885884436) (lf 5973385289) (lf 5973385289)) (node (lf 3293449) (lf 882803388063350834) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 113262784528412) (lf 1105927) (lf 1105927)) (node (lf 31339370061863) (lf 1135012667535654940) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412670170696942895236) (lf 1062965522482430002) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 11408965674) (lf 1925315) (lf 1925315))) (node (node (lf 42334217707533) (lf 1008911880586788928) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304007577771) (lf 8264952085320225423400) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871749) (lf 765686707202113544) (lf 130305886871749) (lf 130305886871749)) (node (lf 8389501005) (lf 765702100364902436) (lf 8389501005) (lf 8389501005))) (node (node (lf 936845489248256140) (lf 8264979093723850162192) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 133603213615283) (lf 8265069188806141919290) (lf 133603213615283) (lf 133603213615283)) (node (lf 941365585509941392) (lf 8707655913298387664908) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007273) (lf 8707664936990316838954) (lf 2007273) (lf 2007273))) (node (node (lf 3959676955) (lf 7527136356769936703512) (lf 3959676955) (lf 3959676955)) (node (lf 105015911276699) (lf 950349691261059092) (lf 105015911276699) (lf 105015911276699)) (node (lf 1007709) (lf 9002749779680795328532) (lf 1007709) (lf 1007709)) (node (lf 3162411) (lf 9003074055346641010738) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40133852274697) (lf 1008895937332641822) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318121824421) (lf 6862945487022662680606) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729796874309) (lf 127558315638888) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 15973351472) (lf 15906709733) (lf 15906709733))) (node (node (lf 918828891447050372) (lf 684626310076760080) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8707709976289488486564) (lf 7527082324569524437036) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132620) (lf 78074720927756) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298226494919463764140) (lf 936838887815708708) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 83418980840614172431630340) (lf 711652306021744664) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325255864357) (lf 8265096213702441074752) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307415701) (lf 1062952875548573708) (lf 119311307415701) (lf 119311307415701)) (node (lf 563017031416119388) (lf 9003074050948594499626) (lf 563017031416119388) (lf 563017031416119388))) (node (node (lf 17044175241230) (lf 9298113859841822457880) (lf 17044175241230) (lf 17044175241230)) (node (lf 139100906021037) (lf 1728568) (lf 139100906021037) (lf 139100906021037)) (node (lf 1826971) (lf 801722101290909716) (lf 1826971) (lf 1826971)) (node (lf 3228003) (lf 1098992666072973368) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1204363) (lf 864780748316999696) (lf 130857722953836) (lf 1204363)) (node (lf 88255274414894044026257412) (lf 1134999473395925020) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362534960) (lf 116009483042852) (lf 4362534960) (lf 4362534960)) (node (lf 15101305037) (lf 1071986463619252244) (lf 15101305037) (lf 15101305037))) (node (node (lf 92919001391241) (lf 1008900880973979692) (lf 92919001391241) (lf 92919001391241)) (node (lf 3959775243) (lf 9297969747952281223198) (lf 3959775243) (lf 3959775243)) (node (lf 8560262138234951729288) (lf 81372987424776) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 13960183888) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 927828394254614662) (lf 1008885487810871312) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4362477585) (lf 8265096202707324796972) (lf 4362477585) (lf 4362477585)) (node (lf 5436465229) (lf 12751831052) (lf 5436465229) (lf 5436465229)) (node (lf 16846315699) (lf 8560081975002093977638) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893331) (lf 8264852997332330070040) (lf 10268893331) (lf 10268893331)) (node (lf 3758506006) (lf 950357387037261832) (lf 3758506006) (lf 3758506006)) (node (lf 1728711) (lf 846770197963816974) (lf 1728711) (lf 1728711)) (node (lf 16913268928) (lf 130854501613616) (lf 16913268928) (lf 16913268928)))) (node (node (node (lf 4630814725) (lf 1135014318682636312) (lf 4630814725) (lf 4630814725)) (node (lf 843815) (lf 1135006070465789980) (lf 843815) (lf 843815)) (node (lf 97926681115943859833552900) (lf 116011094638640) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942183) (lf 96768163708966) (lf 942183) (lf 942183))) (node (node (lf 10403029131) (lf 900825483422728227) (lf 10403029131) (lf 10403029131)) (node (lf 24741897609229) (lf 7822347315643144585246) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162629) (lf 129751499767816) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846266603) (lf 15973810280) (lf 16846266603) (lf 16846266603))) (node (node (lf 97316511015053) (lf 7527046280379342618640) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318323159184) (lf 9298167918430513791028) (lf 97318323159184) (lf 97318323159184)) (node (lf 6510223377) (lf 6494019602851450667020) (lf 6510223377) (lf 6510223377)) (node (lf 16980549813) (lf 1098982773824061478) (lf 16980549813) (lf 16980549813))) (node (node (lf 84122707067016) (lf 7084360455804573614104) (lf 84122707067016) (lf 84122707067016)) (node (lf 67074169126938) (lf 950357387305697292) (lf 67074169126938) (lf 67074169126938)) (node (lf 5973286937) (lf 97866467393556) (lf 5973286937) (lf 5973286937)) (node (lf 3244301) (lf 936852088532107314) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 123156241842204) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999399) (lf 1135017065582231580) (lf 57728185999399) (lf 57728185999399)) (node (lf 6912811079) (lf 116011630624824) (lf 6912811079) (lf 6912811079)) (node (lf 8929278100447367282850) (lf 114360618450986) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 81000834017453136196747268) (lf 927851487487967304) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 103915460059277) (lf 9297996775047603634216) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323589) (lf 8560081958509419560968) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016824868412175078228012) (lf 792723698129174564) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 3422724115) (lf 7822284257551779889168) (lf 3422724115) (lf 3422724115)) (node (lf 1089973376486105250) (lf 7527172407557188288576) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 696403) (lf 8707664920497642422284) (lf 696403) (lf 696403)) (node (lf 2056315) (lf 1044928579018096682) (lf 2056315) (lf 2056315))) (node (node (lf 12550627475) (lf 9298023787849274884120) (lf 12550627475) (lf 12550627475)) (node (lf 102816351084699) (lf 116011094409236) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007691) (lf 6567806583544469602324) (lf 1007691) (lf 1007691)) (node (lf 3162419) (lf 127555966140472) (lf 3162419) (lf 3162419)))) (node (node (node (lf 79791760533807327459983364) (lf 774711505823563816) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104984289447) (lf 7822176178857304195102) (lf 128104984289447) (lf 128104984289447)) (node (lf 3246987285079943315464) (lf 134154580099188) (lf 3246987285079943315464) (lf 3246987285079943315464)) (node (lf 16443613413) (lf 107764085456946) (lf 16443613413) (lf 16443613413))) (node (node (lf 43431850270727) (lf 7084234350616960499728) (lf 43431850270727) (lf 43431850270727)) (node (lf 8707709976289488437388) (lf 7084387488397454164012) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 43985767317518) (lf 81373255860236) (lf 43985767317518) (lf 43985767317518)) (node (lf 131407344877774) (lf 1098968476816965668) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 99516071190661) (lf 837753097467166744) (lf 99516071190661) (lf 99516071190661)) (node (lf 103915996995733) (lf 7822338331533634011208) (lf 103915996995733) (lf 103915996995733)) (node (lf 9003002018649834406084) (lf 1062953975060201484) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980599021) (lf 7674647272159237783600) (lf 16980599021) (lf 16980599021))) (node (node (lf 999903581552459926) (lf 810734797835190300) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 864795044787683500) (lf 1728702) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 2056395) (lf 9002812830075578630164) (lf 2056395) (lf 2056395)) (node (lf 3309929) (lf 130857722282040) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 155655) (lf 3277173) (lf 1044942878306795588) (lf 155655)) (node (lf 319523) (lf 1008893184392282140) (lf 319523) (lf 319523)) (node (lf 106115691405471) (lf 15570985064) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321749) (lf 130851816275988) (lf 6510321749) (lf 6510321749))) (node (node (lf 84122371432583) (lf 927848736896958504) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104984289417) (lf 7379472335485979164702) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595147973) (lf 1062965524495695952) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369543845) (lf 134152364916786) (lf 15369543845) (lf 15369543845))) (node (node (lf 87420906365067) (lf 9297843639466133225488) (lf 87420906365067) (lf 87420906365067)) (node (lf 3221569574) (lf 7822284272944942678060) (lf 3221569574) (lf 3221569574)) (node (lf 114912858300559) (lf 666609714423037964) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315726385) (lf 130854501515300) (lf 7315726385) (lf 7315726385))) (node (node (lf 954846693886673028) (lf 954846689523630104) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103915996881045) (lf 8265069198701746569292) (lf 103915996881045) (lf 103915996881045)) (node (lf 729171) (lf 93468018163726) (lf 729171) (lf 729171)) (node (lf 16980549821) (lf 104465416257584) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 7158066364012550996100) (lf 1008913528579162128) (lf 1071986467645784144) (lf 7158066364012550996100)) (node (lf 125906229469349) (lf 918828887084204060) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115624304816) (lf 1044957720103157796) (lf 106115624304816) (lf 106115624304816)) (node (lf 1135030266232471756) (lf 97867541135396) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 7379382255801213173892) (lf 900818892459933748) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129204227498123) (lf 8264979101420431556638) (lf 129204227498123) (lf 129204227498123)) (node (lf 7181295691) (lf 90169080578056) (lf 7181295691) (lf 7181295691)) (node (lf 13282128667113555558440) (lf 13960200272) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 26939175854089) (lf 7084261372214724771856) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362477613) (lf 7379562419573154644020) (lf 4362477613) (lf 4362477613)) (node (lf 6510223439) (lf 134149814779916) (lf 6510223439) (lf 6510223439)) (node (lf 68727329300565) (lf 103365233541158) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 711652314142883974) (lf 7084306412609045069848) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3825639449) (lf 950373879711924232) (lf 3825639449) (lf 3825639449)) (node (lf 1826967) (lf 1071954577378918414) (lf 1826967) (lf 1826967)) (node (lf 3293443) (lf 8707746005082144538672) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000375941) (lf 107213926793244) (lf 10000375941) (lf 10000375941)) (node (lf 1035920284480454790) (lf 1008908577555300380) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 117111478853765) (lf 1044957720908464176) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876163) (lf 114360350015526) (lf 1876163) (lf 1876163))) (node (node (lf 13624270987) (lf 918839888039215168) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416781) (lf 6641602578033813061672) (lf 59926672416781) (lf 59926672416781)) (node (lf 3394561239868911419404) (lf 738665109437841416) (lf 3394561239868911419404) (lf 3394561239868911419404)) (node (lf 16040943787) (lf 747687701855387684) (lf 16040943787) (lf 16040943787))) (node (node (lf 97316510998665) (lf 6862999522521609830416) (lf 97316510998665) (lf 97316510998665)) (node (lf 3959857203) (lf 8265006138411358617658) (lf 3959857203) (lf 3959857203)) (node (lf 114912858284177) (lf 8707628891700623392780) (lf 114912858284177) (lf 114912858284177)) (node (lf 139104664330421) (lf 792726996664057898) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118757524668552) (lf 9297969744653746339864) (lf 118757524668552) (lf 118757524668552)) (node (lf 138001528627387) (lf 950373879980359692) (lf 138001528627387) (lf 138001528627387)) (node (lf 15101272265) (lf 129752305074196) (lf 15101272265) (lf 15101272265)) (node (lf 3293461) (lf 1062953977610338354) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355835527) (lf 774708756708950046) (lf 13355835527) (lf 13355835527)) (node (lf 31338833158153) (lf 1008919572671741980) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490512007) (lf 134154579509304) (lf 13490512007) (lf 13490512007)) (node (lf 7047258149) (lf 11811618864) (lf 7047258149) (lf 7047258149))) (node (node (lf 112709673787525) (lf 1008922871206674467) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304007577765) (lf 8265006128515753967656) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629957) (lf 1062924286098341896) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590573) (lf 1071953479343669284) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013756563) (lf 8265042144118633463824) (lf 12013756563) (lf 12013756563)) (node (lf 31339638579237) (lf 7600977398250670227520) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728659) (lf 1044912086343680012) (lf 1728659) (lf 1728659)) (node (lf 16980599027) (lf 936852087995236394) (lf 16980599027) (lf 16980599027))) (node (node (lf 50579481247764) (lf 9298059816646293913624) (lf 50579481247764) (lf 50579481247764)) (node (lf 9224218816401005428890) (lf 14161330214) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810643) (lf 6567833605142233874452) (lf 1810643) (lf 1810643)) (node (lf 3260741) (lf 15973466168) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 130855843889232) (lf 1204357)) (node (lf 1368227) (lf 837761893560287260) (lf 1368227) (lf 1368227)) (node (lf 105565935583390) (lf 1949919) (lf 105565935583390) (lf 105565935583390)) (node (lf 6241820749) (lf 1062952876085444628) (lf 6241820749) (lf 6241820749))) (node (node (lf 110511187370119) (lf 1135014319756378152) (lf 110511187370119) (lf 110511187370119)) (node (lf 1044928033423917192) (lf 8264916051025648255006) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912455598217) (lf 5239505895649074839560) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040927463) (lf 13959299128) (lf 16040927463) (lf 16040927463))) (node (node (lf 113810124972175) (lf 810727101253779472) (lf 113810124972175) (lf 113810124972175)) (node (lf 1450033) (lf 7600959372857044434988) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297862) (lf 90169349013516) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7248609328) (lf 765703199876530214) (lf 7248609328) (lf 7248609328))) (node (node (lf 954862087250813060) (lf 6346391613663047041048) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 846776247694688404) (lf 9298167932724164952142) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 581655) (lf 114358739402766) (lf 581655) (lf 581655)) (node (lf 139104664527037) (lf 130853695324208) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 2483101701) (lf 864780748853870616) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113757855906) (lf 1135001672419213340) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630403) (lf 1099000915631702052) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 107763145932836) (lf 1843297) (lf 1843297))) (node (node (lf 7379454317793767399556) (lf 1008913530995081268) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1053936882281627786) (lf 7822284265248361283614) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13758980235) (lf 97865662087176) (lf 13758980235) (lf 13758980235)) (node (lf 15638241481) (lf 127556503011396) (lf 15638241481) (lf 15638241481))) (node (node (lf 44531361882121) (lf 8264852992934283558928) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362477585) (lf 8265006135112823734324) (lf 4362477585) (lf 4362477585)) (node (lf 44535388905489) (lf 738667308461096972) (lf 44535388905489) (lf 44535388905489)) (node (lf 112434676543674628493180980) (lf 1062940778772758566) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 396330512580509704) (lf 6862963498122637312024) (lf 396330512580509704) (lf 396330512580509704)) (node (lf 35737953542185) (lf 1098994316682887176) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798002143725928598) (lf 1044938477173276686) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3178761) (lf 1071984266475012144) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221666949) (lf 107215269134364) (lf 13221666949) (lf 13221666949)) (node (lf 31338833174565) (lf 927847081589604380) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670172896167502018) (lf 116011094655026) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892547) (lf 134151559610406) (lf 1892547) (lf 1892547))) (node (node (lf 1155085) (lf 927848738507571264) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 8264916056523206393896) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082885) (lf 747672308692598792) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 8560036937906308562980) (lf 1941613) (lf 1941613))) (node (node (lf 792713258540826760) (lf 9297969740255699828752) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 7718002739) (lf 8265060181606887161914) (lf 7718002739) (lf 7718002739)) (node (lf 123709085556881) (lf 846773496364531724) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023655) (lf 9002803834970951778346) (lf 2023655) (lf 2023655))) (node (node (lf 1946378251) (lf 8264979098121896673304) (lf 1946378251) (lf 1946378251)) (node (lf 103916399583387) (lf 116011094360078) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564270233) (lf 6567779561946705330196) (lf 14564270233) (lf 14564270233)) (node (lf 3260709) (lf 1071984266609229874) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1122313) (lf 878307491057238046) (lf 1122313) (lf 1122313)) (node (lf 57728186064937) (lf 1135030259721961500) (lf 57728186064937) (lf 57728186064937)) (node (lf 8486430125394151096454) (lf 116012436914256) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564549) (lf 114361021104176) (lf 7852564549) (lf 7852564549))) (node (node (lf 918813498284261508) (lf 1135023667417153620) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915460010125) (lf 8265096200508301541416) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132676) (lf 1044938476770623496) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413930598572) (lf 8707664933691781955620) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 46731190542357) (lf 8265096187314162008080) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987412517) (lf 7822347334334842257472) (lf 64324987412517) (lf 64324987412517)) (node (lf 3394597273064513765396) (lf 882808890453426188) (lf 3394597273064513765396) (lf 3394597273064513765396)) (node (lf 16846250171) (lf 1098981674580869162) (lf 16846250171) (lf 16846250171))) (node (node (lf 2080587798) (lf 7822347312344609701912) (lf 2080587798) (lf 2080587798)) (node (lf 139101174472891) (lf 14966718512) (lf 139101174472891) (lf 139101174472891)) (node (lf 1827027) (lf 8707655917696434176020) (lf 1827027) (lf 1827027)) (node (lf 3244363) (lf 1044949469739221048) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204359) (lf 878288798419763216) (lf 936856487383924804) (lf 1204359)) (node (lf 29140078370853) (lf 927833887449874460) (lf 29140078370853) (lf 29140078370853)) (node (lf 532536) (lf 1004399484933111844) (lf 532536) (lf 532536)) (node (lf 6241755165) (lf 9002947938064399990804) (lf 6241755165) (lf 6241755165))) (node (node (lf 110510650499205) (lf 900827139401121836) (lf 110510650499205) (lf 110510650499205)) (node (lf 3959791659) (lf 7527082316872943042590) (lf 3959791659) (lf 3959791659)) (node (lf 8560262142083443769540) (lf 846753704886501384) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911047) (lf 16375513144) (lf 16040911047) (lf 16040911047))) (node (node (lf 927820697673220230) (lf 918813493921284112) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4362477609) (lf 8265060173910305767468) (lf 4362477609) (lf 4362477609)) (node (lf 8781650092016033906830) (lf 97865930522636) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 549502933931802674) (lf 855780697364103206) (lf 549502933931802674) (lf 549502933931802674))) (node (node (lf 188435) (lf 7379409281792660979736) (lf 188435) (lf 188435)) (node (lf 1098981675319459988) (lf 950349690455752712) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1777863) (lf 846767998940528654) (lf 1777863) (lf 1777863)) (node (lf 2072801) (lf 936852088397889584) (lf 2072801) (lf 2072801)))) (node (node (node (lf 4630618117) (lf 927848735823216664) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 918833285130780700) (lf 1368103) (lf 1368103)) (node (lf 46734143692805) (lf 950357389721616432) (lf 46734143692805) (lf 46734143692805)) (node (lf 6510313552) (lf 15973253156) (lf 6510313552) (lf 6510313552))) (node (node (lf 5033287691) (lf 927848738104918074) (lf 5033287691) (lf 5033287691)) (node (lf 26941055131685) (lf 8265042151815214858270) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634004080183119200394) (lf 107761266884616) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1049465172316979368) (lf 129756331606096) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 360314359609671688) (lf 6862963493724590800912) (lf 360314359609671688) (lf 360314359609671688)) (node (lf 106114751733905) (lf 7822347327737772490804) (lf 106114751733905) (lf 106114751733905)) (node (lf 6510223433) (lf 6494001588452941152268) (lf 6510223433) (lf 6510223433)) (node (lf 16443662517) (lf 130854501531686) (lf 16443662517) (lf 16443662517))) (node (node (lf 396347555212066824) (lf 7822194189957278826520) (lf 396347555212066824) (lf 396347555212066824)) (node (lf 1531963) (lf 950349690724188172) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 91269397528596) (lf 5973385241) (lf 5973385241)) (node (lf 3326217) (lf 1044932977064607794) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1006706695) (lf 116559171977244) (lf 1006706695) (lf 1006706695)) (node (lf 26940786663433) (lf 927851479636181020) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172895966150788) (lf 1098994319501459506) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 12617859114) (lf 1925283) (lf 1925283))) (node (node (lf 42334217805837) (lf 1008913531800387648) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460059301) (lf 9297969753449839362088) (lf 103915460059301) (lf 103915460059301)) (node (lf 112713566560397) (lf 846770197561163784) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389500973) (lf 846770199440212004) (lf 8389500973) (lf 8389500973))) (node (node (lf 936845489248256136) (lf 7379562399781945344016) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 133602810945683) (lf 8265096210403906191418) (lf 133602810945683) (lf 133602810945683)) (node (lf 1008921229322190992) (lf 1071953477733056524) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007257) (lf 9002812842170206535722) (lf 2007257) (lf 2007257))) (node (node (lf 10671579283) (lf 7600923333064909127704) (lf 10671579283) (lf 10671579283)) (node (lf 138001528610995) (lf 950350790772703252) (lf 138001528610995) (lf 138001528610995)) (node (lf 761883) (lf 6567788569145960087572) (lf 761883) (lf 761883)) (node (lf 3244331) (lf 1099009162908434482) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40134926016521) (lf 1008913529518686238) (lf 40134926016521) (lf 40134926016521)) (node (lf 92919941079177) (lf 7084306415907579953182) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120437257) (lf 129756533588076) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 134152230699056) (lf 16443580645) (lf 16443580645))) (node (node (lf 918828891648401540) (lf 5829855753602429288464) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707655931444491223180) (lf 7822230229749414133804) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854107422429315212) (lf 6493893502061884063756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413527748780) (lf 1044925280483213348) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 99516071190675) (lf 756688302966538264) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864341) (lf 9298113881832055013440) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510330671253) (lf 130854501318668) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727664967772) (lf 801737494453698608) (lf 68727664967772) (lf 68727664967772))) (node (node (lf 105014032031887) (lf 9298167903037351002136) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557138605) (lf 1826872) (lf 106115557138605) (lf 106115557138605)) (node (lf 1728715) (lf 846774596413046804) (lf 1728715) (lf 1728715)) (node (lf 3309923) (lf 1062977062656868408) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1335435) (lf 878307490117713936) (lf 1099008064202113132) (lf 1335435)) (node (lf 99517413531813) (lf 810742494416699420) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115691421873) (lf 122606552809508) (lf 106115691421873) (lf 106115691421873)) (node (lf 16980386013) (lf 9003074038853966594068) (lf 16980386013) (lf 16980386013))) (node (node (lf 110511187435657) (lf 1008913530458210348) (lf 110511187435657) (lf 110511187435657)) (node (lf 7181131819) (lf 7084387480700872769566) (lf 7181131819) (lf 7181131819)) (node (lf 8560262142083443769480) (lf 666607515399782408) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 15570796648) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 1134986279256293392) (lf 1187857) (lf 1187857)) (node (lf 532529) (lf 9298113870836938735660) (lf 532529) (lf 532529)) (node (lf 44535523155985) (lf 107761535320076) (lf 44535523155985) (lf 44535523155985)) (node (lf 9224480056519836713138) (lf 1071953479477887014) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671562903) (lf 9297870665461944008728) (lf 10671562903) (lf 10671562903)) (node (lf 3758407702) (lf 116007603994632) (lf 3758407702) (lf 3758407702)) (node (lf 2023635) (lf 846773496498749454) (lf 2023635) (lf 2023635)) (node (lf 3162371) (lf 1098981674983522352) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 107212987154460) (lf 9463472261) (lf 9463472261)) (node (lf 127004935774343) (lf 864793387331960860) (lf 127004935774343) (lf 127004935774343)) (node (lf 117111747322053) (lf 122608164405296) (lf 117111747322053) (lf 117111747322053)) (node (lf 106994141370981130044981282) (lf 97867675353126) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476770955) (lf 900825489529700416) (lf 11476770955) (lf 11476770955)) (node (lf 59926403964965) (lf 8265069173412979130398) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388872717) (lf 15973023752) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 134155988795496) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697059469) (lf 7600833256674315042832) (lf 114908697059469) (lf 114908697059469)) (node (lf 105564995944592) (lf 7379562422871689527354) (lf 105564995944592) (lf 105564995944592)) (node (lf 114912858317001) (lf 6567806579146423091212) (lf 114912858317001) (lf 114912858317001)) (node (lf 16443547861) (lf 8560226090190170095654) (lf 16443547861) (lf 16443547861))) (node (node (lf 972861642219094152) (lf 7379508360984463310872) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 67074169061402) (lf 116007872430092) (lf 67074169061402) (lf 67074169061402)) (node (lf 15101272277) (lf 9932570644) (lf 15101272277) (lf 15101272277)) (node (lf 3293453) (lf 1044938479589195826) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208302727) (lf 123151745310748) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241161) (lf 954875276826345500) (lf 57727112241161) (lf 57727112241161)) (node (lf 6912860231) (lf 116012436029496) (lf 6912860231) (lf 6912860231)) (node (lf 1876069) (lf 127554758180906) (lf 1876069) (lf 1876069))) (node (node (lf 95117487743115) (lf 1135017070347386952) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304812884139) (lf 7379562412976084877352) (lf 130304812884139) (lf 130304812884139)) (node (lf 114912724033677) (lf 1071953477464621064) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639757) (lf 846773497975144484) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10134659219) (lf 8265006115321614434320) (lf 10134659219) (lf 10134659219)) (node (lf 1089970077883973778) (lf 7600959383852160712768) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 942163) (lf 9002812825677532119052) (lf 942163) (lf 942163)) (node (lf 1024123) (lf 1062942977796014122) (lf 1024123) (lf 1024123))) (node (node (lf 12550627467) (lf 7527172385566955733016) (lf 12550627467) (lf 12550627467)) (node (lf 138001260109995) (lf 950367283447365652) (lf 138001260109995) (lf 138001260109995)) (node (lf 614427) (lf 765693304271880212) (lf 614427) (lf 614427)) (node (lf 3350935) (lf 129754989428792) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605864921497911300) (lf 878296496611885096) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447402121) (lf 8264898036627138740254) (lf 128104447402121) (lf 128104447402121)) (node (lf 3837283095438648967176) (lf 122609506697296) (lf 3837283095438648967176) (lf 3837283095438648967176)) (node (lf 15906676933) (lf 114361155321906) (lf 15906676933) (lf 15906676933))) (node (node (lf 2080514063) (lf 7379382255796850196496) (lf 2080514063) (lf 2080514063)) (node (lf 3288686631) (lf 8264979109117012951084) (lf 3288686631) (lf 3288686631)) (node (lf 43985767284750) (lf 6051198665889813790732) (lf 43985767284750) (lf 43985767284750)) (node (lf 16040935630) (lf 104466222448676) (lf 16040935630) (lf 16040935630))) (node (node (lf 117108257235077) (lf 864774695634042904) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702859460787) (lf 8265060189303468556360) (lf 134702859460787) (lf 134702859460787)) (node (lf 8117540287063797563540) (lf 9003074034455920082956) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980598973) (lf 8707664940288851722288) (lf 16980598973) (lf 16980598973))) (node (node (lf 999903581552459918) (lf 864777994168942620) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1135012671898730676) (lf 1827006) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1663131) (lf 103364025581588) (lf 1663131) (lf 1663131)) (node (lf 3342701) (lf 1099008059235991608) (lf 3342701) (lf 3342701)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309941) (lf 130855038582852) (lf 77978150488493595035746308)) (node (lf 352291) (lf 1134993975837704220) (lf 352291) (lf 352291)) (node (lf 105565935583390) (lf 15839420524) (lf 105565935583390) (lf 105565935583390)) (node (lf 6510321741) (lf 1098959680723943444) (lf 6510321741) (lf 6510321741))) (node (node (lf 92918464454791) (lf 954855490918711336) (lf 92918464454791) (lf 92918464454791)) (node (lf 792726454291169416) (lf 7527046288075924013086) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 128106595147913) (lf 130857454690408) (lf 128106595147913) (lf 128106595147913)) (node (lf 9003074085041038983332) (lf 1540152) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 113809185431691) (lf 711647907975233552) (lf 113809185431691) (lf 113809185431691)) (node (lf 3221569550) (lf 8265006130714777223212) (lf 3221569550) (lf 3221569550)) (node (lf 131405666967751) (lf 846758103201513484) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315529777) (lf 1098981674178215972) (lf 7315529777) (lf 7315529777))) (node (node (lf 954862087250813074) (lf 1008889885857382424) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702859460773) (lf 8265096220299510841420) (lf 134702859460773) (lf 134702859460773)) (node (lf 729159) (lf 96766553096206) (lf 729159) (lf 729159)) (node (lf 16980484317) (lf 936845484885475376) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1089541) (lf 1135014318145765392) (lf 1071986469256396904) (lf 1089541)) (node (lf 99517413499013) (lf 927836086473162780) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 1062965521542905892) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 11006312484) (lf 1843423) (lf 1843423))) (node (node (lf 7379454313395251101828) (lf 927840490224205876) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129205167022219) (lf 7379562407478526738462) (lf 129205167022219) (lf 129205167022219)) (node (lf 99740291179273090748661770) (lf 91268592222216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257865) (lf 15839248492) (lf 15638257865) (lf 15638257865))) (node (node (lf 44531361898505) (lf 7379409277394614468624) (lf 44531361898505) (lf 44531361898505)) (node (lf 3288702993) (lf 7527136372163099492404) (lf 3288702993) (lf 3288702993)) (node (lf 53331750412305) (lf 6272631652368769122316) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727329169461) (lf 104464745168934) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1253401) (lf 7379454317788934766616) (lf 1253401) (lf 1253401)) (node (lf 4362543145) (lf 1044951121154342920) (lf 4362543145) (lf 4362543145)) (node (lf 2023623) (lf 103363622928398) (lf 2023623) (lf 2023623)) (node (lf 3318163) (lf 8560226095687728234544) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 107214463729692) (lf 11074117765) (lf 11074117765)) (node (lf 126455045701766) (lf 1135009369000722460) (lf 126455045701766) (lf 126455045701766)) (node (lf 125908377247941) (lf 130856045117488) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876131) (lf 127554489745446) (lf 1876131) (lf 1876131))) (node (node (lf 11476885643) (lf 918839882200670272) (lf 11476885643) (lf 11476885643)) (node (lf 59926403915789) (lf 6862963506918730334248) (lf 59926403915789) (lf 59926403915789)) (node (lf 3984857050227617071116) (lf 846766899026231304) (lf 3984857050227617071116) (lf 3984857050227617071116)) (node (lf 16846250155) (lf 846768000416923684) (lf 16846250155) (lf 16846250155))) (node (node (lf 114908697043081) (lf 7084360451406527102992) (lf 114908697043081) (lf 114908697043081)) (node (lf 3557187603) (lf 9298023806540972556346) (lf 3557187603) (lf 3557187603)) (node (lf 123709085573265) (lf 9002776796880513089548) (lf 123709085573265) (lf 123709085573265)) (node (lf 134705544077493) (lf 846773498377797674) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1269787) (lf 7084387477402337886232) (lf 1269787) (lf 1269787)) (node (lf 103916399648939) (lf 1062965519932293132) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843417) (lf 15973122068) (lf 1843417) (lf 1843417)) (node (lf 3326229) (lf 130854635847730) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208417415) (lf 878296495940796446) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999397) (lf 1135020364117164060) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503843527) (lf 14161526972) (lf 15503843527) (lf 15503843527)) (node (lf 7852630117) (lf 12617908272) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552868493) (lf 1008922871206674499) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915728511117) (lf 9298023796645367906344) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793800333) (lf 1098953083654176776) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307497500845) (lf 9002803831672416895012) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7748434236364146507923) (lf 9298059812248247402512) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638579221) (lf 7822338327135587500096) (lf 31339638579221) (lf 31339638579221)) (node (lf 1744981) (lf 1062926485121597452) (lf 1744981) (lf 1744981)) (node (lf 16980599019) (lf 1044938479052324906) (lf 16980599019) (lf 16980599019))) (node (node (lf 50579481247756) (lf 7822338305145354944536) (lf 50579481247756) (lf 50579481247756)) (node (lf 9224227823600260169882) (lf 14161362986) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810635) (lf 792714902036152340) (lf 1810635) (lf 1810635)) (node (lf 3293509) (lf 936856480001851448) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1062977068025610344) (lf 1335429)) (node (lf 1400995) (lf 864783491727163420) (lf 1400995) (lf 1400995)) (node (lf 12886466718) (lf 16376291444) (lf 12886466718) (lf 12886466718)) (node (lf 8389369941) (lf 1098981673104474132) (lf 8389369941) (lf 8389369941))) (node (node (lf 110512261111943) (lf 864785697394393132) (lf 110512261111943) (lf 110512261111943)) (node (lf 1044931881915957384) (lf 9297933719155262193694) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128107668906181) (lf 76974940848136) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577798375) (lf 15570108472) (lf 16577798375) (lf 16577798375))) (node (node (lf 113810124955787) (lf 837748699420655632) (lf 113810124955787) (lf 113810124955787)) (node (lf 3288703017) (lf 8265042159511796252716) (lf 3288703017) (lf 3288703017)) (node (lf 8191291231262545068174) (lf 91268860657676) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7248412720) (lf 846770199574429734) (lf 7248412720) (lf 7248412720))) (node (node (lf 1237015) (lf 6641539518842936737816) (lf 1237015) (lf 1237015)) (node (lf 1098981675319574692) (lf 9298167936022699835476) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 48384015122454) (lf 15973072910) (lf 48384015122454) (lf 48384015122454)) (node (lf 139104664395965) (lf 1098975073886732336) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4630585349) (lf 864774695835664408) (lf 4630585349) (lf 4630585349)) (node (lf 8412490009117514285188) (lf 837768490630152220) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663171) (lf 950356289538883622) (lf 1663171) (lf 1663171)) (node (lf 53332488683600) (lf 114360215797796) (lf 53332488683600) (lf 53332488683600))) (node (node (lf 1006739467) (lf 1135014320561684532) (lf 1006739467) (lf 1006739467)) (node (lf 8633913990596238000266) (lf 8265006123018195828766) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15772278987) (lf 9127264264) (lf 15772278987) (lf 15772278987)) (node (lf 15638241449) (lf 129755526299716) (lf 15638241449) (lf 15638241449))) (node (node (lf 44533509398541) (lf 9297870661063897497616) (lf 44533509398541) (lf 44533509398541)) (node (lf 106114751766697) (lf 9298023803242437673012) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510223437) (lf 846766899294666764) (lf 6510223437) (lf 6510223437)) (node (lf 13724936101521842143284) (lf 130853024235558) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 396347555212083220) (lf 7084324427007554584600) (lf 396347555212083220) (lf 396347555212083220)) (node (lf 35737953542169) (lf 950340894631034892) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777753) (lf 130854501335054) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 1071986465498300464) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221798021) (lf 109964249595932) (lf 13221798021) (lf 13221798021)) (node (lf 22542605918217) (lf 954868679756480540) (lf 22542605918217) (lf 22542605918217)) (node (lf 7822338331541218279556) (lf 950367285460631602) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892515) (lf 96768432144426) (lf 1892515) (lf 1892515))) (node (node (lf 24740957921293) (lf 954868685058244672) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915728511147) (lf 9297933724652820332584) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306155323595) (lf 846767998537875464) (lf 130306155323595) (lf 130306155323595)) (node (lf 8389501035) (lf 9002758795676143108132) (lf 8389501035) (lf 8389501035))) (node (node (lf 936828446616682632) (lf 7084387473004291375120) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 92487031319405306755432466) (lf 9298077849736501100602) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 123709085524113) (lf 7231916387398939181068) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023669) (lf 801734195918815274) (lf 2023669) (lf 2023669))) (node (node (lf 3959660571) (lf 9297996766251510611992) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393259) (lf 14161182740) (lf 138001394393259) (lf 138001394393259)) (node (lf 1777817) (lf 738671706507608084) (lf 1777817) (lf 1777817)) (node (lf 3309861) (lf 9003056040948131495986) (lf 3309861) (lf 3309861)))) (node (node (node (lf 22541666164743) (lf 918841536971112478) (lf 22541666164743) (lf 22541666164743)) (node (lf 57727649128457) (lf 6346436652957855711262) (lf 57727649128457) (lf 57727649128457)) (node (lf 1646665) (lf 122609506680912) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 127555160834096) (lf 7852564517) (lf 7852564517))) (node (node (lf 7527046280383705464964) (lf 1135030262339436640) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 9298167911833444024360) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 130854501285896) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1067481769849749676) (lf 9002812838871671652388) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46732801155093) (lf 9298113855443775946768) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987412501) (lf 8265069192104676802624) (lf 64324987412501) (lf 64324987412501)) (node (lf 4280059004650550607892) (lf 936852085981970444) (lf 4280059004650550607892) (lf 4280059004650550607892)) (node (lf 1135045111048913082) (lf 8707746001783609655338) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 2080587790) (lf 8265069170114444247064) (lf 2080587790) (lf 2080587790)) (node (lf 103916399665325) (lf 14161428530) (lf 103916399665325) (lf 103916399665325)) (node (lf 1827019) (lf 1071953478269927444) (lf 1827019) (lf 1827019)) (node (lf 3318163) (lf 1062963868517138488) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 837759150552727568) (lf 130855843905616) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 954855485616750620) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 532528) (lf 950357388916310052) (lf 532528) (lf 532528)) (node (lf 8389369885) (lf 1071984264595963924) (lf 8389369885) (lf 8389369885))) (node (node (lf 92919001325701) (lf 1008900880973791267) (lf 92919001325701) (lf 92919001325701)) (node (lf 3020251147) (lf 7822230222052832739358) (lf 3020251147) (lf 3020251147)) (node (lf 7969930299079227113608) (lf 78074452492296) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911015) (lf 1556668) (lf 16040911015) (lf 16040911015))) (node (node (lf 927828394321764490) (lf 927820693310242832) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3288670225) (lf 9298077842039919706156) (lf 3288670225) (lf 3288670225)) (node (lf 1712209) (lf 9395699724) (lf 1712209) (lf 1712209)) (node (lf 16846332147) (lf 7231916401692590342182) (lf 16846332147) (lf 16846332147))) (node (node (lf 253975) (lf 7526983234382605828120) (lf 253975) (lf 253975)) (node (lf 3825623079) (lf 1004392885984198664) (lf 3825623079) (lf 3825623079)) (node (lf 2023641) (lf 1071947980309053454) (lf 2023641) (lf 2023641)) (node (lf 2072769) (lf 1044938479454978096) (lf 2072769) (lf 2072769)))) (node (node (node (lf 2483200005) (lf 1008895936929988632) (lf 2483200005) (lf 2483200005)) (node (lf 335911) (lf 954862082686615580) (lf 335911) (lf 335911)) (node (lf 97926681079912863791333380) (lf 116010288349232) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510280784) (lf 134151425392676) (lf 6510280784) (lf 6510280784))) (node (node (lf 5033517067) (lf 1008908582051905594) (lf 5033517067) (lf 5033517067)) (node (lf 26941055131661) (lf 8265060166213724373022) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 114358336749576) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 15973613648) (lf 7315742763) (lf 7315742763))) (node (node (lf 360314359609655304) (lf 7084324422609508073488) (lf 360314359609655304) (lf 360314359609655304)) (node (lf 864788446778294416) (lf 8265096207105371308084) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 53331750363153) (lf 747674507715854348) (lf 53331750363153) (lf 53331750363153)) (node (lf 16980549861) (lf 936853187238428710) (lf 16980549861) (lf 16980549861))) (node (node (lf 84122774184073) (lf 8264916047727113371672) (lf 84122774184073) (lf 84122774184073)) (node (lf 32438948806682) (lf 1004392886252634124) (lf 32438948806682) (lf 32438948806682)) (node (lf 6510288969) (lf 93468420816916) (lf 6510288969) (lf 6510288969)) (node (lf 3178765) (lf 1062947375842525234) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617319431) (lf 116561319460892) (lf 2617319431) (lf 2617319431)) (node (lf 57727649128487) (lf 954873077803057180) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630279) (lf 1099000916571226162) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 12752076842) (lf 1990851) (lf 1990851))) (node (node (lf 81000833945388945089052676) (lf 1135012670153392192) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 7084387486198430908456) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871693) (lf 792708304966385672) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315497005) (lf 8707628904894762926116) (lf 7315497005) (lf 7315497005))) (node (node (lf 936845489248239752) (lf 7527136352371890192400) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 133603213598867) (lf 9298113878533520130106) (lf 133603213598867) (lf 133603213598867)) (node (lf 1008921229322158224) (lf 9002803818478277361676) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1908953) (lf 103365501976618) (lf 1908953) (lf 1908953))) (node (node (lf 10671579275) (lf 7822284261949826400280) (lf 10671579275) (lf 10671579275)) (node (lf 105015911211163) (lf 950356288330924052) (lf 105015911211163) (lf 105015911211163)) (node (lf 680011) (lf 747678905762365460) (lf 680011) (lf 680011)) (node (lf 3309867) (lf 12752224312) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40134926082057) (lf 1134996726899245086) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402149) (lf 7379454321087469649950) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259970569) (lf 15973638332) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 11945836594) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 6346364587667236257808) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488486540) (lf 8264952087519248678956) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898083468) (lf 846754804666581004) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407344877774) (lf 1062939679261130788) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 117108257235091) (lf 774702701744455704) (lf 117108257235091) (lf 117108257235091)) (node (lf 64324987297813) (lf 9298167925027583557696) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206549) (lf 1098981672567603212) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727664902236) (lf 846774598292095024) (lf 68727664902236) (lf 68727664902236))) (node (node (lf 105014031999119) (lf 756691601501437980) (lf 105014031999119) (lf 105014031999119)) (node (lf 139101174472885) (lf 1728700) (lf 139101174472885) (lf 139101174472885)) (node (lf 2056403) (lf 7231925398996240449556) (lf 2056403) (lf 2056403)) (node (lf 3178857) (lf 130857453813816) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1597579) (lf 927848735286345744) (lf 8707800059272789360708) (lf 1597579)) (node (lf 95119098552453) (lf 837764092583575580) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575613) (lf 116011094540324) (lf 12953575613) (lf 12953575613)) (node (lf 14832804045) (lf 91270471270436) (lf 14832804045) (lf 14832804045))) (node (node (lf 110512261177481) (lf 1135001675037114412) (lf 110512261177481) (lf 110512261177481)) (node (lf 90068884532266470469812234) (lf 7379535385880762466334) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560262142083443753096) (lf 7231790284410349322248) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047274569) (lf 15839232108) (lf 7047274569) (lf 7047274569))) (node (node (lf 9346855575561) (lf 6346391609265000529936) (lf 9346855575561) (lf 9346855575561)) (node (lf 401425) (lf 9298167914032467279916) (lf 401425) (lf 401425)) (node (lf 53331750412361) (lf 114358605185036) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007157) (lf 801731996895559718) (lf 2007157) (lf 2007157))) (node (node (lf 10268893319) (lf 6346436649659320827928) (lf 10268893319) (lf 10268893319)) (node (lf 3355754518) (lf 122604673761288) (lf 3355754518) (lf 3355754518)) (node (lf 1728663) (lf 855780695753490446) (lf 1728663) (lf 1728663)) (node (lf 3227907) (lf 1044939578966605872) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000343173) (lf 92369915805724) (lf 10000343173) (lf 10000343173)) (node (lf 92370185240710) (lf 900822184887795740) (lf 92370185240710) (lf 92370185240710)) (node (lf 125907840344261) (lf 950367285326413872) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 11140530214) (lf 1892581) (lf 1892581))) (node (node (lf 13624254603) (lf 900825483422752832) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964941) (lf 8265096195010743402526) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162573) (lf 134149546344456) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 15973843052) (lf 15906726059) (lf 15906726059))) (node (node (lf 97316511015049) (lf 7822194185559232315408) (lf 97316511015049) (lf 97316511015049)) (node (lf 105564995911824) (lf 7527136375461634375738) (lf 105564995911824) (lf 105564995911824)) (node (lf 123709085573325) (lf 765688906225369100) (lf 123709085573325) (lf 123709085573325)) (node (lf 16443547829) (lf 8707800042780114944038) (lf 16443547829) (lf 16443547829))) (node (node (lf 118757524684948) (lf 7527082313574408159256) (lf 118757524684948) (lf 118757524684948)) (node (lf 549471593488007194) (lf 116011094343692) (lf 549471593488007194) (lf 549471593488007194)) (node (lf 14564368585) (lf 12617678868) (lf 14564368585) (lf 14564368585)) (node (lf 3326221) (lf 130854501630002) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355786375) (lf 123158389325852) (lf 13355786375) (lf 13355786375)) (node (lf 31339370061861) (lf 1008918473160097820) (lf 31339370061861) (lf 31339370061861)) (node (lf 6912794631) (lf 127557509644344) (lf 6912794631) (lf 6912794631)) (node (lf 7315726437) (lf 129753781469226) (lf 7315726437) (lf 7315726437))) (node (node (lf 112709673787531) (lf 954876383787122766) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739125901) (lf 7527136365566029725736) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960662733) (lf 9002812823478508863496) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104127639725) (lf 7674638258362913259556) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10403094675) (lf 9298023783451228373008) (lf 10403094675) (lf 10403094675)) (node (lf 8929061900174174208146) (lf 7822320312737077985344) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1745107) (lf 103363488710668) (lf 1745107) (lf 1745107)) (node (lf 8389615675) (lf 1098971775351849002) (lf 8389615675) (lf 8389615675))) (node (node (lf 837756402512576650) (lf 7600959361861928157208) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 7010609527555859234970) (lf 1062965520469164052) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1007643) (lf 846770198366470164) (lf 1007643) (lf 1007643)) (node (lf 3178821) (lf 15973449784) (lf 3178821) (lf 3178821)))) (node (node (node (lf 79791760605869319544422404) (lf 837761900606865448) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318121808009) (lf 9297915704756752678942) (lf 97318121808009) (lf 97318121808009)) (node (lf 3837319128084159971336) (lf 15973736638) (lf 3837319128084159971336) (lf 3837319128084159971336)) (node (lf 15906676901) (lf 127555295051826) (lf 15906676901) (lf 15906676901))) (node (node (lf 43432789811215) (lf 7526956208386795044880) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288686607) (lf 7379562415175108132908) (lf 3288686607) (lf 3288686607)) (node (lf 43435675926542) (lf 6272559594774731063308) (lf 43435675926542) (lf 43435675926542)) (node (lf 16040902862) (lf 936852087592583204) (lf 16040902862) (lf 16040902862))) (node (node (lf 117110136316053) (lf 900803493189877784) (lf 117110136316053) (lf 117110136316053)) (node (lf 99517816152213) (lf 8265069196502723313736) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406036) (lf 81373390077966) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139105067245757) (lf 1071954579660619824) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 999903581552427150) (lf 900806791724777500) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1135012671898730668) (lf 14161576004) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 2056347) (lf 882786895388934164) (lf 2056347) (lf 2056347)) (node (lf 3285391) (lf 129755124301932) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 1106053) (lf 3342709) (lf 1044949475376562256) (lf 1106053)) (node (lf 417827) (lf 774711497837576220) (lf 417827) (lf 417827)) (node (lf 12886466746) (lf 15839518828) (lf 12886466746) (lf 12886466746)) (node (lf 8389402717) (lf 104466222317588) (lf 8389402717) (lf 8389402717))) (node (node (lf 110510650499207) (lf 1008913530189774888) (lf 110510650499207) (lf 110510650499207)) (node (lf 1044931881915957412) (lf 7600833264370896437278) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 119311039013061) (lf 130857723125868) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047274535) (lf 1556536) (lf 7047274535) (lf 7047274535))) (node (node (lf 87420906365063) (lf 756683904920027152) (lf 87420906365063) (lf 87420906365063)) (node (lf 3221536782) (lf 9298023798844391161900) (lf 3221536782) (lf 3221536782)) (node (lf 131405666967695) (lf 8707529812508821061644) (lf 131405666967695) (lf 131405666967695)) (node (lf 7047094321) (lf 936853187104210980) (lf 7047094321) (lf 7047094321))) (node (node (lf 7822230218758660702340) (lf 1134990677302804504) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702859460757) (lf 9298167931624653324364) (lf 134702859460757) (lf 134702859460757)) (node (lf 729111) (lf 9529917454) (lf 729111) (lf 729111)) (node (lf 16980484285) (lf 1044931877552980016) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 872488965) (lf 107212584484888) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 954857684640038940) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 130856045019172) (lf 614467) (lf 614467)) (node (lf 1827023) (lf 12617809956) (lf 1827023) (lf 1827023))) (node (node (lf 7379454317793297612932) (lf 927848737702264884) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 837764100167843978) (lf 7527136360068471586846) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13893214411) (lf 93467615510536) (lf 13893214411) (lf 13893214411)) (node (lf 15638257833) (lf 1949886) (lf 15638257833) (lf 15638257833))) (node (node (lf 44533509398543) (lf 7526983229984559317008) (lf 44533509398543) (lf 44533509398543)) (node (lf 4362477609) (lf 7600923348458071916596) (lf 4362477609) (lf 4362477609)) (node (lf 5436465169) (lf 6493992581253686394892) (lf 5436465169) (lf 5436465169)) (node (lf 13724936101522781798452) (lf 936839987327336486) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 31337759285257) (lf 8264898033328603856920) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543129) (lf 1044957718224109576) (lf 4362543129) (lf 4362543129)) (node (lf 1630359) (lf 130851413622798) (lf 1630359) (lf 1630359)) (node (lf 3326211) (lf 1071971072335282224) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221601413) (lf 102265520603164) (lf 13221601413) (lf 13221601413)) (node (lf 1384489) (lf 900825483422728220) (lf 1384489) (lf 1384489)) (node (lf 117111747289221) (lf 1098994319367241776) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 129753513033766) (lf 1925351) (lf 1925351))) (node (node (lf 13624500363) (lf 918841539252813888) (lf 13624500363) (lf 13624500363)) (node (lf 486415151055323148) (lf 7084324435803647606824) (lf 486415151055323148) (lf 486415151055323148)) (node (lf 3984911095072614334476) (lf 8560027915313891016712) (lf 3984911095072614334476) (lf 3984911095072614334476)) (node (lf 15772246187) (lf 855775199671664676) (lf 15772246187) (lf 15772246187))) (node (node (lf 114910844559501) (lf 7822230214356251344912) (lf 114910844559501) (lf 114910844559501)) (node (lf 7717953587) (lf 7822320309438543102010) (lf 7717953587) (lf 7717953587)) (node (lf 123709085556937) (lf 6567833600744187363340) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298262528114529304756) (lf 7231916403891613597738) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 2080612379) (lf 7379535382582227583000) (lf 2080612379) (lf 2080612379)) (node (lf 103916399648923) (lf 1098994316951322636) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101272217) (lf 134150351650836) (lf 15101272217) (lf 15101272217)) (node (lf 3178789) (lf 9002893911361545863218) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 837759151492251678) (lf 13356032135) (lf 13356032135)) (node (lf 57727112224777) (lf 1008922871206674460) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893165191) (lf 116011631607876) (lf 13893165191) (lf 13893165191)) (node (lf 7315693637) (lf 12752126000) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552835717) (lf 1008922877850550356) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304812916909) (lf 7527172394363048755240) (lf 130304812916909) (lf 130304812916909)) (node (lf 130305886822541) (lf 882808890184990728) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127393965) (lf 801730897383931940) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1220629) (lf 8265060158517142978576) (lf 1220629) (lf 1220629)) (node (lf 64325255864371) (lf 8265060184905422045248) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135043605) (lf 1098955282677432332) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980598971) (lf 1062952877561839658) (lf 16980598971) (lf 16980598971))) (node (node (lf 414347110381682700) (lf 8265060162915189489688) (lf 414347110381682700) (lf 414347110381682700)) (node (lf 106115557187765) (lf 14966669354) (lf 106115557187765) (lf 106115557187765)) (node (lf 2056413) (lf 846773496901402644) (lf 2056413) (lf 2056413)) (node (lf 3342661) (lf 1062957271447273528) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 878285499884830736) (lf 130857454501992) (lf 1597573)) (node (lf 1466531) (lf 900812289282998300) (lf 1466531) (lf 1466531)) (node (lf 12819316894) (lf 16376389748) (lf 12819316894) (lf 12819316894)) (node (lf 6241820701) (lf 9002893894868871446548) (lf 6241820701) (lf 6241820701))) (node (node (lf 84122371432581) (lf 878307491996762156) (lf 84122371432581) (lf 84122371432581)) (node (lf 1044931881915941000) (lf 7084360459103108497438) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 128106595131529) (lf 6493884492663606050824) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 15838576696) (lf 15638257863) (lf 15638257863))) (node (node (lf 113810124955783) (lf 864770297587531792) (lf 113810124955783) (lf 113810124955783)) (node (lf 4362477613) (lf 9298059827641410191404) (lf 4362477613) (lf 4362477613)) (node (lf 8781650092566125297806) (lf 93467883945996) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 6979977264) (lf 792724797640802342) (lf 6979977264) (lf 6979977264))) (node (node (lf 2080579607) (lf 6862900447727854010392) (lf 2080579607) (lf 2080579607)) (node (lf 1098981675319574676) (lf 950340894362599432) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1777875) (lf 134149948997646) (lf 1777875) (lf 1777875)) (node (lf 139104127525053) (lf 104466222546992) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1409392645) (lf 878307490654584856) (lf 1409392645) (lf 1409392645)) (node (lf 8412526037914533249156) (lf 864790088797028380) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 116011094556710) (lf 1613893) (lf 1613893)) (node (lf 53332488683600) (lf 127554355527716) (lf 53332488683600) (lf 53332488683600))) (node (node (lf 2885787659) (lf 864793393975787578) (lf 2885787659) (lf 2885787659)) (node (lf 1053944578863022218) (lf 9298023791147809767454) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893197963) (lf 12617580552) (lf 13893197963) (lf 13893197963)) (node (lf 128108474212521) (lf 134153572876356) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 44533509398537) (lf 7084306408210998558736) (lf 44533509398537) (lf 44533509398537)) (node (lf 97318390276241) (lf 8265060178308352278580) (lf 97318390276241) (lf 97318390276241)) (node (lf 53331750395921) (lf 8707601870102859120652) (lf 53331750395921) (lf 53331750395921)) (node (lf 16980549875) (lf 1098969576328593446) (lf 16980549875) (lf 16980549875))) (node (node (lf 3246879172297385738248) (lf 7379472332187444281368) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 31339638497305) (lf 14161117196) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510288981) (lf 130854635552782) (lf 6510288981) (lf 6510288981)) (node (lf 3227913) (lf 9003074054247129382960) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7231862348606289805445) (lf 112163272884252) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112241189) (lf 1008911876090232860) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412634141899923931268) (lf 1044951123972915250) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 97867943788586) (lf 1990891) (lf 1990891))) (node (node (lf 42333143965709) (lf 954870336271843392) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318390292621) (lf 7084360464600666636328) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082829) (lf 8560036922513145774088) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501029) (lf 6494019616045590200356) (lf 8389501029) (lf 8389501029))) (node (node (lf 7674638247921714299016) (lf 7822257235954015617040) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 102816485367955) (lf 7822347331036307374138) (lf 102816485367955) (lf 102816485367955)) (node (lf 1008921229322191048) (lf 7674638245168773726220) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023657) (lf 846774597889441834) (lf 2023657) (lf 2023657))) (node (node (lf 2080595979) (lf 7379562404179991855128) (lf 2080595979) (lf 2080595979)) (node (lf 105015911276715) (lf 14966489108) (lf 105015911276715) (lf 105015911276715)) (node (lf 761931) (lf 846766899831537684) (lf 761931) (lf 761931)) (node (lf 3326245) (lf 1071986465632518194) (lf 3326245) (lf 3326245)))) (node (node (node (lf 22541666230281) (lf 927848736225869854) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999369) (lf 6641584558137745408030) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120453701) (lf 127557510332520) (lf 44535120453701) (lf 44535120453701)) (node (lf 6778560549) (lf 129754184122416) (lf 6778560549) (lf 6778560549))) (node (node (lf 918828891648401546) (lf 1135030264486920288) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 6936768500368374268044) (lf 7084360466799689891884) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707800064226900869260) (lf 130854635503624) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413930401964) (lf 103365099323428) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 46732801187861) (lf 9298167898639304491024) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638464533) (lf 9298086860234290741312) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771141) (lf 1044938477039058956) (lf 134704738771141) (lf 134704738771141)) (node (lf 2072701) (lf 8707908131370195288106) (lf 2072701) (lf 2072701))) (node (node (lf 2080555022) (lf 8265096191712208519192) (lf 2080555022) (lf 2080555022)) (node (lf 139100906021045) (lf 14966734898) (lf 139100906021045) (lf 139100906021045)) (node (lf 2056415) (lf 9002803822876323872788) (lf 2056415) (lf 2056415)) (node (lf 3162467) (lf 130855843004472) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1597575) (lf 878304191582781456) (lf 1098992671039324240) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 1008898681950502940) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362534960) (lf 1004400584444756004) (lf 4362534960) (lf 4362534960)) (node (lf 15101305045) (lf 9003056024455457079316) (lf 15101305045) (lf 15101305045))) (node (node (lf 110511187370117) (lf 1008900885470511148) (lf 110511187370117) (lf 110511187370117)) (node (lf 7181017131) (lf 8264952079822667284510) (lf 7181017131) (lf 7181017131)) (node (lf 8560226109437932765320) (lf 6493893499862860808200) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 13154877508) (lf 15503777959) (lf 15503777959))) (node (node (lf 927828394321764486) (lf 954842291477118992) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 401449) (lf 9298086849239174463532) (lf 401449) (lf 401449)) (node (lf 53331750412365) (lf 12617613324) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662515) (lf 7674638259462424887334) (lf 16443662515) (lf 16443662515))) (node (node (lf 188423) (lf 7822131139562495524888) (lf 188423) (lf 188423)) (node (lf 3758506022) (lf 1004399483054063624) (lf 3758506022) (lf 3758506022)) (node (lf 1777815) (lf 765690005736996878) (lf 1777815) (lf 1777815)) (node (lf 1843393) (lf 1062952877964492848) (lf 1843393) (lf 1843393)))) (node (node (node (lf 4630683653) (lf 1008913529116033048) (lf 4630683653) (lf 4630683653)) (node (lf 6912548903) (lf 1008905279020367900) (lf 6912548903) (lf 6912548903)) (node (lf 97926681115941660810297348) (lf 122607358115888) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1013431976714764496) (lf 93469628776486) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9597722763) (lf 1008913531397734458) (lf 9597722763) (lf 9597722763)) (node (lf 59926672416811) (lf 9298077834343338311710) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535388921869) (lf 127552476479496) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040960235) (lf 129757942218856) (lf 16040960235) (lf 16040960235))) (node (node (lf 79724190736521) (lf 7379472327789397770256) (lf 79724190736521) (lf 79724190736521)) (node (lf 105564995944616) (lf 9298113875234985246772) (lf 105564995944616) (lf 105564995944616)) (node (lf 5436416017) (lf 846767998806310924) (lf 5436416017) (lf 5436416017)) (node (lf 16980549845) (lf 130854635749414) (lf 16980549845) (lf 16980549845))) (node (node (lf 119307280490633) (lf 9297933715856727310360) (lf 119307280490633) (lf 119307280490633)) (node (lf 67074169126954) (lf 950356287794053132) (lf 67074169126954) (lf 67074169126954)) (node (lf 6510288921) (lf 96766955749396) (lf 6510288921) (lf 6510288921)) (node (lf 3195149) (lf 1098976173398360114) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9597689991) (lf 123151745048604) (lf 9597689991) (lf 9597689991)) (node (lf 31338833174537) (lf 1008916274136809500) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302198343) (lf 14161510456) (lf 5302198343) (lf 5302198343)) (node (lf 1990819) (lf 107763548586026) (lf 1990819) (lf 1990819))) (node (node (lf 81000834017446539126980612) (lf 1135014321366990912) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 8264979106917989695528) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510062301381) (lf 846773496096096264) (lf 121510062301381) (lf 121510062301381)) (node (lf 68726792233005) (lf 6567833613938326896676) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1204243) (lf 7600923328666862616592) (lf 1204243) (lf 1204243)) (node (lf 837768498751226002) (lf 9298167921729048674362) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1008921229187940496) (lf 801717703244398604) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 135256306680024) (lf 882798990016839722) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 12550660251) (lf 8265006119719660945432) (lf 12550660251) (lf 12550660251)) (node (lf 138001528610987) (lf 116008409301012) (lf 138001528610987) (lf 138001528610987)) (node (lf 679963) (lf 6494019607249497178132) (lf 679963) (lf 679963)) (node (lf 3326251) (lf 114361826410552) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79790579942186610048679940) (lf 1135014319085289502) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318121824393) (lf 7527028273677414498334) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729796874249) (lf 15973736636) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 12617924658) (lf 15638241445) (lf 15638241445))) (node (node (lf 43431850270731) (lf 6641512492847125954576) (lf 43431850270731) (lf 43431850270731)) (node (lf 8707709974640019669132) (lf 9297969755648862617644) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 43985767317574) (lf 7674485122781442850828) (lf 43985767317574) (lf 43985767317574)) (node (lf 16040935654) (lf 130852890017828) (lf 16040935654) (lf 16040935654))) (node (node (lf 117110136283283) (lf 810731499300290584) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996995749) (lf 7600977402648716738632) (lf 103915996995749) (lf 103915996995749)) (node (lf 134704470204565) (lf 936853185493598220) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980599029) (lf 855781797546836016) (lf 16980599029) (lf 16980599029))) (node (node (lf 999886538786652302) (lf 774706000279355420) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 139100905971885) (lf 1827004) (lf 139100905971885) (lf 139100905971885)) (node (lf 1728667) (lf 8707664924895688933396) (lf 1728667) (lf 1728667)) (node (lf 3211625) (lf 1099005860212703288) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1335443) (lf 954852740864573456) (lf 8707908152260916215888) (lf 1335443)) (node (lf 125905692598437) (lf 864785690750451740) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575601) (lf 122608164306980) (lf 12953575601) (lf 12953575601)) (node (lf 16980353237) (lf 93469494558756) (lf 16980353237) (lf 16980353237))) (node (node (lf 110512261243017) (lf 864790095440904244) (lf 110512261243017) (lf 110512261243017)) (node (lf 102815948431499) (lf 7527109338470707314718) (lf 102815948431499) (lf 102815948431499)) (node (lf 1663051) (lf 7674512142180183867400) (lf 1663051) (lf 1663051)) (node (lf 7047274537) (lf 1949884) (lf 7047274537) (lf 7047274537))) (node (node (lf 26939175854093) (lf 6641539514444890226704) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288703017) (lf 7084387492795500675124) (lf 3288703017) (lf 3288703017)) (node (lf 5436465225) (lf 127552744914956) (lf 5436465225) (lf 5436465225)) (node (lf 68727329415253) (lf 855781796875747366) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10671546515) (lf 6641584554839210524696) (lf 10671546515) (lf 10671546515)) (node (lf 4362543157) (lf 116011094310920) (lf 4362543157) (lf 4362543157)) (node (lf 1827015) (lf 7674638246268285353998) (lf 1827015) (lf 1827015)) (node (lf 3252619) (lf 130854635831344) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074084997) (lf 107213658325020) (lf 11074084997) (lf 11074084997)) (node (lf 126455112851618) (lf 918836583665713180) (lf 126455112851618) (lf 126455112851618)) (node (lf 112713432342661) (lf 950373882396278832) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 12617826342) (lf 1925349) (lf 1925349))) (node (node (lf 10403045515) (lf 900827140743299136) (lf 10403045515) (lf 10403045515)) (node (lf 26941055082509) (lf 9298113863140357341214) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551661581) (lf 6125057697579801018376) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846282987) (lf 134156257230956) (lf 16846282987) (lf 16846282987))) (node (node (lf 114908697059465) (lf 8264916043329066860560) (lf 114908697059465) (lf 114908697059465)) (node (lf 864788446778294416) (lf 7600923351756606799930) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 114912858316945) (lf 846770197829599244) (lf 114912858316945) (lf 114912858316945)) (node (lf 16443416757) (lf 1071984265803923494) (lf 16443416757) (lf 16443416757))) (node (node (lf 972861642219094152) (lf 7822230218754297856024) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105016045559987) (lf 122608164110348) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777877) (lf 107762072190996) (lf 1777877) (lf 1777877)) (node (lf 3227925) (lf 1098981675117740082) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10134610055) (lf 138549404860444) (lf 10134610055) (lf 10134610055)) (node (lf 26940786647049) (lf 1135019264605519900) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893181639) (lf 127558314950712) (lf 13893181639) (lf 13893181639)) (node (lf 7852597349) (lf 134151828045866) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552835723) (lf 1008919579315667022) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915728511141) (lf 7600923341861002149928) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301325) (lf 103363220275208) (lf 121510062301325) (lf 121510062301325)) (node (lf 130307900154029) (lf 8560081973902582349860) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013707411) (lf 7527172381168909221904) (lf 12013707411) (lf 12013707411)) (node (lf 1089973376418857106) (lf 8265042170506912530496) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1728707) (lf 104463000338444) (lf 1728707) (lf 1728707)) (node (lf 1007675) (lf 104466222497834) (lf 1007675) (lf 1007675))) (node (node (lf 15944663597068) (lf 7822320290746845429784) (lf 15944663597068) (lf 15944663597068)) (node (lf 9224227824150620029098) (lf 14161313828) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 549489737577611290) (lf 8707628896098669903892) (lf 549489737577611290) (lf 549489737577611290)) (node (lf 3195205) (lf 134153036005432) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79791760605869320014209030) (lf 878307491728326696) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128104984289445) (lf 6641602572536254922782) (lf 128104984289445) (lf 128104984289445)) (node (lf 3837319128084159954952) (lf 950373883738456132) (lf 3837319128084159954952) (lf 3837319128084159954952)) (node (lf 16443547845) (lf 129754318340146) (lf 16443547845) (lf 16443547845))) (node (node (lf 5301739535) (lf 7822104113566684741648) (lf 5301739535) (lf 5301739535)) (node (lf 3288653839) (lf 7527136367765052981292) (lf 3288653839) (lf 3288653839)) (node (lf 114912858300615) (lf 6493920523659648335884) (lf 114912858300615) (lf 114912858300615)) (node (lf 131407344877774) (lf 1044938478649671716) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 117110136283269) (lf 918817891967795224) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702322573477) (lf 9298167929425630068808) (lf 134702322573477) (lf 134702322573477)) (node (lf 9002984002601856041108) (lf 90169483231246) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980549869) (lf 9002812845468741419056) (lf 16980549869) (lf 16980549869))) (node (node (lf 8191210140077751713934) (lf 927828389891653660) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1135011022429913260) (lf 14966882372) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9224371956932425629850) (lf 936830091722686484) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178869) (lf 15973466300) (lf 3178869) (lf 3178869)))))))
set_option maxRecDepth 524288 in
private def p32837 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34ce0cd8879046a18a444681f70216041c11e86fb1c912ede0c8839a8a2f2bfc43c82350c5222342e6819b0a2e24d419a80ef062a033c6998bb721e5145e0cd81d70c5207dc07a810b1602145c8c15187911a223c1d081c1037a2bbc8c2c17322d1460e1cd858b09f5460611a839aa2ff0c4c20b517d82d6078a8bdc55d22b9267630a899ca2f305fc0bb8022a2ef07344ce51758c3e1e428b9c4a70bfd45c63038630a2df17040de4319863210628b6c5c1229945ae04d9056a2d3023c0418022a2cf156421885688afb17042be516580e232b28b1c16b035945860678d20a2bf0d0c822515d82fa15f2316c5b50a6618b28adc10b209d45062b085fea21f1a443594c0ba05e008a503c6fb181526760b481e290f701c40d5487990f2443c43d899d22a6281a562c677045521ee5038ac510f52b2e0e381e2958b21e45038797159618242e6819b037a059c563913d15892b1e3148ac6959b16d429a862e959316842d48ac7880640f2561c61f0af929b629c863290f32b1c43c899d074e2b1c19b831b1cc521e6503887910f740fc53648798b9a281c0cd81bd02ce21ec5668615227a21e4562487b8b9a066c0de816710f22b248a048798b9a066c0de81c1007a18a4563887910f6075c0fb833700ae0c6c7318e71073e1bec561810d02e6008a86dc5c50aba436a8acce851d420dc471351578c32152c31b50b7a16e1a2c31f86b2a2ab1d2c3a486589003202440051538c1244628a8c04303020064078514f821614328a6c55d0c3a15f28a5cfd706de3bf28a4c55d0af915e621d8578a28f14fc25384eca28b19c437551438aba15e28a0cac310f22b141fc83431b7a39dc89fc15f06ad44f60e681e2a277071c89cc18f03d502ae0c79110815302a400380aaa26f0cac20a5135874e105a899c6710d6544c607d81eea25f1ccc39e8658a25b0c6c20b512b82d644a62ac856ca24f17340de512587460e62891c16703c544860ea911f820607da88ec6a50d31446e30a90fea23316dc31851178c0e43fa88ac31b0829444e22f849aa22307440f5510f8f2e2b2a886c117019e1b44690510b8eba1dca884c5cd2209441e2ac85af0ad944160cd81bca2071c743b951018e5e1cd432c4ac98b9a066c0de817d15921e4c81d8acaa1ff1d6c3b950fd833640f287dc1db096312c42ff46ef8c4a1bba87cc1d503f1085601c8214a1ef187421d857aa1eb12bc82646978d861bda121c20b0d2e090a879c23f20bb1d2c82e50f18c9e194c0b1835ca1df010c07850ed817603a2875c6710dd943a610680bb05b20ab2873c13901d142f635e80bb05ba0ab2079c691217903be077800901e5439635e82a8a1c71dbc1fd50e18336101286ec20f21b9437e3488279213543760af838120f5436e30b857ca1b317243588756a1af030415550d5884a12fc21c50d38bfe40bc26980f08fcb1fb43f250d181e2433e26a84e90bfd4336230849aa197057c864c0430301431e26985fe8db31ad436c50c588c6008a861c4250ace10da121c0670485417634b85aa900f012c82e47a98f52201a860c6b70dd542fe0ed81d9004542f603082448f6f20343db50bb8c9e1bda3cdc79b000942e603082ab0c8e091285bc68b0ded42d633e86eaa1671b142ff44538852139c22950b1884a19ac2b38438a15f08240248383046142b62de857ca157138c26885fe8fb3202c3ec50a98bf213c23d2c7a51009429e2148452a14b019c2d550a38d161aca850c7e310071ff4401509f8e221e863f187a110061ca284ec209008a0bac114509b80c2090284cc23d047e004432382aea12f1e0c3a347fb8f521fea84ac209009a1a0c11750938cca109401984bf08721c9436c50918dd2423e35c86bb0bfd423600c829f06b9422e10486810e2e08c4005835aa1131d4414644f584e20824844822d0c7a18fc27a5089800e002412086470555421e35e82aa8de708241bb86f2a10b10a40268683089d1f0e214804d0d0611423d2c7a50f851f4640587d0a1071af437650818c3e100227ac24100220aaa277c4f50bca13ba3ddc7ed0f7541fe2b2872ca0fb1ee43f0c8090fc141ee38b835ca0f30824026868304591f2640487c8a0ef1b1c06382ac8fe31ed43ee80d902de10e23cfc79f0fe218ea83ac6c305551bce1df835706b2002c32082308ddf185c2dd8636822f1bbc31f86f2822b04540088116a0e7030435e82aea0e318942e1854d0c6d41be312855d0b7616aa663c2550492331a836c6250a7a129c286448d81760b3c0744483891a120c2d5506b8d861be2834c3cf06be193c1575067a0b61bd2832c3e320c71dac3b48658a0c3410c0ff905f83aa008a24ec46108c6091224bc49d0b26125a82ec4290aee19fc229505b8d821afc2ff50598b9606fa82bc5cb0381415625084c2a0a712bc289505182fa06fa827c62708be129c29d850ca09b117c31285410a19412e3b38790a093332466a825919b11bf636182ae8df71bf432386faa08f17340e05045839a0ee20e1c6c70bfd06e60e1859703710f7e1e580c505590f761ef85fd07b9410e0cf81d303fd410636d86e10cb140fe0e390368dbb1b743718658a07b075c0fc503b8b5e40e63018630a06f06540f550358a7240ce2db8634a06316dc316502f817202f42ff502d8ca618fc0248230a057057c1ad502984020852813c04301d5) (ReplayFast.packedGroup 6 0x484a90ac15d03ed484e57e921188ae47ba907c19f004548360fe920b83ee075c20345d18ba21dca904c6d10e19439690385c50f26455c8728b06a40f26b458291ed143d481633f844ea40703d40a65201894e142a8ffc45709f547f60cf8164a3f71a5412247a38f461fa28fcc675089d47de2de9148a3eb185488551f3817603c28f8c04d0d0608c28f7c4a109ed47b63049030a39f027435891cf093547ae3158798a3d3450c8a4817f089d176626085d90ee9479e8a1804b089d441e88380d6a3c7129c28651df8b7e059c0b491df229147862e486b10932473e2d28756a35b1ac424b512b8cea112a883c79d0f71145e22f8492875f21e44d683af126a01bc50f91ab067e46b41948ca9225602a21d7d1e3135a441c57e85b910f201d450f8517160e46ac2df86a123c210bc1d78aff022e1b4475b91cf160a185c3a89142a3cb015c02e850ca3c7287c8d586ef160a473e43c89ad220e2bf403a83a9239d0ebe30e83aea3c3145423f43af8b7e450c1d7857aa3bf1cfc57751dd807a01042bd51c380ba16aa8c1c4452285441e50f8517220e15343cc5107943e441c4d6512b8b7e3c7c2bc83af82ce1cfc1d781a8a20f46ac37791531609439657f81170da23aca86ac0490afd42e628c86d109811fc621287f0a13f17048e150998d6e1bb2846c60f230541a630a8acaa0c3183c8954cc786ce427a406c62920c1202e30191069013083c83442158cde08523fec20d21311fce10690b88fdf083487247ed8cce43523f5c253198d1f9e00d908c869b081c1a6429d840a0a7221ac425086910de21284368873109421c4219840208622b4c5590ad1085e10082168f3b20243ce47bf90121efa3d7c8090f5d1f7e40687de8fb71f6c3f347b18fda1ec23e0c7fd0f8118ee405863a894b202c252479b90161e6a31dc7ef0c751fa63f9863a894b1fa425247a78fd61292002c7a700091e763ce8004a3b700641ae45798b7a18742bc51d9833607e28abc62522ad2be62e58af8a1f318a487c513f841e44fa858c037216103ce10580f2a1af083486b509b8416426a839c20d20e541ee107907aa1170dfc845449d84161272835c69520d5414e31390528dfb083437e4231841208c2117c209045d112e214844a88a310a4228471b8ac21c6a1efc20d07bd05962b1816484570824115422d841208b2114c209045109161058244854f083415346378c4a18da120c20b048108fe105823e847b082c11e45818aba16022bdc55d0af515fe2ae857e896710b4259444d88521132813c0b9204d113e214844e8a1b189c286446b885611aa157c20d055d0aa610682a8855b083415642ab841a0aaa287c6270a1d142e313850a8a23189c28845138c4e144a1aec20f06b90d7e107835e86b7083c1ad4357841e0d5a1acc20f06b140ae107902a83fb18a40fe41f78c5207da81ec629207907e631481f883f718a40fd51b98b8646e285ec20d2179437e10590dea0ef083483b44f5859613d2821c6292085475e065813483ff18a40ff51d58da23a3a8e9c4610b55474622f85430935473e0c885b70361473625384f0a397448401151c98a9212528e3c62708be16aa8e2c37306ea3bba8e1c1bd038205d48b451218c5244828e0c4850b5546d624f80cb09e146ae87991ab236a1724583887923722bfc08b86d1066e0c5c73751bf8ace311a8d9c725236546b687991ad10f146f63ad91bb8c2a1dc28dcc6250c32151c31b51aba1e62c1c30a91ab0b9a17144d69119160946de30a913ca3572c0c43c8afd21e62c1c8da86a10c4a16c444791b7237212d43688431022e3adc8d58eaca3732bfc30c91570c6e24d429e807323162c028dbc6250a2a14a431b861915fd46d68798798a36718543b951ad926a0cfc19491aca363040c8d7c107004546b649a8b0715fe045c07786d1019e35428d5c675089546a62d3849aa34f129c30c853d09d543f631290fca34b183c8d1c16b22792b161048ac4a34308d4788519f82ce4522879c51710f20e94879519d8eca1d8c32c519b8a7e13aa879c4130a2d42b62f485fd0f212be60cd809b0375145e28b8af8875f0ebc5774517a15a145c57cc7931609145e28b8af90c1243cc8cc8a81033618242e6862d15fa026c0e051998c1207348cbc631232b161c0f5519380d6411a8afc75f22bd46460678d1ca29f18a422f8543229d43de2e090f6a31f038c011456b8ab215aa8c6c0cf03c9462e22b847ca313071c0f5518782ce2b0e2df8ac2a30b14b43194517a07e145a8c1c16f2251457630486308f4700143f687a2a1ef1d0c8ae5075841a41d22bec55d0c3e15f2843c1db095617fa2b6c55902ce15b228bc7930a2d3ce634586f48367083484341a98366161c0d445d18bba17440f14ac38aba2b0a2bcc55d0af13c7e2ae90f69d8f3c7c79c836b1d8d42b68a989ac889311240274d338aba187c3a190ac8a2f34cc28b517fa2a6262a561c7371585458e2d99162882f0c4c1d284169a6721e41d28d32a2bb157430f915ca23f066c31481f7038206f408191849a6745fc43c4517960a2a04304851703ae21e41d489ad0b9a34cc879ca6d1269412678c826f209134ce1d489ad033618a488f91868a2f145c5824bb78c5243f228bc87903ae18a43b38235176e26b428b86211a6624d419a831521e62c0429280ff230543ce2538c350bfd)) (q (ReplayFast.packedGroup 6 0x4522978d1492286057c977c04b03014bb62f385e907c14bae00380eaa0874174122480da0864bac0ff880d0bf6119c28652eb8b4e068428692e9895e008a78fc5bd1e3d4b9e29880cf1a9d4b9617f8e48a5c7010c023857aa3634b4c8d8905fa5a607f40fd81a120bd4b86048808500454ac602292b0a5bf02dc08952938a624a4a96ec64106b111be2378a30a5b717e427552d983ae07ea96bc5970b4e126296ac46702121432969c1d3033e07e2405c725101547f60e991fca5a30d0c4e652cf83a617fa966c4a109f1483e0d0920ea59714a490852c988ae13da963c6d10eba1dd28b3c64f0dd9182e3059166a58b1f243dc52498b664922961c6d70ee94b06177907305f14aee95d92c325823d12961c2b3057e34fa960c2b91a954aee76d92bb1da54afe15982c11ecd4af615d8f96a5770ad469652b982b6068a95bc049256b1a0411852b38096429a347c68f0d1a16aa4f0c5af0b6616c44f052aba5563a82958c67d05da08c2957c629081d06b60c881aca55b002415552ab9cee0dac71352a985ba06ca0f5c5d303d54a9e19682f8a54b0a8432c52a3839a18540f24cf199e232540948d84a4ab4954249528f82d24a3a0c5c195226106160c5800b03094a863488244a53f002405150618b66418294ec797075d00163ed8004a537011407452998182008a94bc08d00454a563cf87a68fe703043f952938da2131a948c75b236542d635e90b4a51f0e8c0d6528d81760aaa92ac041214d46f621685fea11b03fc27d50698c0618ba583c31d01f604ca582c72522152c0e25384f2960317fc1f08aff8d8e031c1554afd83a2465a577c67d1503011411846af8d521abc32c4a1f8d6e19623f4c7e90fca10d249ac6d11445223e3ed87ce911b19ec22743af960a1e4c1d7447b83aa04340fb43af875e2c0c49a817d160e100423d8aff0da2045c74e447b960a1e4c58383af160624d450f8615160a1bbc29e8b010b8e46e457e817b02ea059c30b8515111a223c3ad90691502066c0e0847b2206495223dc06b0336115c23d86a110f202249478022926b2c143c991bd075e2c14581908d0c2e171c2bd8401126a42145774935960a2c0c8de908d143e2c1c2008aff0c2e41c449a80ef022e48ce06786d11ae146f6582879316062c1430b83af0b8e15ec8a4867f088e4234118840115dd46ae23585aa95df2bbc882cdbd1c4e0dbc742508d875e2c1458186170b8e1cfc8a44b03960a1e4c8468aff16060ebc58285c7160e4414540819b143e46ac8de8167251a2bbc91985b115fa027c0e0528da3560ebc0cd8b030c162c142e39293038244840ea809f126a07dc57e80cf0a5604342189055160146f61d78b050b8e06f2882cb07211a2bfc5818a1f220a2bbc39286d1237948ce392860b22514416581908d160e4a3450f91ab160a0ebc0bc9105160248cc57e844d15fe2c1c21886d1022e3ab2919c5c70a82027c22f84952466126a882ca1f038e2bfc250860b0ab24412946d08d15fe2c0c1d78a1f235606e404c809f012a24d40778afd089a033c2188d1aa20b1d6c2ef508d960a1e4c58291b915fa0ebc58185b1160e44149468a8103364a449498aef0e4a423450f5293875e2c142e3888d111e05cc0bc8a1f004646ac04481c0a5230ebc0cd8b0523722bf42e386190c6e14f458084570a2a4a3e0ea81f701ea13ea946cb05075e171c30c86370a7a2c048ab893501fa46e457e84570a2a13ea882cb03075e2c142e39105160a46e457e83af0b8e186431b853d1602115c2d88559251706542c65289a05e03a2943c4ab09e54a160ce80a4a507014c0025281816e03a28f6c45f0a152c165828a1f0c1247b43168afca4ff448484f51ed875e47b42e087990e6e287c87986b1013e1d5c2d49056a4fb02240ce925ea4f71d2438d5279808e113293bc5a9037949d62fd84f0a4e719fc228527181fa07b2903c6030b5e481a937c109004549b6228867b09e149ae9228790a4d31d9c1f78790a4cf02640dc52658c0618b2882d1051501498e31e863f0ded49863568658a4bf17340df525d8d06429a92dc5a9038149660cd81c0a3db2c1481d8b02a06f074481b51df8e920d622a9c45f0aa5443624a842f0ad526b602d8286875f47b43c991ed221a18648dc8afd24b22c0c4d685b9075e24d40388a1f23be06ac0c889aca4b326b42ac91ed23722bf42dc86190b8a18dc29e8b0124af115c92641e1819e078292ac42f2285443658383af126a287c57f80ef221947b650f89ad160a0ebc49a853923d9494e2fc8790a4a310c4305856aa49f011c227524d83221632925c6fb1d794926306816d248f1c9489452458bf213ca921c0410145490635886ad089d48fe02b80a2a47b028c91dc013030148e68ce85fe8adb1c742b65237863a1c3a23ec69b08f948d6020803b09dd078630981e10bb6130a919c6af214d48c602180e8a45f0f6c2ff522d83ae07fa915c03d014548a600c8180a44f00ec2765225818241d2911c58b08f14886365870ca33f1c748cf521f88be143290ec191074606c290dc4ab09d9485e020844ca3a319e437550e5895217fa1d7d21b15fe485c87283af0a52146457e8b010b8602748e8521ba42e48662e29156a42f2c1487283af0a66148c57e8b01242702742e491d18d624742903c4310ad5439687292070a8a2c042a58aff0a9a) (ReplayFast.packedGroup 6 0x50b4747542f8d020b849cd542d9b86069c65c540f850e503c147542b86c637daa14c31d1201509e2c885fea84b190432786e8a847118c24d54218cfa08c2a0fc0bb01d949be082926ea83b1b2c17a541b8d0208baa0cc4670a25505e2c98068935b0a3c4d680a2a82b18f412245538932154c24b54138cf64acaa08c45f095d503e02d8244a81b0a4c1dd540b8c0a4462a04d1dd0375501e2e1854122254ea619393a8a52f170c2a0845f0926126c0209296a80b086c1425403855a18fc11854018856157c2d553ff8daa1c329fec0db01c2008a9fdc34f27f13e8e2c7859d03753db66aa856719fd3d1e7a382c3056a3db27a3cfa3057a3d1a9fcc19902c94fde2c7859d037949de2ca92769f233e447cd85671bcd4fd624d8495010319d4853407f90a62154011400180fe000404053f387260e2c38b835e90eb21d443b8022a43f150c90f53f18b86150431b53ef8a8a18dc2c985970a1a17ec0fb52c78c224b1a9f6c61323194a3e0c8928ea7d706540f752518b624942168c6bd05a14d562919354a6c7067c0fb52bd86e64d8a389c2b32579156e2ad8712894b109c25247a7884e1e9a1dbc67f076d41f602c907ca66f02ec99b530d807e4c3210ac0c1054d080610082148fdb00cc3f653bd83362b1a974c5bb27794ade1c492b6959705bc56545118a22143c23392e8a173128430890b8a7d3075c31487670c4217fa9f3c1d703ed4f960cd81c1224245a2565c60315954f8e04c86b2a7bf16ec30b91429fd710b4328842b0c9615149ef4fa5885210b430c854b09d53cee7f58fa504a23cea9f0c1b50b554f7e37b850a9ba3372c70283631ba14f5637b8512998309f411647eb99824f543f58ecb04be333a96bd2d720ad4cb69968f62a7bb0f542ff53dba7b23d6c1608f42a7b30acc15d8f88a6774cec17853d79a92359415b8d3ca7ab330466c8edf049a3c629e9c27f27394f462df857aa79f05b40b4885485a30b4437653cd84360cb414753cb9fc63c241b18fc4a7933ef47ee83631e054f1e7ee83951e654f164638431119d4f0e1f6821b071912be08284af0a194f060b5856aa77f183489452098a6248229dec6170af54eee06680cf15090ede2bb8450876b0edc2ee83b4a4c31a9c93046bf8d161afc32c53b9864a4ede369870ca76b027c358828ea767071c8cb53b188a213aa9d3cc3b274e30c2229c0470cf6114a9d7c007001204629d6c24505154eae107820d07c54aa605d92a8a7530c3c43c53a78566307a9d2c00d01e14dfe2d0859126fd4c860229320a74718fc116539fa73e2f829d0c0bb054d4e7e5f582b317cd44be8978756a73b19dc9cdc04504594e663c3879891172efc60f82bf18751f3e3d487ce9113222c4449168a72319dc9c8537fa6fe1d5a9c8c28118bf00fc1164ba784f64e425cecba718362e741338c5e986f01ec3d887cc9827191c3764b9789424d025cacc37172a304c1318b96972b09a412e8b94986f30dc60d825f17394e5e34a823e9847018411e4ba7974e09bc1318c22974f2e9c1328b94a72b016c120539380b608f29c8c05b271f1a44120538d85ae0f8a9c5c05300f54e261968422a70f11b42a74a078c4e281a9c2c5b516b94e0e3038afca70319b43888726a6ff18949bec77f0f314de69bc8bf6a6f7180c57e537987ee0fcc9bbc6250f314dd631f82ae822b046c08a53738c4e18a49b8c05702314dbe39c8798a6db1b7c32c4f398d863ce29b5c5390c6941a62d7906895cf12e457353698c4e1bea9b3c69521354d96060806102314d8e1b78f04a0fb06d495c40d5806610d483e80d4a6c31af416890d6a6bf122c842535d80f61f6c3d9535b8b8e455a9acc71706b54bee01d813725f54d5e1b783651dad3bae9ab836f06ca3baa9abcef506d23ed25bbc52d16ed4d5628c851f16f52dde291853316ed4d4e35b86e8a6a301640da932ea69f16fc30f8737228540762188529203948e63109238a69b123c33a804108a1182e2d8860aa69716d428e862ea693057405f8022a68f16d497953458b6a18d29a1c9cf0af227429a0c52309ee1614317533f8b82023c0bd81baa67b352c76d82c51f2d4cee15482af01760be299cc0410cea123c2274ebd9d7a39c43818eb8a66f0b5402280f09e4b08d47925335855e0bba988c61f0c42429a664c00d003603a2660ccc104c209541368cbe99833304133824f199133069888cc0a6673d9477f82b31f294cc665b8e45049a38ba997c03d014d4cb677e82b91ad94cae1c9815f06bd4c6e995931b1a7e0aec696531b857a4c6a995cd711e020ae47b353298272051c2865327801200640c15325800e004c0c15323803a003c07853218cfa08b298fc0cf02694c76340822aa6370b147695319808a08a26eac36d1ba94c5e8179230a62b02540448022a6270aec6e1531184b63b02987c2351c794c3613e8228a61718245654fb780320622776d02f25c603a26fcd1430311372e7db8df91dda0dcc6e54df986e20dbc6fc4fb79f6e37c41ba8ee6a61319f41155307808606220f4c61301a6079a0efc1df0ba607a2982c5390a5a23f2981c04b00454c06302852d0c5d4bfe087810d00454bf602392fb816e03aa97cc71d0af14bde05d80eaa5eb01242c04b31809201342bd4af78c7e1be2578caf70da61b445784af796621b5457b52f38c0e18ba977d14325de))) (q (q (ReplayFast.packedGroup 6 0x66c89081f702a6074c8b454b783a252daad3c38928b556960298027023a01eaad1d2c1009250e411782f50c7e568606082aea67b00240894d2da67a34b28bdc5c122f5567e36282ac9e9f0a4c7a7559d874208d41a18f1cab370a4c1a18f4ea9ab46dc8fa816729a9566611a8306ab2f4f443a3405b80b609cc05355959db23bcc12a8ec2ab273884712826b1c5d37366e6836d1df14cf6ac9933d057e35c2ac9c2c50582352a696cf011a5a4cf2ac8d59104c2097474655919cda0994731558f9c6a36c42b38e2aab1b1b1415445178a76145a910d04f01ea0cac910558b8c0a14bc319451b8942146cac4c0ff09f1561e0ae8180ab0b15742b08746a80f066c9059582a7df1ac404f94068baf042c9f785e50bd214342d381f68b1716342eb81f089fb07bc0f6858b0bb613f2ac1c19b03f9560611a8f36aaff002c00483c505a60ab4327835c8fe3199c25f87f0aafb009c32e84bf2af711d421a557985ae5082abbc35706b2004c3248244a88f511c7315575823654ac29b8b5eaae7484c19b93a91cdd447e88f81d327c945860779160a32b07448ca8634aa1b07bc0f685872a1955c63038632aadf181ca8e51838e7616fc8c152cd8a324b32a90c5af2a4150ee268943aa6c7074c9b1544b8d8e512a776c55d1dd91fc601987f0a32f181c8cb488981322222ab6c4a90d9155ae39b8578aad31ac424c556786fe1c5c3a352218262032c91055658d2a1a5aa37c0c128dd558e9a6804108a219fc3ab53458a6a4d12ab0c6a52abf1184249555d8a4618caaadc6810e8d55661cf8412aaaf0bd4a1c82ee9a5b0b0c69655558cee554e0248230aaa31af4375554f8cf21d1aa4bd2b5292e08c2aa6c7690ed64984831954b8e961d5aaa4c42d085213caaa3c75b0ee9367e232920099ef33dc0948d9eaa8b158c2b0835aaa870e9c2095541820207baa9fc06b23c154f61d49180a833129ca0c553ba09e2c9aa9cc10115bd54262999508aa6f17243ab553380de54ca0f5c5b7031e07ac31855358b7e4532a99c3a9036154c62db9170a823150ca08541f808a507aa97c21b07152cce2918b32aa5b12ac06451bd8abe46f2292c9530a4a2d6aa95c5330a72254aa94c4f309de129c2aa451d8a6a14744ab552792ba43dc4ac55258dce1e42929c4ef09e215dc92955238f821f8aa90c6030ad1547e2b1856106bd54763ae951b8da61dd28b9c62722e55466223857aaa2f0c7407d8304aa2b169403455138fbe1fdaa88c31d24114886253853b244213c2a87c4a70a7647b28a0c65920c64502a86c5d30c5d542e28f83170e1d54262918b5a981716740ce8c0aaa0f11942d55505809612525cbc605172d496e2ca925aaa0706640b981baa97b1b9c07283f729795406006801f030153fe81780f0a9fb027419794cca9f745242c085bd210953e6299852d16b153de33d90a6a9eb0aec72954f3805619a410b54f180920622a77c51502a153b69fe814a876f012c1db54eb86461052a74c2c51cdd539e2999344a9cb14cc31a54e38b261432a70c68308a1537e2bd9205229110ce21987a2a9bb188407286e72929536e08c86ff020236329fdc17327f553660a581550a860462027c5cb02f6013aa6bd1232291431e30f855d0ece1e0c1e390c72285535638e90daa9a70fdc74a54d181ea413aa67c20f041a0f72a66c549291945d63a19174a997059c8db54c9a5aa42faa5ad4b522d5531e06581e6a98b06548c054c38cf619e48a154c18a3e1c3aa5fc043030552f610d832f05f152eea26930ea3c714fc8f154b98c8e1baaa5bc19503e152d62d393f4a9671af41ef54b18ca61baaa57c6cb27ae0af41618f42a95b152421d84eca957015c01154a9a06e2912a53c02b042d4fee0ec93faa94b052419e526da4da13b2a51c099065e07041478285033a4a82a50c09502f206e2a4fc54b0ddd527630980d303c94e8e02280bb05aa4e8c155549b81064ff40a854998c86008aa4bc4450b015256253853f09e1524e3318218a92303340f2546f80c20442221c4c128de1dc2027c44323ba4b8c598804ea31b18548c6548f887616f48628087092952360728154a91714f431b54898a9a1bbaa43c5c70c6d521605b81548a0b14142d545d98c221762a41d45d0931507e16a941ea90319ec225547f88be150c9fa5059813e4162a3ec611258551ee36384b2a8f3170c22f85410929431621590c4a8ef0a7c17a5475867639ba92ac54108be170c92a94068f6f1edc3d654738d360a2aa38c6d5098d44ae754912b1d6151be217871d27bd51b62a286eea8d710341f054698a32040496654678b1247baa32c1550a0e052aa31c0452835518612284650d2a144aa1ac63d286903ce14280f3051d4f56325842b0ca210b49ea545f816e015c088545d809a4972a2dc049045d0ef61a083e2840f081410383bca8b30124a10545784360e4a995d32b0719515631f86410ed9514e0af835ca8a3191432986eca89f26b4046828ea263063c898544d847a08fc032905ca897031c15751678c82459aa24d0770bfd1326104820d05dd131626285cf0991511e20f8e86a88b0f3c17852a784364a9a6cec31d1b3947e624491f8a8874dd4117544184364f0ca1fc3cf05dd50f628185fea87719ec35d86e8a87319f411754378d7a1ba2a1ac6470dd150ce35e82ae88c7118c0468498a863) (ReplayFast.packedGroup 6 0x814057842500aa01f43d5879b02b2422c73f5671857a36d472b8e5b1ca238dc23a957d034e0154b37c7db0f6601f23d6c247056233e4b258d211a363234afd82710cce347c6868d1508ea01540d3807d0f5a1f7cb36c6d5086947de8fb8d16acd7397c15d8ebeacd32f9415d8c04accf3ab415d8e56a6274c4c6da56658ace3ab2b31ce5b05763adaa7ad4f51d3933062b287288fdb36d47278e510ace331c3f64cb999720af465347cf807e3302336c7cf0cd9597e72982b91c4d597632787468cb70ac485783830cb619f4b2e4a5bacbe296ab30d66101a2034c478566191fa03344bf565f81a2207ab2ec2b12bf6009c0248229048e09c4b2d82bd1d6e3ab4b2b8e470d0e015435187f70ff21f7c3d8843501a201eab2dce5d1cb6395c71b957d08ea1a1c87c565988421002b2bceb708ea3ab28fbce9d057a394a3c7c2b51ca519ae15881168adf5954b2982b11c9a39942b7878f022d15be68882b91c4219f473282b10cd61e2c2b7864f0de119ae158867d215e36dcb2b942106ee3984731866b214e47dc842466b9ce636dc73485810cd5595e73992f5009a39a42b3881f019a034452d456fa15e0e14b2787472b2e15bc598466b8ace19ac663881f01a242c2b2ac2b101dd594e158964d01de592ab28c71906b9593e1c292b4ac9b593416182bd1c99593672e82b51cdd592e6888d21056e343ab24c099208d49fe0cd927eac8f41e42bf56458c1218ca447c88f0401590e71c8e21049a32a297ac04d25e95906733963f88423a52b1ed20f0b5558ee1998099029558e622b852109f530ce3018607166d30b661a8c33072a30b2642c70319094b0e30a92c2ac6f172424a522f8662108a1ecc3d9245d58d62df9142ac671cfca9a563182ce077ab0cc6b12c3158be2fe81f6ac5b45e48a4562b8c3e17faa89c7392a2558a62e6911e837f02540df562781f607b28bdc73f22f54f962e693e487bb0f741f081d926b158963af95fcac471a3c35955cb83364484ae59168ac430fdc3c852478c1a16c4923561f8b8a18da8e3c5c9238d58760688d20a95b0664893548fac3617ec2f485491e3e52b490d815d2b0e0374a479178ac3717ec2f48549087e038c276526b8c421b9c93556198b92126ab0bc5070df557be0cd95eeab4f1a04ad344858b5612140e0557b8cc255eab0ac6710dd1584e04f9056ac230c54acc560f833205cc893560d86c63f4200ac0150036044ab05c56106b9030e0618112ac13344408e8ca8a9731f6c3d9807881ab11d406a54a7833a470a767c2bd1d9d50f631e94b88cdb19b4a534c0b8332302a0f9c1f32879581e1fe8e64ac0b03d4a03468d8d1a1a3c24196038b7e1142b00c67b09b2045c2a7888d0896012c3bf90daa57f402c8078f018e024042769c13903ed1c4e76992bf0e263d12769cedb1e020adc7695215833607049f2813d242957fe0ea81f6a38b03bc310902e9d8b098c12b8ec49fbf37ec8e28fdeabf709fc56255138c421b9c934548b8cb2418c399835124f5197e014865f08ea159c21b90f9aa261a8a4b6c2df261925660cd93e6928f1854aa349178c32522a47fc6152a35207e88a8959103e251c48b88fe925318249d94917a77a24a481f891692d718f4348894f8e8e1d5a49ec3a12989207e88a89592bfe207cafd896c903f253cab7893d128e23fc40f891692c356cc0fe4947a22a25643cb896b22a6245a410c75f06860ee240fc821103e251a410d15f129d207e88a8959129e0734afd896d0c2a1d74410881f0f2e25ac8cc892903360eec3ba862d224e0a44365896102ce05cc0bc808b03ce008c06590f9083e57c2affc79712d557f60e6940cabf744543ca8958abf31d74a0650458eba4112afbc41d08423e0a1c8d1f502ce0d0438e8390abeb086c9308286abe7439432c55f185ea0e0c17955ef8b8e4d26ac1934903f157b614882f2811706740459056abd70eb420954df820236828eed1dd29bd57a606f80e700451fa621287e8abcf36f475083731d09428633590a0abcb19d422855e3897211cc21a55e185621bb2850c5672186428439647a18ace1e8486155df828e03ba5fccbfb17f216aa14ec6b50539577634882428f531ea439442438486090403285aaa417482c20652e59ce24b946c64fbf99f21cac6894f0581d202e40fb4ee9802200240524df39be6373c782836d1dd137ce7df8df306d638327dfc37506d23efaaedc01100120282aecc15902e1575e3368375006a085aaeac24b042d4bf697e92fb092906b61d381acaba704049f555d18b964314011808b0929573e02b92deab9b066c0e093e52b9704fcae4c1d303ed571e6dd913f1ce9175e2a285d6ab8b067408381f6a437026c2e5861d08763c7c2a4804f092a05d486280dd24354a160de928503711e96175939c8db30aec36c472b82b2159c38881710f4a1caaa91c1712a4610e22a9d5c50aa6155a1c0c381205557162e485c50aad570e0098019022556f600495bca3df14648f755c182ba0772adfc6030c0a182452d55bd8182555aaddc20904160a12adcc2f10f22412c3b282aeab6f184c30a8b86ab6b425411786770931564e04d81b8a207440c86d5591ab22564aad9c5cd269307040de8057007a4d22a4cc209293208baad8c03f2b5f19dc11755ada4ce02648578284ab57158c2ae8188a81317040bd9408ab53)) (q (ReplayFast.packedGroup 6 0x430a3d4c0290056387c36582b120f2395c33387a91cb619dcafd939d045a47dc6878049070a12fc6da8e5f0f4a42c23d4c02b1c3e0ac43d4804904520e0c72947a9869a329c0158e1f056241e472b8475005a199c01486cb1b6a1ea48fb8d0f2afa1e9498e87c51cbd1f6630e92f48f8b36d46538e510372069c1b989ba8f4b0e1472f85670f491ea683c8e570cce0114a1782291cbe159c8618e530f4b0ddc7278cc71ca100a61a68ca70056387c36582b12c9a3934b2580451ca600a43d290790452396c72b838308ea09b46da8e510372069c4d24029856200ac70f8e4d1ca600a485784918cee1f2a21bc02d08ea10dcabd8565096a062400c90ee80530ac40158e1f0d965934b2580451ca6593c72f8665069a329c6da80290922395c84294e109ca1594a4b836106ee393c72881590e22069c0b887a90f8912460148247056200ac70f86cb2c9a592c0228e532c9e397c332856709221f6c3d98e51034e331c93c8e4f08ea0ddc72d867715011f2e3818e5a892300a4158802b1c3e1b2cb26964b008a394cb278e5f0cca430c85884750dae396c33b82311ca20d841bb81a70e56393a1a6c02b1c3e1b2c158803f2722396c32e834d2c9a3934b258e53092209cc71b82ff1b061e8609b928089230ac401f964f1cbe5934b2593911cb641e41148e5706c20ddc1c18e4f1b6a394438880370ace331c3d090b108e212d472c81452ca50d360158e1f05624e4472d865d007e1b2c98687cf04fa1a043418e5f1cae00d48fb8d0f06ee0e0c3f6403582861f62015c2c1057639341628d0f0056329c0a1803b0d960ac401a80392cce03bc07484db1cb20d343809662869b0a0c2478ee8806b00d41b082110f5a0b0415d8e4d058a343c0158ca7028600ec33482b101d20d3472d82831dd212443f287cd2baa2e9c71b478d88420ff21a6c6cb29ea00d415d834d1b6a0e1cb3583791c9e0d8410887ad0cd2099410b87cb10061b4c9c0434d806a0d8410887ad057600ac65382c51a1e0b0472686690d9653d41588167069a1f343f2878d2cc62f9c23682bb0056329c33486cb0daa1c0421a8e590916599a5f3c14300762f9c65c80a31cab00440744cb984ee38dc0a1803b01d202e405b83951c9e39541df841b21c207dc2024be7828600ec3eccee901d11e3633482bb058239341628d0f0056329c10887ad006a0d841a687cd0fca050c01d86cb05061e3424885cd2509124615d802b194e19a410886cb08da123c2488cb91cb212e421a478d80760ac405495db08da123c0768cb9079312d421a434d842e57541328e37174e396a0dac77d0f1a4a2201ac2110f5a1b2c33482bb058239341628d0f0056329c01a81b5028600ec5f3966929ea0ac407780e9069a1394817877b2cb10d3615d82c51a1e0ac41608e4d0056329c0a180ef007603a425586cb29ea13ac3109658836b4c4c0a1803b17ce59a4a7a8211056206d4b3580ef01d212d426d84df003240bc65c85672162331c72783c92ca106d60a1803b17ce59a4a7a82b101de03a426f902f0efa100420d8e54806b0b0415d8e4d058a343c0158ca7028600ec15880e92502006405c8189030206d40fb82bb058a343c0158ca700760ac41608e4d02861b2ca7a80e92cd22f9c077861d205e39541e1967680570aec1628d0f0582393433486cb04220ac4015834d19721eb413190e7006a36d4021935d1cb2578c23987e50fb21f3407780e9042e00642558371031213ac2ba8e5ea6bb010c0a380ef01d212d426f8019031206042b285c10872450c3f287cd26b2085c1b18e4ea1cf08443d682630d960d3465c802b05760b1468782c11c9a19a4a7a82b106c253cc3e687e52bc639640a390e7086a55ec2368e5b26ba36d41bc8e4f2cae09e41ca8e36acaf108419f535da162397c339837b1c9e0e5471b910f84f2443a873c2b120ff12d407747d9823604e40a38d831cb2014c9ae95e2869b1b2c15d967120fe0d3498981a71ca11f1e0a3833a869b0ac436594f505820aec1628d0f2ce241fc023802b00d639343349675042e1f1c3e58803069a397c1c39672869b1f640d2965706f2393c38890e70aca060c00c815702ba056c074834d1da60ecc72a967788361012b2bc1a5030a06042b2815f1c9e439e3888728a0ff0aec1628d0f008e00ac03582c11c9a19a436582b12cae36d48739675042e1f343d8907f00ed59d61b096732cd60dc47285673808e15dc1db8189030a066482b565785760b1468782c11c9a19a4b2b83610069595e023802b0562595c10b567184c63942b2bc7cd0f6241fc03b90e78236011c077928109b6360c0928e58a0ff014c6c18e47816e439a01ac2110f5a098c1b794f30f9a1ec43f2816700d606e40d3803505760b1468782c11c9a19a436582b11c8e59acb2b9667008e41fc93cc07d0002014c08d92811b0541fe15d82c51a1e1b2c15886690582393401a836f034e098ca7987cb0f9a1f94b3596572cce011c4cf87b11006059c236907f09b6396423b8e5b04f2579471b90db00aa270429a8076a0ff0aec1628d0f0cd226f493c86d720fd595eaf190b11cb212d4aef4e478f5a069c1b7816700d606e436594f50da61e0c4e14cb9acce38aa3d6ce25057639423d5c2b1263a4adc34092b51502091c012804d007e1eb4b268cb92bf609c4b388e5d1b863ab4b2b94311c8e) (q (ReplayFast.packedGroup 6 0x1f46548c8d27a632da03ec2b1272200fc7368d1f1d1a593c4b681431d760e0c1bb8dc101da39f2028c02b194600ac01a8e2f056200a424882b71c420af468582830286595a01ac491085e00a415e82b700560ac4028846d08ea11c401a85071c42342c651807d008603a49408ee91afe0c0413b450780924adc1c185071a2232a4735814501de03a426f80110032028c0c481b72285141e1c192b7009225b46468cb500fa0d3607780e909be0064030c189030200de2e09142806b014423a846d00520af415b802b006a36c464c8cf91b6e09f401f8143069900d60158029006a0144248847108ea0af468582b1056e388403e87ca806b014423884750922199c2178029057a0adc36582b1006a1eac01b856700c234446548e6b1cc605141b99653096a42c43f188030da61cb2030c96d191a01f403084378b0218740774061826a207a01bce7312da32f201ac05108ea11b42488029057a0adc1588385006e39cc65e80351a4500de028847508da00a415e82b7056200dc6568e631a2a00d613e803f006900de2b3849106ee0d8401b805108e211d4236866700520af40308437191a3474689827d0292331c0548439034a1b5c7df4437808a01f40768cab04fa0d3605280a9033a449a076c567006e199c1588cc720fe10e203ec143028e32d2030c567006e014423884750cce00a415e82b70d9634446548e6b1cc205146639653096a10e2028c49100520af415b802b056201840288e211a22011484e964f06c20e0c73987271b6d01460308491005201f415e82b101da011484e942f045a0d841c183770c7a595c14a869b0cce10bc2128205028604e40a38497037210dc1808507048201441a68cad1d1636ec73a802d2bc60564002434d869a371c65e81a704de26921a6c727193236e4388834c8a0f36cc3938e4a886f363c3938d7c81db346420d833680fb018434d8491085e00a415e802b0562342c03e8e2908360cd40a181470f5a328c716849704de2b9a03ec4b5005200ac158849100c20af4685807d1afe03b408d8143194600b4029957b0fb61ecc03d826f1c4903b6158849100c2595a03ec1392cad018601482bd00560ac40308025005a01f413b80ed1a16328c0a19281060235fa076c07d04ee0af415b827d06021f1203ec2bd056e388465482730f420c0471c4061892200a415e82b700560ac407686390d0e01847108d111c720114139964f1cc632a4739834d06c20dcc1b38a811b6e01f4730406181da1a1c31c849100520af401582b104ee01841388e3d1a1a0114b278e4b069a0d841b98367150236cc71d807d8c8240aa030c02b00520adc15e849101da0184343827700a602c431c82470cce08141588d0b0f5a01f421a95e3079312d4aef8e2c80fb10943ee87db0f361ecc0ab807d034a069c6d8804303020d841c3834d1c69018634383c9086e342c6bf8e1d1c6604e403092df0a0e1c0471644378d0e0ac41388d0d0f5236021e4c6870c720ac47108d111b0a1e8471c8209008a02dc03087c52c9e398c739834d06c20dcc1b38a811b6e3984321815f004503b612384910cce00a415e82b700560ac432d80ed1c4234443d080450f8a593c739865f0d4636dc3fb8383086d03b632d87a5048e199c01482bd05621fb41388d0d1b021a8c02280b702721fdc07687df07911fb6015865b092200a415e82b11a1635fc09c87ca8cb7091c3338029057a00ac15883010cb61fdc3fc87df0f6210d425a87ed04ee014c03d811b17ce09c40778d0a97cf03bc68647ed848e00a415b802b1c4238e42b7827302364e2c654465b848e196a3e5c421067509de13b8ca504e2328a13bc27704fa38723d0c2b11c4234446c2803f0f411e96123849100520af415b802b05620c043d287c50e021f2c13e8d0b1c52050c20d833a8f97361473896171cd51f161588ca31952323464a87a9808a391a3d2c65b0fee1f7c36a957a8cb7199c35144918cce00a415b802b0d960ac471391f71cca0114248824704fa09fc1388caf1d3638fc01684750d0e0c046c480b7027203b425a90f92af51246365802b1c4e47dc0228029056e39941588229273a50bc74d84911b7a3a841b082b10cb61c9e01b86d32141124615b8e65285e3a841588045273a3a6c114836106fa39dc248865b88da11d401a8cae89231c4415b8e6505620d346578143067e107c74a434d8cce00b4b3687e310061b4c39340299ca20d3472b8667005211b40158e1f0d960ac424887a51cbe394c32d82290456012401f86771b6a329c96b8e5b06e609bc0d3899e8f4b0ac43d586810cb608b402291f68923394c123834d1cae199c014846d0056387c36582b10cb612443d595fb12da09c472f8e5b194e38dc343965b0d46197c68787f71b6a011421b44918056387c1a68e570cce00a4236865b0d960ac4b268e4d2c961244540465b8f4a0e0c01b8db4869b39440158e1f056241e41a68e3704e209d43e58e4c869b00ac70f804d05621a0c11883951c9e0ddc72940298056387c15880290f5209c471b8e51069a395c341865b215e394a32dc04d05621a0c118865b08a254d4842465b86fe0e54727434d805200ac70f87a904fe396c1388e370d0e0d3432e82470d96394c6538475005a10bc15887a50f56397c3e280490cb61a8c68787f7086f1f7c21b47a587060e146da8e5f0f4a) (ReplayFast.packedGroup 6 0x250431b8619162a28ac077919080531e5c3d4877d005240fc01483af2372288c3e090710a9a186c51581170da23accab9851914491f0648491b914460ebc29884fd144a150419d87e2805300a41d787c5121246e451187930656482451540298f8a46e43ee8029123a075c3c987c080531f743e291b90052066c54287ab0f262a32014c3af0052584c9d4402981de0ebcb0990f300520cfc9dd81d72c0d1f763e287ed123a066c0fb80f50fb91fb689b83ae8f8b1f2c3e247e3865639aa3eec3af063646e449c92cd12760c1c11a93ef10f11f2e0cd916a8f8b41c430d91b9150a2a343d589f68f8324cc49c92c712811eb60cd840703f113f607e84fc8f534a745108793161e1ea449b832b08221df42e387ab161218643d647ab8da2251a3d4ca210f262c3c30a877d26b61e94584477d8f2e0ebc3be87ab126e0cac3d48b090c3217143d6c6370f4314f43d047ab8efa1ea490c8b088f531df43cb83af0f262c3c36887a90f562a0c2eb8b0b0a320c6c38647ab8efa26bc89c81c714411ea63be8793161e1b4425a81170f2e0ebc49b832b28e91e6e067879a8efb1e5c1d7877d0f52186c9f8907111ea0cac3d047a9a37226c44ba8613136e1e9636895468f431bec19d8e708f370cec688477d8f2e1df23c6c5b327811df6aa183ae80530cfc9d48d10800b00a4002472d8b7221ea03ec07d242e06e2395cb3125691c9e1058209050d1b5e307917c8ccb046c8b0465f838e589a1f2c563259d070e0e183e48cb73cbc761836b1e3905c6306817087031c5c1c046399c8a099470e456f846a0e84792841b1e45141e1c2931c89cb13947c28f2704923bc2272c4e51dba094476444e58496097478b4491832254f221bccd51996092466143c9875a36ea1bdc03d24790d3604d916b011606e40cc9302866b00b4abd4283802e00840d1940084f30ea4787427780e203fc2908132836b3ca41308f0e82e316c489441599d8a33320abc54909e103b67888d9b06023d12058c2351e6101f6025844c800b001450d4051832254ca01ac23f184608f4325800720bd00a60b48028805703f4099402982d62bca002c16d02d2289a001c04721a500060158029057a000468580031c560adc7108e27056200147168035027235fc21083011c3a01443808e2e80a309e419b4035805600a415e80011a16000c7158047056e38847138be117be0ac407780e909ca40bc01a877b0f1900d61e18e288003000c01482bd056e0ac401a80011cd2346c74480511d52051c03e83771cf210841ca8e4104e20cd203ece8905620114b278eaf028e01f46df837317fe2ff44b68cb30372069c36a86d3137a270c26f877b251101f6022964f07060d32028c2b1056e39a415e8d1b27a61c047554001806a00a415e82b705621a0c0269079215e08c4b27837700a234447318e731b6e39843328711000239ac3808e6d04ea0e5471c4001809a0ac4341823106c241e412384db210a49749af856f08da1594654811b0e52069c00087b11009014602682b10d0608c41bb9079057a09c4028807d000a345468983951a1901f67458e7b072a390a028c2b120f209c413f8683009a08c41bb87011cfa3a341ca8e44806b000c01482b70d960ac48fb8e971cca41e413f8e9b000a1c0474c4005828e136c077400380a201ac01a849100520af415b802b056201f47108d0b0f5a38bc0028db10372069c0018e1d04f2437c6bf80b11c5a051cb2b40b180a600b433384732bc60494a5c4003800636c40d382bd1a160adc710802d0cce10bc02a8257016238b4239966f2bc502c66d881a717c22f7c1588147072a388c0588e352b1e10dc1b989be816319cc0778717099e137cacb877d036a17fc00583c720f5000e6d882bd1a160adc710802d0cce1094158800306f619cc711815901621f74af18e2d028e03bc25a843508da443c07640b1816235fc86f80ed872a3872001c2bd1a160adc710842f0562563c0ab842f2b1e0d846d881a7057a342c15b8e21005a0ac43f187db0f821ecc0b8800301da0a0c21b40ed81da1b4c4f840ed87de0a4c4e44005806a00ac03e8e2f00520af468582b71c42014424882b101da0de41c38e3506c20ac415b8e21057a342c0218e471afe014c0028e230e2209dcb2b82790602387213bc043005a199c08d81471c5a11ccaf187e30fb6200c3d98079034a33040c140ed8086391c6bf8053000a2f840168667085e03b40d281890aca17040ab87db0f6609dc30f91430efa3bb4141c11b028e01e42398e2c84ef100420d8e2882af00b433395e3079210e2058c2050162014c3cd4005805a199c21282050032055c0748139028e35fc71680b100a60014af140ed808600b42128205030a45440c08565096a00640ab843901d21f6c09c8d7f01624a0a03ec051006a124401482bd056e0ac403e8e6d1a3e3a3407690af0706190484e82711c8a40ac1ca8e7c81db0ac4022964f1d763a34016806b085e37040dc81a706e6159c0768e7d06ee26fc2c08421210103b62b3866701d901f6028802d0922199c01482bd056e1b2c1588677215e09dcb258d1519f257ec0d38361070a0ddc6918d130ace3efc0ac807c84ef0ac433b90af005a199c022939d1502593c13f836106ee398c6db8e731cc2069c2b380ed82b21cac03ec6d72a45014601a849100520af415b82b100a2))))) (q (q (q (ReplayFast.packedGroup 6 0x3286128825904ae3362402c751036b06d4402959504a2096476f41b5994206d412e82651e3132867618ec104d63b2a402c249049e2012470c63f2cb9236e7e48e1306ca3fc2465cce519420d9466e48ab9d6612fc75448879a0634241b38d0091032b445049153133d21de1b488ca90db527c30c91b9276120ee201810b25b120e62e6925890630624011819d213d207606681308af7450c1c4857a90270df41bf8580901f187c4194313901e1e5c1898d83101e20ec40e886b226e204a40ec6510c861e4c43b86150f4a21b47d28ccd1a1907b60e381ec901f347c1898873103a194400e864b002e536a37fc0011cdd10460c891628627104418991370dfd0c661d383188dff32ac40b8d7f2a86203a208c31308221e5c65588b11afe20bc40d800f0042007400b884b10a2233c0c1816b1af9104668f88d31a3e32ac45b840303ae0c4c00e8017022607ea189cd1f1956194432580170626104445b88d3277a100c41b86ff048a560444383331fc6108c1d183e7115510462e2915719562074328864b0dea238428c84110f2e22c2208c7930c8619442e291570dd210442a6879720461b4446b4411a42222fc46d84030da24062189cd1f1956207418984111061209e30887a488231e4c2089543104e184c3d2883888231044a0380f5259920c668f86510c96005c37f82452a8620dc49c8d85110d0c4e41888b72a8620dc49c8959110e03d41899598906317148ab95431062105c4404d85874a08d47964d83aba620726bfc19b003a005c6bf4d818b9212626bfc11327cd35f6089881d01fe35f2695c6a12315347e40e862b11665572687c61d27a13436214842d0a9618642764cf99cea0da47124ccd81ca1baa663c7430301330697492b727bd32f60388cbd0b9222fa65ec429085601ac0389569117d32e639f8578996f378c6ec82fb1ba52bf657e8dcb06ce0dac6e64cab8c96194437f83b30caa0084325801706be09147488e81072a3922583cda31b4e0e546ca4b059e6e0e547f148cb86de39d2459c8cb10ba185430788b29197181c46548e788ae4232470c797118d22069ad89391101237e3068b0491bb1c748fa48cb8c12180c44148b3885223bc9a788e6910710a40078021003a005c03f934f10c12146214800f00424ba49ef873f030120ce3b38caa903b2144419881d2a86232a3bec5bf0ef921464288883196d229e28a8b069107229c46f86250b8e066ca008429110623743a693de9107229c46f85c703361e4c470860d10a206f40b38883227a22ca441c19b103a232c00e801727ce044c49c84171105229e4288609114e40ec46e48a7903a232c214934f11c243fcaac871d0f8a229a659c73f0f8932ae31481d72379329e1f992a68f8b17043e24afd9b9637441b283691df1236614095b090df53d4713481d903a21bc4288cab116632cc46e860f0f2e2bf446f481d91b22074659879711be14e465348d999662374428860f0f2e237c8a988330c5a066c8b588d8996f40fc4374cb3885216fc659873f10a24f7c2bf88df02fa454c4194cb3996e22cc655ccab19664ef44374cb7914e457c4284cab8f2e32ac46f4cb3a07e2142655c83322a62142653c8dd20d2237a2f0c5e10bc61a3a652c0e301260552651cd2b1a7a0aec6b24c9985be141a64ac61f22853236024838304512ffe82b85cb23512f9e340956696630b4c1bb83c528052c7616587ce963701241164b1788ae116494a4b15823e3232587c0b725d64b7a585c189000e4cf2579c17d22dd28ae0b48dba936f1074ad14891a5ba08ba414ceeb1c011d1e43c8747112220a401a930f07521e5c3ca89b50052181c3169581135e1bec085914f0bf607ea448c879046a107420f83171e224e5c7cc482990f21d1c24888288e8f2a343b7819b224218a42e688910c7a1924325864d0e96447c9f2909f0ac61d1c449c68f0ead22460cd85cd03824e4c8b59127151a4ef443c889127221acc3218645223e26da448c19b0b9a07049c9808f151a21e44488229145522460cd916b0b9a224488f865111261bdc11a86a11e7d22463cb88909457066c89385cd277a26de3cb819b22d626dc44d8ae7112526de0cd916b1122573490a89b709ca042c515893b145128ae303862d1455224644b889115cf181c3164a8d8f2a00a2515c523161526deae692152b51269614292a1051d251e1998422928318848b9493b95f6457c57a4939833659220d6c029035a1e541d749378a5a40c20d6c803005228a449b8a1d127225d42db87e3207606b4a728a1b144e059c6998a20927324dc208819b1082210c20381fd2362042c99f8a251266289a49bd54312ea256407a810b144a148c27d84f90b0a173c31749338a4641a244ec1f70bf6453a43dc49b092e10fc862480584963e1a401c79300511fb637d8eb48f430024118477d8e7e15fa014c7a1136e00a43be8b1c8fc706441a19124890b12143ab47a1945600a458e87a112821f763048a6c8f8b05f42bf47a1945600a458e860900522c7444e903b0c6218cc58d85b5161e486c2968b148f3705f4b19477da2a628aa014c02912821df494e4029a53a00a42e29157162a14a408b846d25962c5c2a286ef1d662c6c218912b0e0610523beca2b0236171401485370efa0cac20887a112820ebc1958b1501de1e6a3e0c5a52c311ea639f90da8efb) (ReplayFast.packedGroup 6 0x199c8ac90dd2209199e3338e479d0a39dc1b1836706ca3a8471395a71b79363e20f963e9aa3579ca0d91049907192485d4c5b8ece2b6631095248ccf2b64af3907b0016199a56cc04928a619041174ad3896e2b645694c27811e06e2609c3510e3529de30e963494eb152437384ee94e31b9c310952892c3066c4b091d8896f304c53d8a7113ea0734303875d0c6645c42c185b50b5e46dc95185df14ea29e40b384b71e3e29da610c4af1425304e81f903714152b6650c915f15b1302604c83332b5a0a1433b828c9617570c5854c038a621b442634be3800e0ccc11089a497a317ec2f480e30a7e042c276804102992eae08581509753129c8cd4ba3813a47825c9c6072a35072e98a81b8839334bc7708f4905723542036c1df03c606a401381cb039201bc03691068227066c9f393e90956044c02b92589723397c5684b8f830a36141c64b1185562bfc15481db0bfd0f7e1ef9448943f5934b2547c999460af41628ed08f6f1b8427947b58f6a1edc7bf83631dc91ede1b883671dad1ed67c68ed906d63dca337cf791f0a0d9c7d446698b36416c8aa45d18c2a1742333c37f283510d63338033086912ee06081128063010471640058b563c5c25d85ab027a0014018804b0382391a018c55d028204f409c85f30bc613c401882e30f8641e413f849a8063178c09c81410be613c49b08be5096a04f408d866921be19bc01880af18062f7c15c8ebb0cc6099c814466f806202bc5c98b8f174a0ae406b87b90f92524c1b08375173e37345d54669827a2e4401885e3027205042f984f126c22f9405784b5023630243da8e2d08da2f8c02a8141023630045ef866f049a19a23dac03126c22f9405784b5001a287c5f1805518022f7c3378c03049a11dc334c0d70f6e363a002c4bb0b56050409c813d0cd200340028c01097a30147268a1f181108662968984800b16ac25d855d28ba001410c866f97be0ae41628be526c2301210cc21917ea302416692248cd315749fa8e2c8433046c09e855d28ba2f940a08bf5162202bc5c88bdf180a009c33480d70f721ed43de87c90fa21fec10c829d0cde0d841d990e2962302bc2ae945d29ee5204726800d004a11b486f8a1f01ae1ee43d78be31752309c02a824d00f500162ae945d028217dc2f98333066200149b094f70cf62f9400380092132142c08c81f908361d1c584c2b9183900161988333028204f42ae945d17462c240028b9096131574a2e8c05058a2f7a002c33106661574a2e85e3028218dc09e85f3162621e4291853316222c24285947f09364d9c025912717a21d4421089b1072600125d1cba31842320c162887904c6316a25dc1410b5612ec6004b7b8c7a304a25dc5ab1e2e04e40a085f30bc613b409e84950c6e15745c88bfd08e612ec5bc903b16f53c5e09c8bae8e5f1cbc38d4f0f8c4213c21a9c3530e353be60008d211cba0ae47184ef38c3a45ca778c5bf0b553b7e33b827f0d65347631084ec915722ac68e44c78bb6131a76ec1cd23193b566d3945325553b2e940800725bd3b2606595ec9d87001c91d4ec181ca13c275dd2c501ad3abeaf284f2833f067c9774eab82de05a44ea4e91801248a2745d5c523953a068dc8a469cfb1a343594e7b82da293273cc6750ce6450a734c60922ed397e1a18ad6837745a40dd4e5b82da261272cc69308d51dce3ab88d91b4d1d6630a87590bce078c8cf87729b97158cb054bd197a209345e94c7f9b9631fc6414e578f164742640cbdd1912159c6404e4f8be615742f1945d0f861224278455f841a15842af86bd0cfa196235bc287036a21e233cc6b70cf21dfc3754031806200bc5e84e4d8aba16642c794f72902010424d4dcb8976372a725c46d0d6539262cd8756870b15842ae8681070a425a723c55d0ac6060a722c55d0ac653c2720c6810ead38ee23680a8943f1a2c2b0855f0ce2287a71bc59b0b1e1d5a719c0432b5537363c58dcc9c5b17cc2ae85e324da113205bc03b0abe158c05b94aa9c572f640d38b9e9c3f163ca134e1d85620adc69f90af19f9384e7cb8d4b057a3d12706d4af27ae0ad47ad4d43a95e3e22697cd2f057e0b0c15a8ed49a5f349469782b31a85349615b82c11a49309615f82c31849374e158833a9ba30dc4b064c7f897e31fa6e6c6792b09372e25e8c809b83005c00e81109b7f369c1df8afc9b6b172c04f91129b6736cc298852d12c536ce4af853916f5142631385990a1217fa6d3cfdf257a373c1b88e0c9b472d842188b729b37004c00c81109b2b0f5c9ee4d8f804e04ac03d4d898f321d443c84d8582be060a6a6cf6d1a992076192881c9b0702dcade4ca58a92329236cc36b270119be33486d8807319bc01c42d785ae42d2598c377166135fe09b945e80b700fc02d437786ee55fa6bec6092b6d347e9ea83129a1b3fac1894d0985c24f4a16dc2db29653406176932099cb031ca3d4ce18c3a460a66cc61f24a53356003944e88730e0c0248180807300e421c4ccfa55e091403290a484f709ec9ca45dd819e18449f681df0bba059c8814ccd83364cfc8d84cab80764a0221bcef304b63b0a12ec2c10586342a129d64304a2097470e425184a6094421b4ca18c3a546212ec25d1c79095612a8ca1209209ac1348cce994309546658f0f04da3ca212acca11956094c12a8ce09957328466a825b1f0d)) (q (ReplayFast.packedGroup 6 0x1f7440f80e522422be404d854902f205cc8d7814c8827279418789b708262d3c8cc8a88882718247e68b4f2c8a104c1d29559076618ac5588b33168e40dc44284b69667039428a86210dce53747878b330bf21ce4b104ab1ac8a14cc5584b4fa3322aaa558d03715612d1e8cc8abe936f279418789b713652ae63298022936f26dc520c7dd103d26de3ca8a411272073430489b6948346647fb49b7936e290254ac4e51d5526de41c9109007a24e43af81cd07660cc407289b7152a1dd41dd86cb052257c254ac8e911d658a24dbc18925a626dc9b14a419bd61d1a4efc09b27c526ce18789b322a62e124d9c60913be454c3af95fd13660fcc3ca89f1208a442c1a0871d29960e3a4efd15322be26fa187c9e513be0c3c5208a95149a2ae440f85cf8a72173cab88a688b9f14e431086330b9e56249a28a612442295255cca95149a0c6c55c8a0112b224e407a959914292ae60ca954129ce105c5308a5524262852550c69b0a922ffa54ad3bd1402214c42a818b103e1e5453486070c5a295404d854922d62ffc2d386b12c6e28541a68235062e03749018306861f0c3c30489e5207e2a8431985390a66148c40f8b4722b62d3a53cc6090c5a41ec5a3430f93be279480c8929061d1bfe1f88c5a861f47ac37f860907de412453c830f1f9a24e4544d4eb15110c3e1f7904921e60cdc1878e6494f3182446688cf155658a47e646ff8dfe47aa442c52324262ae237fc6ff1fc241fa37fd07f110a1bfc49c8a9515120c3c1cfc39f08311bfe19b90f3061e1bfc54a840d073e3e0a37fc19b207a39941e087870dfd22161f88c5b0ea23f8431086e70b9a182407294dd2a921bec81488851272557455c4885910a0eac7ee488594f22214ae692bea0ff2aac304862d16ba41ee3e58fcca0af039437282f29c8319dc72050498e72316a814cb330c6540664f2901913bd406e0f287750196507280cc795277a24a47fbcabf0eb618243168ab111fe2a2431985390a46207c55c809b01ca0cc4a32950e9fe30eb46fd49979252265a7f5c0dd231d3f8e26d82f8970b44544ea4b7996f259144c14b798a72148c40f883b13d5277e5bc89df170a54c45344b85a2a6277e5bc89e5130627c4304903f132e29b440f957129ce148c4ef915b13d52e062018e9496f327943ca8b7917022e145269135064e0c8c1958a15144e52f440f4b85a2a62e064e489d529d6544c4d94b798f2a2de45c08a352bd629325c0c79522a62de64ea9559137d2d960e8882093cb279440f8b65170a56fc53649e596ca2e14adf862d0c6244643198b790b5a279428a852301362e040dc947f08be54127f0d137103d2d9688a8b649fbf38bc74e4b658f2e2d927e6ca6d103d3f2614983b49997403477f82c51add093e1278cca9f870be417794c3286d3efe8f98d2c99cb33946ca4fb7a74234b27d4c3f326753c760bd8c268bab13dc2ea924c88871d6c30886d10942110a695c5b900ea34aa061c29f20c9018e03185990bfe1424061488f911e00e2755d2bb05de21e273dceab1cf625ea6d2cf5506023692671c2bd19c537566ea8f1c9f4b0e7c1d189a29f434b542538f749c2f37947c6836d1ee5328e7fb8fcd06ca385a3e4c7c91eb6328c15c8ef49f370c4c31391bc9f0f3c949834f859f360acc7b54f798aba4b8ca7f4f5d9eba3bf235bc1c90d6d3dde6119393029535ee6bd836d1ab13dd6003801101e13db63b383e29ecf17942f480c89ebb3d8c1598f929e9b389c7a5ce53056639927a4c42b085a142c1894f438ece5632782c0bb1e090ab605d82ac9e834ab41164f3f80364e9279bcf9b1aea0ad47b54e139f02379c1b28f74987730ec61882b5177d34fe7098d3f1e6e0ad46b84f379ece34fe16182b71a7d3c9600c800b01e13c1601d80f09db30bfc7864ed186e638d200fc55d2c550036006801f031139767688e5c836f06dcad593e09daf004c00381889cbb3b5c76c4e218086011457e421384260c7c76c4e0d8b821caa697cf292b8113162948431098932ae0008d11195639ba688c0011cb932ae1598e3084bb32ac12e8e31057e3482655ce2129d23442153c03b19563c120e4cd2f039108561538215018a07da6f5c75f28191cae30f91f10e5632522c0c61f0b0137861618f409bb337646ed8f5d06da3d326eccdd91bc20d947a94dd986e60d9c6ec4d459bae0b0c67e4d079e9635141618f7099ff33fc15a82bd1bd533fe67f82b71a0d1e8615482a70c7e1e821bbcf2506ee08c26a1ce0d1a853b3e7e18fe106ce406a69cc16303b907260e48d279a4e0b147674d279a4e0aec69c4ed1a7b63b42775c00b02c64342768ced1056e3bd2414c2c11dd650ac4144f2f858235641b18d649b9337247978de506d23dca797c36f06c6378a6e4ced926ae3722796c019001603a2794c0091f6d3c9e05d90ee982b0d9c60a4c35858630d2792c63f0c82476c1564f178cee42ba36ccf171f0519b633686d89e331a045404f179f420d9c7bb4ee5807e08a2770cfb506d63fea76bd3d91e853aee6f28e01056e376a750c30b025e048c67b4e8d9d6e3ab42388eb29cef1bd475e4e2f884239ba31cce2f0c7238f2717ce771d1a092c7174e77849e09647124e5f8c32521a726c17d0371391e37d926324a935467238e4d1aa2579c00593589c9b391c81583810c82516c8ac46679c8e) (q (ReplayFast.packedGroup 6 0x5fc65051a98c2a58c488141bb833644840dd519f85f638fa429c3bb10a61dd28cdd3df08521bbc30b855d0b8a18946708917099600542ff90e51126418a8cbc32f29d9465685f9160a32314dc964518fa91e1cc28b7c09d235939f62418e7ca0df173439f817d0f3632cc0dc927722dd1b26364956d0bca479c8a4455182f63282031c01506261bbc30b855d0aa23384872806320dd460e4289182a31b1194836406380c60f0c74f51839e3e5404398c5c50a8e10ec2bc87310ea2557c8b05029a0522d5a8bec5bf0e7e58b28bbd08505e545be99c8756a2c31574670861d20c657ca872c74b22aa418c87247598aba176c24f87590bfd45668b9876b20c64554a834ccd880e33328a3c9cb22be2702407c5e9038a535a1a8c80f07de1cfc0eb855d0c521d9c1a8861f269e42ac82551398aba530c8484ab98336448431481d70ece438cae285ff157212ca1a8c76703ae0fbc9d586290c3e075c2ae8ac3269e012c39b85bf06a249a4446908f2986455432c86a50ead44ae011817527f144960cd8af2a223143418950d5a3e243525a3c6d1168d237646e8578a21f1b7c99a51078a92558287cd08f0dd543ce2cb81f6a1cf2ffc31b456d8ada0e3285ac0d312cd1e761628d1688bb066c314847b166a42d401141978f3a1e7c0cb845d0b19438e0858958a1c325248af8950a1bf02444d250678d26419a869c19d01060702868cab524a22aca1a8c7670e920d4439750c38c42451a85dc167221142d660194a6a14b57fc01150a18a4e1c322b6c56d0715427629e9200a12f449c48b8b0aa10314f437d507fa2aa1d5a83dc06b2c31412681f892aa07b101c8d85029a2be2ce23e0d0d9013a1f0280cc54d1d693fde07a81ec9fc3171c52a4fcd8dca4db20dfc179037d3e3e38e90609e9f18647a2c53d23993b2697082849c0f03fcb0844cf899e137c2ff4deb802606648d54d2b8b66266262dc0ff0a4e0c1c099870f046601aca394c038bee07da5ffc5e903ed2e361f88336971305242774b79896e2bb21dac303072a0ed25aac10b23c52d4e350870e88330eb420c4b4f8a3e34aa5a3c52d0e192cde368870a966b11ec0878022872341141c891b69393128428c8613039a1d7c4e44b33820e01a258cc6cb23692afe2a68b5c94d30fb4a9745ad895a1b2211bc7950b5a29a411b8abd904e27922d6c7950b591ffe2e5809b28fd16b62d687ff277a08dc4f28613157a1e9455f4abd925216b43ff8797277a40fc55e4aeb8436329c97b82f094f306740e049f1a90a054a475c6d5005123a60bc8c268b5b16b44f887ff0f2e29e45a945ad8b5a27c411b87ff13ca207c067910902ce073430981e68b5b1e543ff89f1046e279496388eb11d2457c59b911f0b5a171c9808b8c93e31e5411b89e50c2627c43d28b5493e308dc4f286130ebe27c44f78abe93e308dc4f2879713e1295610d94a293e346643af8613171a27be368877493d7146475a49c9a8ce177a4cbc03f05dd1ffe3cb8a550f2a08dc4e487ff132e27bc4f889e50c2627ac40f8a15819e300c9f649eb93ca20ec5cb89ea932f265c0c289c90ffe454c2018b3502d22854703499793921ffc4cb8b7922a6265e4e483e70ffe100c11b89e513de2e342488aeb128e544440f47ff9632265c3ff4b19a2a61ffe3ff89ee9393272452aca67130616dc5338237260227924e4ca551632272252acb190f2a29544f84b19a2a61e545a98b8d14ab08dc513d2c713c9238e0699470861f03fcb1c42378f2e12d4187823716a6299c4718795277a2af40e38b8d032a1d6c32f881f11fe07c458c80f502020cc40728b890a7e0542471c4b5061e27bc533823716a6238c0c28b3502d236f450ac3eb07d22e3458c8a018c2a26de3ad951a91c708dc25a830f16a6238c20183e71367363c21148e58d2a57d2471c4b5061e27bc53387ffa2762af2344c38f05ea059ca6342378f2e08dc25a830f14ce1a2458c83f322be2cd2344c795096a0c3c3448a668d3f1a7c74a42378f2e08da34fc41f1cc91a265c6875d11fd08de25a830f046e299cb128b18846f1e5c11b44a58a6e48da11bc4b5061e299c0e688e511c612d43af915f166a1e545c68615208a47d43ba83bb06820d2c38e86cf0d9a0e341c787290436059c3ff8aeb03ce18ec05782370d3e1a242c4845b094a177a42ac31d1f1d173e0e89626861f279418784130b9d214e3658ec88b9f26cc4db898310a629342e7881f1272105c50a4853936626dc4c18a0110a621541d99109107258a449c8a35227e28549c9959c9403207c29c89b3136e260c0cd8a010f2a29a2500c607268e18bc52a85852c26423450a8a6129a258424dbc5b71366550c5269035103e1e5453486072a3a18bc51385150a4603941988bab14c126ce50081d11562207c4d98a4d232e4654534852329d626da558d36b0b0e44424d9c79513652a2604d94cc936f2984a6e8a2693674e0c5344885ac4a0eba209c413136e26cc18789e5110a2a247f083b30c56066c20382151d2a1e643c389391d4a00048794a8983360ecc46688cf075e1f7440f8a89042a0c44558962916512ac614983b306c20d0c1fc8f4f1e8a3d8c1ab81412b91221618789b7082626cc4f288852ab218241d98fe10c561e64a6e840729a640a2544c5330a462d748ad8b6a910b233c466819b0c12457c594862d16ba) (ReplayFast.packedGroup 6 0x7341dd849105222b44196901a90e32bd445483e9083a20dc56888711642446c38e81cd21c246dc9f68759165d21c6196888e906f0ea4743475982ce05aca9a82368787018c0368797078600a4560883720510f0e031806d0f2e0f0c545915f07462a8c1f48e8487870f0c49d840307463a1a1e1c759106e43841e1833102d206941d18dfb1f023a447618fdd23f61bf479182fb1ea90f0e870833107861074438888fa3c221ce8d88007043a437a438d2d306ae05a40d283a310e210e40c08043007a05540a59617279521c696983571bca37c418b8b90906f100c1f483a31fa9203e374933a8eb31d644078d8f07460c747c0480fa49205a44078247074618540d28dbb083a4b4c50a843903023894025888f1d11203e0b483a3288e571c1948b908eb30fa45c045d587d2100c917437ba4461cb2036c06300da1e62184c51f035101b688a806d155e18543ad830913de2a9a184d115151e0c244919249155621a44358625034a203c55288dd291e460c54d4309a22a18542e28a15154e46e448b8aa506f62aa2036c5c5222a01b45968615061225148ab87a516490c2688a8b2d0c2a0c2450a8b24861344545968309165205ac8dc8191222a1cb45914309a22a227c45086250baa23741848b1e8bab064488a8615164617540b3872c8bab1d6c881406d80da44542ea8b730b664a3a1bdc45706f5175692481a5030a05a42e291150baa207c2eb915716d6279437d851925962afc70845d5a49218542ea8a1513c9175692491150baa46e45ae45d5832205a4396406d80da171488a819f0baa25742eb915729122dbc5b492cb16c117560b491150baa2da406781de8bab075c0c8911511aa069442886250e621cb45b0437b8a6e13dc2ed899c80db1d6c30a8617222a01b41bd85d520e227bc4aa45d5a22a203c4a98b590bae2d6c221c519088506a62dc81a886f718940d29115293e457c4a681d72306203c4a941a988ae1752036c6150c2e05a42e28625222a0dec50a88c1118a457c1d18b3d03ae203c5ac875916c6150422f806d035241ec56e480f8b724a3a1bdc37b07f60e8c742437b834a171431281d72306245c0eb86170b8a189488a837b16b61d66293875909ee1614947437b82d201c408d81a50df637141bd8cba8613075c398406380c61e540318793101e44541d783091559130e89e8b428613066c88a88d311a22cac8af8b4303ae0fc426193e701ea0c241488f6d106a2b8c49c9047224e2c2c01e815f166920d618b959886130c241828235063a2b8c49c895a898744540eb87670c52234c2ae861f15864d3c39b801f02ea05ec21786ff093e2ae45b3895b0c26033c29884c2901f44543ca89d680c7445403183af101e26d454593bd1275203e03185dda22a4a721e1c8b522be22a20cfd115168a457c596406380c617740cf91472052203c54b83c31641203e3ad861522be2a8c45a88b7033643fc3ba871d0e4a08dc884883902ea05ec9f290e10da22d2c2bc8b49061e14dc5a8923708f61a84011808915ad067e2ee806307d2067c9de8871152e2b0443986150eb643fc3ba871d0e4a1b2c11b86d1156a54d42a88175101e24ac19880e528ee20c2407c579156615442e6887310e20c7429b830f0e1e2aec34d86a10c4e1d5c53d874b0e92496c0449194833f20dc4f989c1106a266430a875b0c52100c0eb8c6521fe1dd438e8725046e16fc3688fff13ce1bec931861d033e45622eec0630f310f0ea65910880c7018c3cb91150786177454d915f151d17762e383fb080e560c8ec85e90c6e585c7ff43c3a22a27148af89b883e7107c7c040638f2e189488a806313222abc54785c70c2a1d6c948877521fe2aac365871d0c2e46a440780cb0eb21b44553935b0af23d144918aa523222aa2031d1150bba171c4ac80f500c6175c8ab83c303e62c9c9668b2487872dbc9668b6883e7175c4ac90fd0eb618542e3915701ea4454948877521fe1b2c38e81f313ca4b345b541f38b8e455c312855d0c2e1bbc01b948919ca050409d917680c7171c88a8063165a251430a8a15164a46e448b8b23061e2c9a031c1d712b2066c88a806312ba18543ad92910eea43fc40f86d10e3a466c4aa406392b2066c07a85c7222a018c0f98b7302de077c067909716d107ce88a86150eb64a443ba86d113ca46e448b8b5d2c722daa031c19b12b243f40eb86250aba185c3779617063a3a7c73883c3067a07ccb0980628bbb44544ec89b90c2a1d6c948877513aa177447c92190da227422eec75b2352032c30b86150eea1b2c87f871d222a17744e893431e8a479e18789d2a3c7033c56e51e18626042c68f4aef85620acc15a8e2715de345a85ac0cd21693bb6077861d1dd9223644682f89e4f00d4798476180123c9a14dc76105360eea8a6d14d2109476e217878ca397526c0a94f27895649b2693cfcd09dd349695283e08a233d2428847b78c421eda53ac0e514e933c66938c1385863492605c2d91e4d10d625f8434962f1da4609472f8e921cba3c6c60f0f19293611b8a4c8aa317042a84427884e2c5a332c4b50cc925ae324896a8d1b18f4346486d8a9621b21a6c42906992c562d18c0a83e7189c0f94035841600d2091ccf12c12048c58a51bda18a126a8dacf1f070e15e2660d1f1198111063a2844127bd14860388521026946be1a791fca357)))) (q (q (ReplayFast.packedGroup 6 0x33141368efe84bf098412f8cea889f11b422750118d863f76167928c84f71a2c13d4f2580ae3c92174c14705d203ba7c3c4892109257e29c895e9f0318f41204f678cfa0b8c3e74f25827e02924afc52d12bd3b2e0a4855681ab197425f80d492bf14cc4af4e898cf6493a728c31b062e2b8a708ca4914964b2c523433f85620cfa705c0ff1495380e3f18a3697074d545be85291705259e2948966922b03ec08089149bf743c42ff40fd921e03f45254dbd9b7a2dd26f8cb91075d24d649a88030daa297a49ac6d3126936dea2590b291d736dc4758b869b8b29ac3688a5c9b7b1b445b34db78da61b445894969858636da069c0cd01a625a200ac5c7002a245c18940158b8e57bcac189170029352e320864f0dd53496362876c9a474454309861516d1342e2eb924a9983026c2a694b4985b4f7c21d842f16c214dc1bd4853839a185442981e68fd3175c90c8b6f16d212842ef42cd8bca4b54937802327fa472c1668f66894716cc0b58559039a493422b845b0bbe079c3c684a300661fa25c0c5d7222a27944e48b6a86f701c42dc837a945744549638aa680c7018c0cf8871a22a21c2089c2b120961e44acf871280c733040318113087228ac0cf4b2f80023a72515c1a5030a187c158934f0e6e16fc8f88a2a96530afc713479d9d3a1e74713419f80c6044c21c819f165230b24d6c03b13592ca621c811302d22ca40d28b2e965333045948063022610e40cf81a50562342c08b91511d3a345c3698b809a170ac467095531c4e363c73282b30582394caa88e9c9983044c0b484391b792e060698b8696930aac0004b298226018c21c8799033f1e5c0cf911516512cbe0c28dbc94574bc4955419f8f2e06940cf818502d24454597921914552cbe1588b91165d28ae0b48a2b019a077a515d11512ba4a4440f419f8f2e2d24515819e96934454596d03f170128ae0b481a505624454515949f0bae2e4408b86fb202128ae0eb82b1198216ec30b855d0c4a2cb467090f914563a449188b489457373c7058ca105820b1415d8de71a0a12346ee4439a22a10e451588718f2a21c2515c063087228ac616ca01167128ae1588797080120dea6190f88873044c1d18113034a10e40c28a2a8873044c1d18063022620dc0b481a51b760ac4a2384390016057c73a8c2d1c4a0b04159836b1d1e394474986bd1cad30b615891f1256a516453b8e8f22a22ede1618d148873511c6dd84390302389402182bf1a2920de0318113176e44540b483a322762ab40d29115056210043c4878707f2075c3148767185a06145eb8e010bfe1b545b384a7106d30b6158840107f2075c31487670b7e007c57f82b107f210043b387830f0e187c2ae82b10e56450c00187c8976f0ac43c98400957f3b9411480490371252698e90d504511996158879507fd0c365008aec83d30ac44a4411382261e540f48113157e0c343328af5a07e2b02332d3bd20510c36500806283d32afc089806314021e544f94113957e018c88a89d71656044c5b38665061a2ab457a911516e205bc0e381e895eb44545b3893b16ea44545b381c71586059c0f4430da22a2cac49c8ae322be2d0c186895892771d6c961466580c62afc88a811316ce034c158895b01de345c20087870daa1992089cabf222a044c81f8aac898714fc25394c922e5044e6858abf222a2cac4eb8063033624ec089893915c6457c5a193e7061b03d41869598822744545958b7112b603340b7860f0c420ac41928113098618a43b3833b1872352c98b8de6822717340cd862107f21dec5db81d727ce0efc19d80f5060e08cc6169173022524ee55f911513ae066c6858b2b11a623442a8893b22422b0c0ba802322be57140eb8b4292772afc88a89d70aa2018c15885c11a161cac0cd8d23222a256c06682b1064a2bd4158833b1275348e3148eed250258ba685c799157f1e5c55f49e98da61b544f44c6586c6351a55fd03f157d2d466858d231df20dac1e28d12965b0ac488a8c64965328045964b0b82be4c1a55fc06316521e4c5a89115157e2a3c557929115552afe15884010b8a4454585935b1a1a045c5c88d2501a62afc6b84d25a22a2da4592929113c92c2e1588401222a2c2c632c0ef13de045c6b88b918da61b545b44b0b8b8a245c5854b518f2644545a88b8194022aba5a8c2b10802330430b819b28121bbc5a8935b1272448408b80f1066e34b25a8c2b108022c2c29e811701de2d2619d8d2c96170ac42008b49019a2c2c0cfca01033d2c2e4ac8ecb16152d2688a8a0112b92cbe08b8e0a965344543c98b21940227624f7d11513dd2c2e37d8d7295eb0cec6a54abf9e7e3c947c381ba93df03340698954933b3c0c6b982b91ed1252669692bb2986420a49dc2b107f21e1c5db83c10391231606e909f033206747f548b79a3e465a031d03f00c522d650a8b3c915313f450a89d3122e2742447c16f24a101b658a81c080c701b43ca806d222a018c438c793165520de37d8e0280c74454031806d0f2605a41d781a5106e06145b88dbd0c1e0fc4261483780c601b43c99115155a44541d7861f034a44548af8b430ece075c1f885bf0e6e412c978938d25550f0e038806f15b501b6031806d0f2e0f0c41b8a9690ab418c6924837967221c457a888f245e252441b832d10a920de41b8ad0911f1d6c30a84031642) (ReplayFast.packedGroup 6 0x289e8db8c2c83531e4c88a81a88cdb46945b983a90722086c57041a98b8a06a428a85310c6e186459e866d13c906a62e281a910d72d1430a8a15167a46e448b9222835306a43368a2716e519b669191a2835317148dc8917234a2d740d48b6a889318ac0318ce313b2476491285470a7a479a208c0e7089103f63cb9115082203f4173c79314a103f688a8797082227ec48780fd226225ea07ed1150f2e1044173876f01fa0fea208c66d05cf1e5c88a82e7121e27ec3c985c524762942173c797222a0b9c43582e70f2e44543c985c5155e071c27e8b6f122e1042173c79705ce44545c0913b12452e0630a879705ce44545c08a150b8a2a9c8dc8917154a01c437d8cba970344ec17348a9838e2a6a435c79312b90b9e3c98797222a0b9c5c089d885cf1e5c88a86150b8a3464454875b24b617140dc83870eae07040ce81792a0639346c383fd05ca0b9c81f886b10d22a6c51580230c3246e42558eae9a331e5c88a85c50c2a3464454c991115223e268cc5c5037207040b38383031a1d6c68c8d8787da23fc1d74d1987fa1d6c4299189153532c67338d19025232c2656ccad1a2a04746c348378aba20da89cc625231d3a0607a93ea86f344543cb916323f625ec1bc8a2f0f2617141fd8a51249229343778e8122ae1514524844314953a064bd8a2f0f2629449248a4d0c2e1714312923d13f6075c7408a4b122e292489c91d49d031bbc28a844303523a04524523d921e171491dc4fd1496245c8cb51fba22a1e5c1bc91630f260fec52880fd8b8e209c524935b2372245c4878a47149658e407a80fd12b227ea8b1c3790cdb18ac21c4411a7da2da21bcd11508221e5c3c98a5106f219b47f28df1955e48642eb8b6916de128428c8df1168a1fa42c4c58909ed37c690c83ed1be247ea3f4d2191a4607343af87e89fcb44ec4ec466d8b8a4d6c5b481b924b641bc0bc83870eae2dcc66095e516c24b2c294843116de15147f24379882244543cb879314a20d844ae8b8113b2458c1f68b45234a2dcc3d4873f07060de47498cad1c4a39d4037866ca2c7257452883af019a06448b18cd196e658c43d44b818f261e5c88a8a5119c640fc55745cf94a2071c66844118f2e2e0490c85c50b9e2e0488a84112372245c8f3922108123a1a8f3cce311f2479c4e75229a07e248a912c61919c648844e28cf3163215644ea522187da459258cc75b0c2a07342ef92a31632551a208c5cf17024454208916594020eba208c6192c3e14542e28917237244541f6841112a606a44ab44118b8a245c8dc9223082245949105223967606a459f5221a9aa2d722e7cb812432173a055c0ab1475173e88a890f244225ec671879b13f6293430685cf07da26dc1d745cf8b9e28ea910d115121e46e48b28a4697032e0488a8797207e465a5c0cb81222a1e5c901921199c6482e41389d0a3b3185467189d1142a23e25c0d1150f2e47648cb8b812407209c5534b818ede2e041f683af0da647ee1f681171a152e062eb86150eb61eac4608b3d16c641141a595470d9e128c5c086ef291214540d48b58a3b31e5c88a919b23b20fb48e151d98ede0ebc08b80ef0da627bc6b251c38c2a46a450a8b3d032253548b18a26a3532554963894ca3371e5c8cbc8271491465621f9636a323045c077961ca307149c9dc500186863f12679d4d513893346a4883ae991718444f2412d824e04b4645412b825633ca648ccd11921338e2e3925899a3338c6684d918a5a2552174c4e105d111ce239900099931b746644d3382ee34ca662cd9905723642649ccc51925444609b95cea12f083482f920b212e101a803c16106ad40068038ce908ea4002669d19d0e361b725c1cb771705331666982b919893d9688a88d0885b10ac21691109dff1af477f87ee9ebf004494f4e2d80160d5a247c48f00821acc71693510d193cce60e8c39057e2ef277fc76716213bee79982fb1ed135ae6828d6b0ace35d2584cbe516122ef2664ccc9208203ba6b7ceff1ade0ae47b24d699df63d7c15c8d6899af597c68b426198464e5c1308f9884bf097c76d8cd704ce3e528bbced724f939560038e54a28f0ac415551438b525452881c0bb05aa4a6a87ec2e12535438623685569db301648e140ed9db203b2854c03f2835428e15880e8a01b01748414bd980aa2f62349caff0df61a5c9128692a00716fc2e487c29f03179c8544f238bce4912777ce7b13713b162f492749c5719dc8514db39c56315a349c6930a1933ae29b8db2849b4cac1ac4159849a0564791424d99d609347628eee99d733141258cde99cf001c7c0447388e6400c23b8ce688e711c42398cea9b4b36947915009a1c240327b1cf6320113f667ec8eff198a09bc7774fd99fb2098c1328cea9fb33f641338cdea1e308fc11e863d000e08b2870ceff05763d92778c55d1de13bf68048efd058a35b27b1cf6305763bf206ac235143102b6056811d01a9437e1ca8f10909b10c442650d58022002405350b39422283c9658a12a12f0a7c90750838c5258f20ffd20f03fd3b6676c8d9905f6364a76cc2fd1db11a561438695281d0f6e1ed871906bd26b64d6828ea0f712fc4e844b7896e286280dc045009a13ca63cd3c71f792f66013807a8a07189c2818d952b41029605280a90b9a529a136cc7918ce159c5ec42619ed20bf46d6425f84be)) (q (ReplayFast.packedGroup 6 0x2b0c73d42e78eb61d7c52242cd8aca44540b58eee854f074451d4277a22a2dba0d8d115155d06ae18e827681fb490c91340f980ba41b2059c60d191502ae3af83ba8057410c1434015a22a1e5c05582e70c5610e43c98797015600540158df0802b02ac00a87970f2627644ae80b3168a0fb41d780cd19a205ac0ef40b38f2e1e4c4ae89d901662dcc3d4873f02ce289a059c1cd0dae2762055c79701560e1c05587970a42466a055c62b08720b3405980ab005618543b7879701fa171490c83790946175c30b873f29121bbc8f481490c7a18fca618e791ced02ce05586150f2e02cc07c91c3235228541d48adc81f303f400a80b301521dbc3cb83fd00d618642a391b501f21fa456a8b410b66014207cc76f0cda064458c8583036102ce3b7879707fa086c05991a9072203e2059c7970ede0ff410d80b281ef16cc0b581aa816718642e291b9122e18dc28a8391244502ae3cb9221002a1e5c4e280ab24324b1c4e840ab8f2e23e407e806b0c2a28544e88619138a1d6c4168cf3208a27541a585592236551c58c87230d9a145429e854713a603dc4e7402ba22a1e4c00a879701fa02ac01582a7016628bc4bd9249149a0cec8cb897b109621240359139148e16e490e433b802a1e5c4bd9249149a03f4035890f114e1bba015c0ab0f2e03f41f6833b05ce465c03583af0da617148ab83af121e0c940159191149100ae30c89172c3e292c28a802a867702ac00a87971fca0b363cb9220815700543cb903f015625ea00ad115002a1e5c31582cd0ede10e417342cd859a4d6c00a87970166465c52842cd8f2600543cb862b054e0b3421c9196859b1e5c00a85c70c56245c8dc84391496291c187890e854f18ac0318a50816718ac0314015a22a00543cb80fd00d60b34059809901364d6c3c98ae516c22da43508529086216c423f40b38f2e005417380fd0166066c1c183ef07da4fec4ac88d711aa25741d782a70676442419280cd007a354c59a86fa870700543cb82e701660b34307879322122d140b3913c81671e5c166860f01660fbc1f6895d0b9e2aba166c79302fe2dca059c7970f262d1481b8aae802b1e5c0bf80151a1a4d6c05983ed059a4d6c3b78797070624d4213961f0c02551a213c0fd01321e5c9ad8383232e4ea43b78935022e05247374383a22a0ebc81f838281671e5cb07817f01664d6c68682cdac52209c46140b38f2e1dbc1fe80fd26b6026c90b808f0132343420480b3084e22d4b0f88c1059a105c41e48c1882e42ca45ac1490a8a42cc37d83271f3d109e5248a4d1c22291c21885450a52404a059c79701fa4d6c04d9115185a071c30a91150eb62af40ca85590bbe209c88d954703e223045ac86cd0166109a0bfc61722f5005600a83ed0f2e05fa27bd115075d05fe3b785c709ee03bc45a8935104e288c3ad947d02fd22d63b78117222a0ebc5c889ef1a4113de48b84f7222a243c1d79183149513de88a916481f3445430a88b4802b1e5c203801481ef115c07b84f70bb6081a00ac7970b8e03e400a8827118657bc88a88c691874454461469da22a2aaa07cc69d11ce28ac34e86192372245cb0f851501f1239e81b869d8d3a445454d47e9a22a253234ed115207e28ea07cd037032603e4219d1151245064e88a8aa481f344543f440f78b62156422b96392316163423c80f901ee1a740c984328fd3239c5544589a22a254a213c7230e3e15642d88427251505feaa3860d13c903f688a817f0f2e03f43c98a51070f48648cb41a99fd613ba0bfc79701fa445431587930b8a018c8ab817f07da0ebc08b8b911a162cb41d7417f81fa17148ab879303521e5c88a83870bae05fc5a28b6916de1fa425085190b1105fe07e879703521e4c1c391150b8a455c6918d0d0c56018c25186170f521cfca44817f23d2191481e44a38eb6175c3d58b3d11822d8c4f290450b6605ac1a591290e46128a1c3c7930b8a455c88a913b06f3480c55741a98f2e03f488a87930352338c90c921113b106a631580630f261e5c88a81a907da0ebc59091150f2e18ac031879301fa17148ab81b91c9a059c0bc8cc106f22da45b9925116c10de688a879706f10e0e49d8aa686f318ac9108062835303f42e291570f261e5c88a83fd0352482c4ec41a98b8a455c686862b00c61e4c88a81b924b60704726950308120e0c1c38179031a06743ab8cc103520b94197938f06f22b9485b958086f3445420485c522ae0de45c08c2d94562a6a5c0c1c71702053407a81f0970315140a086fb19de3c246d782632a7106a60dc817903523f849fe8023029603041799435226506a6322864d2b761aca07ed1150f2e06a407e879323362942435c3a3145d148648785c50c32587c8dc89170a2a291c4738a4a81fb06a488a879701fa338c4bd85c52372245c5238309149511264138954835344543cb81a90c56018c07e879308920fb44a6895d19c623e41bc83a90722086c4974449a2ca25720d4c62b00c61e4c3cb911503520fb41d780cd089203bc08b8b911a41112622491150f2e18ac03181a907da0ebc06685c50f260c9443591b9122e2d842908b6e90d744543cb862b00c648840d44449a22a1e5c3158063035203f46718793244227620d4c79701fa1e4c88a84490c56018c2e28793222a06a43d4873f02ce1bbc28a886b144f07345138d2303c5) (q (ReplayFast.packedGroup 6 0x84a1fac4c5046e16fc2ae837907fe267c1998e6506220fd24cfc629289a38fc3e08235133d26a64dd915f138d223618b8b46884f46144e84379a2a60de21dad08511190de64d4873906f2182488a83b50c5a16bc21389d493c7481c59e49cd8cea39f24d8d1e1103526be39c87630eca25b4930822320fd26ae304911513aa16bc1dac62f0a660ed24d4c37923d51ff611a8f1284c31ff413049a18e3a059c1c9452f863a14ba3d3c2c30f4d25b6055932a92d702ac9f94961802a3a724a3c0151d092036216880c9277046c67546658156199221cc0ab087107ce20e81f2926f02aca2b49038b92441a47acfa11ca9094618582508d3b08dc34e48e7a1ee3832460c0ab22e90e3e055838e872702ac1c9438d81560e321c5c0ab07150ffe05583fe880302ac20043f981560fe21fdc0ab07f522d62738e888e5f1d8c39748a78156373244dc0ab1c652266055896c912b02ac5fb48858c4e4562418c831030120ce4198ab8905b166c872480181562baa364c63f0d911cc631287308f830d846a847bf80323baa3b9c3610ee51ee6055946a8adb02ac2b6476b8ac637aa0dbc03d036d131e2e984c683871dac0e146698b4219a23d3ce1d18251d663a5896a8e8f005474a4667802a39922c1c3610ccd0946119825087ef2c5c9308756844b02ac112839300860bba1fac58300510de63ca837907ee00a41fa874722a60c7448147478c120c5c8a989a90c5a1d1c4f143f7a2a60fd41fb86090eb60c7431991710a661c1498285af11f61dc497c823687ef0fd4185837907ee0c5c20185830c1218b41dd89a1138e1d1e04e875887771d6c05581cd07764112388c0ab02ce05ac1c9869f8e7e08da344c33106661d1a1ddd0ff2a8e0eec1a0871d0d960a4434443f586f21c441fa802901561a7a388d1530e2103ce201821b065a03ca3acc6b1279903ce4d280f303411c46388860922e218cc31685af0a724c1447d8cb9046d1ca6611823d03430684916471186f2454c0558711080648bc4a387468e2302ac2c1869f866239922c1c58313550de6188837887ef02ac21143f5a2a60fbe3048a6d12050de634f80ab81560fbc00a837907ea293c1fb94eb14511c2e253853f25aa45cc0ea81d317a2008a1f7c01501560fd41bc83ef222a2d0c1fb888486f344541bc452f81fe0c121bcc0ab06f214bc87b903b149914be1bc80ab07ea14bc5248605126e25ea297c0ab07ea0de481d8a4d236a539c52344a380023a921bcc37901560fd41f784a321ee40ec5a044a381560fd41f783b886f302ac1fa8379094643dc2979199154e1a7436bc52d20d114be25180ab21ee12d42628412894702ac1bc83f522a611668cc899087e714e4317437987e60de405590f707fb40ec52043f381560fd41bc90f70f960f9e251915c86f302ac1fa83f7075e0fbc1bc83b9a2a627121bcd15306f10ed698083fc8723129c29f949525aa3faa1bcd62512f50b1e0cd960f21490a6e0cd93488533445446941e7966a413a05ac09117c502ae00a80b50156079c5ab83e70721079e0558015016a0e4400a80b5015629ac1f996250051074688a8aac815714841f983e7015602d400a81d103ce41bc11b860d07e6005414c951d14510a661f9801514020a4e81f8a8a83a30fcc1f380b5002a079c1f980ab016a00541498a0303a228a2149d625136a44ec54540ab802a1e6405583f307ce02d400a829303cf079c5214293a212059c89282370c1a0fcc00a951d236e28a2055c0ab016a0a4c00a9115149d0a4e00a80b501564454149922116850a4e05a80ab002a44544eb81cd222a00548db86d7104e059c5b8963316cd02ae1f380b5002a02ac521801507ce0fcc0f3ca0115f502ae1f983e7016a00540f389b5145214bc055837916261d648db40ab82360fcc05a83610155079e05a8015076a280414989188157005444d893f112e10748d880250842073430a8899112a1d6c14d80ab077247d4aa392c705321c4438e88eb0d9e1d6465281e7161a035c2dc87b910021e7c39484590ab24932149c3250da60a4c163830502424ee21dad625083a02d400a885910ba46c400380092a3a1804306917d046d02d6290870b016a41bc11b85af07ce0ed48ae8a448e47454c4cd470b816a0f9c1da8a4522a627321dac3f300520a4c18883b52bed19b689091e122d1081e81d8236816b02d410385208b9f08dc262c5af22b90d2620e8960840f0fcc1f38607040e26dc50e420787e60f9c103906f032f065c11b4207940254c44d541978b5e45c205ac521016a0fcc1b0956f206e13144fb40b587e6173c884906f02ce08dc2d792c70c0e18bc29c85232ade551c36680b5121221044219628816b15ac21291290e461c7c2ac875d039a41141c381e7040e02ac1a480b50066065c3d345cf87e6160e303862d21fe55bc963871d0b0654c44ba4583a2a61f744d889af11ea15243e087468a5f1c7439f9061046d148600a879887fb27441fe89ce898b181caa381cd01561ad4963904522a61d748b8863303ca078c81d85830a4602bc01795d90bbe1efc3d34219843225fa251c5af270911fe08089ec884f18cc296934287fb1f7431788f90a46456c4e941d183a257e21f6c6d306221c2a1c8d11516e90e1e2ac860d0bbd0e0e29a852f16b10de600a9153127e3b7457d434b819e1b44262433b82ce) (ReplayFast.packedGroup 6 0x29b4479487d94f640fc50b48738a2a52345c148679b82347a429c17d0b821cfc292870b20b216a486c470b87261c2c1c7442d9afe051421693fc90770bbc17c82a10dd120ce1be914d0afd019e3a78691048a01940338ef08e4742ac17c470b86fa591a0dfc70b106606fc3918b4c90671c2c0df804f0c1240fc3d28a9e8fdb50944b6470ba3321c2c02781bf156e1c8e30491848e1746640df870b22be013c9638a928e17173c8a9906f009e4b1c4ca45e19c460d9471241bf8fba06fa2eac2c31f2506fe49485cf009e18240df892110ce175490d862d153917560279153131d06fe2e7861d009e17548bd81bf0b9e23742e7861d22f6013c304915f0c5a2a422eac04f0e46013c2ea953122be26322eac5cf009e1cfc2bc91710b6a16dc4c9447da2aa0fda208c4a72832144c4d2946108aa01ac23e828687fb00fc01e839287cf1ce432b4383ab4e42a40dc437986e236c20dfd15f1531043ea8789030ded04362e6819b037e411cb07845c812f1b9491a8410809f1824536809706f2043c08684850c1244542ea861f009e0e0c25a861f0aba2b0c0ba88330bc218ca1c1d1150c3e013c2ae8ac32ad605d44198954812f1f7408783790336121488a809722d62062087c10d090a182488a810f07fa0f9c38583830c651c2e2ae84a727d217521f3d115090a0f9a28ec64b0ca21bdc7a443fd821e121408d91150a3a18ac2aa87ec821f04342428379222a043c87183fc821f12143049115021e23249a588ba821f043c2ea861f021a0de42ae8485222a4d3c561870b009605d441983fc8e17043c1bc85510baa0c4c08681d7090a4454561817511120ff64398952821f121488a8097119224cc466410d87fa121488a85d5021a40ec5a08737021e2cec2bc958b1679043e0868609159904361fe8485222a22bc1bc80970aca20ea04bc5d5090a0de430491150e16075c3b3885321c626c440f85af10fa025c2f0862e812f117c310853b209e45cc087810d0ac6008c04b919490fb0de4871848510e61622429c853222a12144ab8933103d214e3858379090a445449c895901ea214c499883515bd1c2e1bc85cd10fa0ff4242819b0c12445445887e916822c7c0b787ad0bd217dc2fe81d303760624449866d0e16278c59d4893967e4d2c59d961b172e2cf2444c19b1d1521f62ea876f090a0de488a88172076549a439c6090c59214e242911508262e5c5b5483ba22a26c43f48ccd1681205e2e691e1223d20562188317046a3c52292c17d0e7e32cc3cd90850725147628e85248ed71f0c1db838c8ebb041c0a946b7863a03fc09945e18a7236421fec5e1039a18242ea83fd22462b0a32bc20f04120e32326c74f238117862ea83b3090a44542f082090cae457c44f873912d917862ea83790766121430491150bc21932336c10b113919362e6819b24b206f4047864d080e0a6a326c02108524d3c0c445e1ac521f2c31688be8bab12148f54583850e1d4495544b3807e5262242c7dd01d9109e00380131061106e7eb826b1f2507f63148c231806513209bd5a7212a01246fc40ed8f2a0de4884841b277a03b40b3903b046e05d421381fd277a04dc8848839007a17340cd829b083a160c04480231d3e11ec37d4427928646dc4a5441b86f2066c5798206814b15843a48485014903b61bc819b0c1203b42598af30baa08da0fed15f102904de8af881681db0de488493bd06c244fc41c803d02ce17340cd86292c92448486980ed026e07f40fb81d30cda5264322864d041a194c4ef86f7084e106c1ff81b510fa178444444279f7a3c0c1b18da4826f18a41bc85cd0336592407690d323c244848848839007a059c9de813d026e05d484f94990c8a193410689df036a109c43e888907fe17863ae8852896720e40cd87cb096607dc0e9866d0c5a228a259c629033617348699109107200f4ad5904323c244843e5810b026e427c451934b114904de41c8137027a04fc08591e1033644843e59649221200f42e693bd0c5218ac0068189236256cc35b84b30c46178427784510f86579431f81b52b42107475545e18b9a553ca1c90730ed61d2c2f087568ed73f3441d83ff0c7e277c21346b78b9a19243a4876a8967003409b813d027e00f4ad584b30d6e2ddc4398d25289617fa439c03d10e61074aab487387fe3b9454a46b7a4da13bca2584510f86579482b86b68967553ca1c9073211e1db42ff84b310761d2c449483b8cb23f3433883ff084d1cce3a591d2890b17343998749090917562d7819b2c1e20e433684c5841e08242b64427827a04dc0da8eaa86f3454c01a911506f21f7447c4379a2a60de21fac31127fd0fbe2ae8ef286f31e541bc803507dd0de63ee83790eb646cc11b80350c12551c31686d111f623f497c911a86f30de401a87dd11ed07ee291853313b900d68a99115006a18244d5862d139e07ec4ec956b084d07ee88a90ff104e1c749a140358f2a454c1fa85d5006903b6a26823f0aba1d6201ac37907ea00d420e83310c1218b44d480ed06b20d5cabb864f19064d8cad08efb1f3103b6076826124261ac437d8f991f7a403c381954725a2270a076cc790df6042c8a7944b01d900d68f083f5066200d41bc92d306ae1824262810b03f617ec8a7862d1351131637d8b051f8900d6105887300690fd61fa840310761bec75342138742)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c407981bf04c205e4086821b01560cb40d082c70d2a3a7a163c6b10d4e1d543a8874f0cae0e4c1c6896d2a3e195466782851ebe48ac1fe900c821b0cb410d93791072079c2e6819b2c1e41bca508089058e1c9ca0782870c7a191c325874b20ba3ea43748023021a178caf485550ec10b1eb07819b0b9a4de405587510e9e195ca00845d058e4b7c9604179814a098405880f3037e0cb420789bb299605e2130c0b101e626c20d0c32d107903ce052873304361c841f480b10c2a0cb413093bd080603cca67875b0696068438e8751135a329c365877083430e4c1fe922b247e06821a5c403277a17243588695281e191c325874b07ee1c7439f823720c250a47cf4261814a1ccc10d872101620cb41a5904904c240fc3888191063a39c439686950d622aca1a5c0a50e66086c39080b1065a41bc9da8237065a0fa410d9049207e2acc18e8537069616c4187870f0e1a2ad455d869b0d961a5414382f128de1042399c72100c602c2390c0b1014a0fa41968721063a3992390c04f0b9e185488d93b32a8e1c7439086d10af2249a390c62d124905e610d893712d61c746cd91f50e4205e46ce4721a3ea2542367ce0314850c1e052821b065a25b42bc9425100108e61c9815f071907f65018a4316ca28da0e7c21b258102c6052832d0162073c0fe831d2412297411c8985060e290c3f18a370156086c36792370e1a1a6c365940f0c8e4cea367c5370a4e295c53186b10d2a543a183c85910ba0cb41f4840303ae3e7c7c18c8324c60e8c42a8a370c8e239211cc85910ba066c884883903ce059c04a808914ae0c3c531847b004605cc0ba8a37248e08da0fec1fd039f02c405289190c0e18b448881cf03cf027c41c41cfaa6223c2058c0b1140607f448240b190ce029419682b1016207f442b885b10b2065407d9131063a2614a8b8307241252dc0f88291046608e452e8a430ba6073c1f481e7146e4fec10d940505de0224af441e78eb6551c36686cf053a1f4c3cf83470e42156a058c91903ce181c0ca88f10c5a244404f93b50d62086c146890b04660e6c058839c8e53237c11b43158b921cca125d263044e3e2c78d824b1dc5098632f899883cf246ca988918814b1e5c05281e71b1e0c545768a170e522b5c8af8881015609847428e3f072a4112394cd8f142e20f4201887c862b079c052831522a60d26027892913110c560f380a512e654c450c41e78e520c540f380a506921f0241ec43908451f064f989cb208a457c30a81cd068227043afd1f50e3a448c1c7472983ce02944cb431583ce02944cb83491202197c41a899901ea100c96c41e7814a079c0df831506930ea418b9446862b23c44c381fd8a7255c20f3c0a503ce173c2ae85bf03fa0ea44f641fd8c12013c494889283cf07f4201872925b212440f341fd892223c450a897083cf23c429c82352b02585c79a40a58f2e02940f380ab07d207cc0df8ad722be2b420f9c0ab15a620f441f834883cf02946c785cd08460c5425b819b221220e40fe803d03ce06fc56b8aed1262411418e90df03e5079e25b819b142e286441e8907107e181c18e85390c5a18bc50785850b5e423411b8b47142605d40f38a10862b02949de887d0f820c542e7906f11ed0c5650c8607126502963cb80a482f3254407d8aa281630d9c88b40a5922602c405283e9037e25bc0558b3907420c54afb40a58162244c48a806320de08dc48a896f0652018c307855920de583c9bc88ef11da173411a903f15824ef40cd9109107207f45ab8179014a07343af835f0bbe127c7038835171603d422e82c703ee3c442d2874b011617a42868ecb16fe1dac7e685b12a520b842b649158b9e121483787dd125a24f44a544a5874233e2058c91301620fa40df84388163244c48a84a5062e1734495819b03fa02c411a841f1c7102c60cd85cd03fa02c2495c40f046a3ffc9cb8f30894b4ef418b903f125608d4703830724122aec07a8ab5209e2acc35084a4922b244c2e7906f090a185448a830b143a40fc536891f074207ca50ec4850c2a40fc536891f07423f524fac3a1288d24562428615084640fc536891f07420c5c0f94913922629ac48d8315122a02ac51c83a12bed245606a891b0b9a14e448a9069031608dc5029125033607f42b78a38922b246c29c83151c0e584418192370e1a062c53280f505221a843658a0514b20bd40cd91091072413c4fa464d8c9a588a489c9150b9a0c5c489841d033607f411a84211e2524564898915083e244c0cd85cd03fa0c5c8d04915846a3c9a489ca1d062e241448c86070c5a244441a8b4701ea24548278912943b285450186070a7218bc2c385af230208dc1d0906f13f1285607d961093eb409c97d81f6896f2de40df84b693db2fcca5d49e38b26169c0e049dd9582173c50249d5a88a0e324e3c7e31461270e3838e9a912338b444849bba07e2a8a4d8c1bf00c5265e4cb8a16935725c45b28976935312444bc499f94721f8c4c34997892226124c7ca37127a280a47dc8fb12ed2566286850f08ca1a5a049c093029605542a193ae928718b44be489d913a285a499c90714da285a490ca190f4a284247ec4d91fc523ee49e897091ef40fc53748dd932e555a466c64106b522964528a04916306541cc48afa98a228a452c1eb130d228e2488970913b25cc0f589f49127) (ReplayFast.packedGroup 6 0x499c61381b9037a434c079809b033202c421683b50afe1cec1c1883a88ff010423f88a50d3e1276452860709391a7e78f86958c0e1a7a23fc095066201042df906f24ce309c0dc81bd21a603cc04d9393033202c48ee842d0c02555c1da8921053e15fca4c880484a718b451e40418082024a0d1c6032231024e04a8331081e108a020c797008202c431180930346094c1038997207e1c8a1c3c72701ea487c23f4253812a0cc4211821b14d2094c1c9834f07a20f4c06d87511f364b849e64219913a228c0f582190c5d068e049809506621e5c02086230162108c11b85cd2c1e564c4749267224e06e49fb90d3089a06342d39393085a02cc0d1838716fe2bb440a8b86870f1d6c1c38ab5156629ec3508317166d0e1e0e39379070e127c0f88d9501ea0bbc17a8d1f044e42fc84841a394ae285c40a8a5c816708dc0599068821f41a411b40b38a2a2ddc28e84af22d1024e04a83310f2e010431180b1046e024c08783d513c2068c34a87c10166018c6e295468d2b56fc318449da2321e944bf410f8d2a043c2e781ee87ab172404e86b1051a1c8424e948283df23ec1d488ae8127025419884230b9a499c61381b9037a434c0cc842d2aae0a7c1eb83d51f3645a2020c0950662108c07280410126094c3cb820703de1c8a393c835134d1c8e4cc8711892229ea0f7c997012a03941988f77227602964d380a5012a039419881ee8d3f44644a14165846e18340b24253843650fc53440938082024c04a833101ca13243cb85cd2c1e23a49339127037249dc869818d012e03d409f851d22d242fc937829f0ec20bbc2f383e306fe1d5c34d825313ba07b4326c8351431094e11b860d04a60594259c83514f5094e1038253038e07c2129ca6314ae542c50b41fb873a07c411a85db2682284a04bc0e51a3e45a485f829f2a590106049809501ca0cc411b879701e627840d1804102aa14fc04b81fa834708dc4ee860d096605962e780918c5a27f2020c09500820214048823706621e5c04980f313c2039426481a3027e147485f816503f740e43e04165812a04fc28e80e5046e183404b84a724de0594285926308a213bc365954682cb164c2d385a508ca0594ab183551a4d025e11b860d13c2156404b911903f641a20d1c04101e6024c04a80e506621e5c0a885150a7e1bec0d1845d0e4e016c97241a3846e1e5c4f085590c1a18cc04bc06314c6261492b8a56808303cc04a80e506621e5c7bb86950082052c0aa82550a7e4ebcad7825280830254198879701e6024c34a80e51eee4354326813f00ae4dcc9b880a7094e002c01f804109da068c04b81b50bc61d54b11469582f22272326c095066203947bb81ef82a207bc29f86fa8967018c50141ef812a0cc4972410f80c6265a079c0950662039426484230b9a499c61381b9037a434caab8199053e0f5c1ea84b322d23e6c17c84dd0a39024e04a833101ca132421182370f2e172404994fd299a15247bb8087013614740a890bf01ea043c079926f069e05941c7818d0e3a1d4428b842f03de277430695211a5615a2079c0f326f2132408c86fb00320a7c25581a305ea1b7c8aa864d0bc6166488e91408c9b45542e4864d062a44ba087c5490a3a03942648087217e555c6c182a107ae008c9b981190ac6043c84a87228d1f0274a6c4485846e3e3c112447b9276257c4b38962887b1a9c14640fb81f603fc4ff432d8bea17bc347919c812b1e5404a424580c62612086c71d12d903ce39e8227087a1b94355868481870a7c06440b18c8a08241068653299e1ba420f82f0814b03d441a40958f2e02c423d80c3037e029404a810d043627cc388896f03220cb43968b7f0d624f3466a806b01e603dc34f40c38f2e11ec0528095043602ac058832d0186100c24281d712de23bca67831d1f3e320c93186950d162152061c47b0162030c57a410d814a0cb43cb80b108f6025410d93b50a4a173c122903f021a2b023acca5924ca08da23dc797016229ac48d847b012a41bc10340958f2e025223dd035130d02560588095100202c423d8403018629ac3b98ac0818702c4061447b87d21d6204ac0950b7e02c405282450f3e06fc42f8861123629145588a0503ce066c884826114b205ec0ba830f004611ec532424581624ef40618af514d5030e061860914da40fc49640c39236062c5024095846e02c40618095048a20063cf81bf0e67267c522424581621ccc20189dd048a1f065358773a27627ca399c1850162117411b80a5065a0914535896f02de0c746f44245846e173c12247279b4e1d4c39340c381620fa43994095816208dc04a80c30e671e7c0df82458c0616bc088c3f31235030e05280b10b9a087c399821d041245dc22e832d277a219c12290bf01863ca40c4811102be419434b92e48187087c10485cd224e06e493b877303322f9c06181ca812b02c42e6845d014a0cb404a872706951e7e0318a6a812b45dc2e6832d134a025439087511b4e4aac0c4835520551d669c480a48e671924353874b129d1c9e3a88721850e1d64a07445d9472173c59c44119b6e0aba112c21b065a0e4c11c9327171e52fc1129433194d0d2e955913f1b4d02c63cb80b0860f10ac2148492858f0234a114261811229e20d0d0bf20ca0a7c89541798b9e018a079c0a504360e4c1c683fd24560c1c6c240b1814a)) (q (ReplayFast.packedGroup 6 0x25a052c00d012a0cc491780e502a6100c061816502e258cc020821b132e18540524171812a00349178403066203940a980c302ca08dc04b860d0436265c052c0a50776124456b4165848a26c43674153812a0cc4264922f23c2100c88493e52c5224e4ad193628187025419880e50992003491791e10806046c0768607032e49fc06196330e7e01042bc821b02ca16dc4a140c3812a003491791e106620394264819724fe181c08d80ed0806030c0a9894282cb181c4a18607092218bc2998a0e82a7094c31689c6818703942a48ca529fa0544aab810328864b02058c31716a502961dd89ca812f030c00c932712d5019e21d854922dd003604a833108460034207404181ca4b040618151264e23f4015c73f14ed003604b9379001a010404a8331084602940588067016a086c01585bf02ee0652015d3250306361495c85630055019e03380a502ca0254198800d0f2e11fc4f389f30e4e269c36880f5046a0c5c38685151c724e4c0a94067812a0cc405280b102ca108c04b9379001a01042e785bf02ee1cfc1a4821b00cd02960b280950662108c04b9379001a01043cb80e502e2029405a821b05de0f3c1c687530ea21cfc9e68287281e060c83e856320b9029604a80e506623ddc23f80a482e3059404b800d0b9e1cfc2bc86091252454c0de4165801a1e5c0b8816502f2265a0b2c095066205c405881650846025c9bc800d008202d410d81830b7e065639f8067a78627541e7943505de503c06d874f00ce0a0c7644179914a181c44e82190b6e22344bf417182ca02541988097001a01043cb80e5099205c442e8997016a329c0c186df0dca16fc39f847c82e3025407283310846025c0068797114a081c39f85792882181c44e84911285059604a8331012e003402087970026158c0ad834f02ee00ac103899680574de410d93c30ea61d440154137935625e204bc0950662108c04b840e8187443c17c4097801a01040c2855d1d86025419887970846025c0c080e1009200f417c82ef134a05540a582a1079e308c9d7853f0a0658542ba82552556220204bc09700c6025c006869f0186025c006809529fa0e0a061c09700820034761809506624ae4a808e91030a1a7c0ec80210b7e1574072861d19c2221408c81510296152499740978082057c0ec8021012a0cc400695011d863a440b38797012e26144cb8a3703220e8c1cd82330b06087c061921314ae16e40d7806b087a0a3483190650ea21d3c38d92a48187280c37d811914c60404583409780820034761809506623a443cb88a503de127444e80e50d1e1a52049c6fb15662ba45be831729bd00360068092812318b452c400d808200340be809100c605ec0ba817d012a0cc42e690d3012e02c406181370a39025e0728097026f1454b224097899214740aa802301320a7c46e4091808200340bd817502fa025419885cd21a61e5c09b80e5151202442648a5710ba263c04b8a1701ea49bc04c8a6310e647fa09bc565012a0cc405880c31166220c3d2884e818705ec0ba817d00464ff414f82ef2aae0bd410f9435284a40ac0d04091808200340bd8175012a0cc42e690d301ca2a24264809701ea0244502886114b249bc0ca85b514ca115c2c54091812a0cc454486071d020242006c0950662173486980410f2e00342e781372c1e23a452a823d018623b44778aed00464ff411a83171e36092c0b8829f26a657c2061c09506621e5c2e690d3084600342e781372c1e295447482370082059c0b880b10c460594868875b0c1e15640e385df093e3fdc68f802327fa42fc061417181ca132404b80f503da12ca04bc0e5012e052a09bc179001b025419885cd21a61e5c006960f11d2295411e81371406217442c8a1700464ff485f8235106a0c5c14f80f502023c6c0a880c90a02298a09bc5cd012a0cc40068a552c1e08dc86986030b5e04dc42f88610c9a4ff407a94ef0c5d04de04a8331008217348698423001a583c4748797026e02c43118165021e14545bb851d24de472a0b2d37922d61ffc2ce831319ca4ff485f82ef2be2089c8484137812a0cc42e690d3001a583c4748a55046e180c0728a890992059408785150a3a472c0ca8023217e03d4082829f0ec207ec2f383bc801b08dc04a83310082059c3cb800d14d628dc30687252a8e3714544817114ad003611b8559012a1e5c30185af001a11744ee8195127a2864317858d0132145429984552c322962006c2370b5e180c2ac8095066201040b38797076a188c0068165021e4a2c2b5880b08dd00360068f290b9a026c1a683d522d64b5c0cc86ab026e4c1c41d43b5812a0cc402082370b5e003479485590b9a434c0728a89021e14540aa8151013223749b9811905420ed422a928b02c90ed628e81b72402498c8aa438792fe2e5c4c040f38b6e45c43994041812601042df809506621e5c07983b5085a018cb19873f0afe0e4c8a49085043617941c3847fa2761c421c3c387133110b64c28a03132e06442168a370e7e24da216ca6b074622c41cd83411c260bfc0f885d30bb6551c3658dc50e0a039430e84f9292a298a1dac04101e611fc216869e86930ed44949153132a22341a44279862e09e234fc3b51252454c30487a5132910b678f838387060ed68a9903f13350e0e30489292a6206f6316899281e7025419885bf20de) (q (ReplayFast.packedGroup 6 0x2448ed810481e7024430493b3012244541d785cf037e1e54014804f03c607ec079810523e2182488b95470e3a36fc0b391712ae2077c2da84bd150610ec54241fb812244541d787950052078c027824514fe04148f88e87222e0dc471441e3812244541d785cf0f2a00a402781e2837f024488a83af031b1e540df4105820a07d40489115075e173c2ee81fb08721e5401481fd035a100c5638ac9277a20f40c689b50d1224fc04881f502d616cc88a83af0b9e177483080510e5a1c7443c90d9161907f63078e97236e159c88541fb8bba0a4c04841058b7e4d3c08281fb0e7e15fc53b81670bba024414985dd0052024488a83af236e23ac08b81ad08063a92082d34f00520244027810503c7214c10c4105a69e00a40489115075e013c30a85bf03fa081c122886310ca0894869822703c6077c2ed80cb049605ec0ba883104a621e4b1d810526822a1a129c247074227d44a48e2506160924ac8938f1c79092e9338dbb074221e2113c5bf044d09164948090844f059c89392670afe066443c894926b21292112d03f22fd08664949531131507f69a7809103f6013c0fe8219150a562c48e41fda69e00a46878a770e3a07f210cd03f0121081e027903f14fd07f60b385d1012107ee0cf8090835b1dbc88a83af037e2bea048c091151a081c5148607035a44644ba41ad840e28a430381ad03ea07f451081fb1082486c3d28a22835b07f451085c90122081c51481fb0c0616bc0d689f703d625d404d916b0372169c0b3879500524bcc28a910c83fb02441038a290b6a14cc9798a8c835b07f40fd92f3035902460488a29040f07ec2e2915710061dbc08b893512c1024604891eb0a5a14cc5118a212ad640ec0fa41fd83f6148c2968533144a288c8ad8a20812307ec421884103fa02444fb90332c5225d2048c09103fa081cab88028840f43dc83481f483fb0ebcaac8a1a83f7177451489090a7241a4ab893452b1607d40148a212ad6288a0fac23709ed05e60bc819483e71b540f7d11516cd07b630f87411cf2111434241cf91a2013c42441bda22a227a0d7c0dd09563c3a0d0c2d92519065e7d58fa70e023eb20cad0210e0a40920bcc707204505c6027806282cb0de46dd415386d638920a8c0011d1904de38e93be821b50f433889de81e724a453f40eda05a0aaa06acd2d21da1c4a061c37f106502967db8712812f41e42bd40958b6e16d44be409183d625d2006c795001901063bf838c801b00341f480ab002a0104048902914d50246020800d0872010404b800d07d202ac00a8095148628dc42c885d0fc6261493f87288083025c00683e90156025408d80ed0082291451c873310421f2c2e980908083003400a8095012e046c07680ab0c0e02943ad862d14621f2c3ba882712ee28cc02094fd0e0a22041d495f6814b025404b811b01da030c052860701aa1f8c4a194fd24260e1a06ac095012e046c07680a50686030c3f18973046a0e841cb40a58186181c0068095012e046c07683e9015625e44d480a501aa53f40a940c3801a005404a8097023603b41f480ab0f9602948848839127244fc9c9959d03e502963038252812f025c00683e90156005421c81fc812f00341f480ab037e025c5028a4516ca28e204bc00d07d206fc05580950662181c0528097145a18b45188a89258e28ca052c0f3026d025e00683e9081e0254198800d07d206fc04b85cd014a00341f480ab012a499c89f80990662528c175963b02aa585c80040a5801a0fa404a80150b9a434c25b8095066208f418b87fc812f181caa386d104a62a2451f40858c3a00da020c5b725e500363cb80950662003491784030082025c0528085018620040d08a6b13e61244576821b090a329c39f87ec818702140068095066248bc0208403012e02940a881650eb6065c0868d7d07762d2c368849123762b5c38e80c2821b0254198800d245e05442018041012e0294042875b02ca265c52e8dc50436329c3088771284a04320a8c085001a0254198922f0082100c04b80a5023603b43038171032a16dc30384910c5e14540bc81cf02a106561c38195175505c63038095001a48bc08d80ed010a0cc40208403012e02940b881f502a2054c0cac9430a860e1a061c21b0fda329a042c00d012a0cc491780410806025c05291e10c52038406d920f02e2030c0d08a6b13e62d5c5c38d7d13922e2c085866d26c62dfc24893fd0b722bb40428467032a4f343a78ef08343046c07689872816297a061c095001a48bc20183310082025c05291e101c2036c907817101861d6c0cb81a11afa0eec5a586d1092246ec56b871d043608e44b6838d1012509417841a1818601044138a5c832f272c96389e681870254006922f08060cc40208097014a478407080db241e05c408d80ed0c0e030c2db8607012a046c07680a506624784248862f0a2a05e410d81950e7e0e4c11c917925c21d720cac21b012a48bc8f08403046e15649268455044a15b43a687532a3e420a0bcc52d142105c64d881651002181c06181538b6e18bc0a987e30a5a28ca0a9c52d147d035650487e31415030e4a1866d070d029604a91e11072054c9f292fb26c5025e32282090ca6203a020c09506620034917840301ca054c05288010082086c7bb8097009e27cc2488aec812f261c50c80d504f1010607280412c66) (ReplayFast.packedGroup 6 0x11ec2ab81fd07823a8a15fc16d07463aec99b82be848b10840e58283044e0034055801723e200a42c082f107fe0e8c0009337078a091473a836d1d250bc62c0857f0b8227a20fec2f11a0e07f42b38d4485e30adc15e8d4c85cf0034055801704520024115863f05062d2401441cb802e003405581cb0f420034014800105050b7616e82e706ca1e9c6eb42e79bc234ea16eccff056e0af41b28d46857f37941618d028397003c1418017001a02ac78c92b72c9e00fc0048507037a002c0e5802907d627a4113801511d60e8c10c84211a8610748a98751051a1fcc96c86d311490a6679488e71d2109e66a1829906ca09e2125c24b057e3ed41b68ffa85b302ac1bb42bf84960dcc1b28fd085333dec6ac82b51ea10a0e10c82831d1d0a4e00690d72c750a0e00680290f2a0ffc2108227002e086405582831e324adc50f8dc3078a0d9473f4283801a00a43ca83ff0842089c10c8ebf06e60d9c6e18e7f01d20f1450f40e9802e003464680ab01de3dd48a880e9181109e667f8dde8497386c6fb83671c01091644382c31bc9089e006802904320c4400680ab0f2a2bc47174021801a0c4401440178432005c10c8021048a092c0068029044e032c00680ab00521e54578915104f250b47828caa84f302ac00a89c112ee26f429684c72939092e010800d01561e545788219061638ba122c02104320034055879515e23a3a010c021084208640068029048a089e6558c0b1e0a06e2010c42104320034014825d001a00a410c8021084209e411383c5049602ac8a88db106ca388a13cc2190842094e0068cab0051092e2108021043200340148e5d1c4a089e1e28226848b086400b4227844e302c122824b058a31946a4424b9ef60d8c7c44245857e3cba113c8291b9108966088c25176500860068020843300343ca8116842716542d2849909b2126a0fecf471a8107ee0078315220106f60fa9115037a2124027903f10d106f60fa81bd109207f43c9819e837b07ec0fa81bd06160e7a0fec1f51ec907ee0fa81fb03fa0834104820f2556081c88a877f03ea067c424420b841a082426492bb0051081e1788713005107f60fa81bc83f700547b241f583ea10840068029041a082465586530c8a00343ca86ea83eb00340148653041a082432287950dd621ba0f3c6ff0051078e31e8af6837f416c36441ad8bce4b6a075c00f041a4a62074c20b047a01fe006833324ce0264074807f01d6269209bd0dd28a61c643c84111a22a2caa075d4152aa503a60078011084d01fe1469555050900768848167003a41bc3ca82370b5e180c03f8657026e217a03fc00f2c52044400689b700510076006801d03ce2afc41c8629221200f4ad5819b062a4e549de802900fe28b4505856f042501fe00680292ade01fc037c00d00520d0c7e4401da77a442489f801d0f2a00349de83ff05ce066c01482151726566c522401d801e4ef40378a2d147a211c83785b52c5208dc301801c80df0034014956f00de01fe3ca8a3880df41bc3ca875880431e541ff401d87e6243200bc4210041003e00b800d003a1944321800f0dda4c8c03781be8043003412e8028801f003c0108312802f003c1898017004314fc28e401780de005c328864b0dee0c6c7384017885200849a780170532231c36b88ce80df147400781411a3d00863cc80179a1a003e07481ad001e4454417400f81d207d40f180eb01d207d403781fb03fa008400b800f003a01fc10c884f08521944321879310c21ba436896651d7d03ae07481f500de07ec0fe93cf108a008400b800f003a01fc18984290ca2190c39c8861040e0864075884f0dd214c436888ab1d5a15044264219862614f428e420781d207d403781fb03fa4f3c9b7884483fb03a40fa81ad10a2078a0fdc167085244540b58169119e1df445041f5a22a206a0f1c299116616dc1f9406f802e003c0d681f5014203a488a887f00de078a0fac0e9035a0c4c007801703ea028c2e486b1060e14542a08299116640c20fac0e9222a32f40f1c1e3053222cc88c41e381d206b41898429001e00844289479030622fc64e8537278a14f464f40e98f2a190c00686510dd6078c321800d0ca20074155800f01d208c405591f70051078e328800d003a0aac32187950dd60034007801d01d23be401441bf85560034014800f0c86077c0e480ab046106b60df8797037e1e540df800d005206b400786550042007400b81e310c223bc41285cf009e033483788751a2a0d6c4568d1306ca4c2a0f1c1bf03c606b443386510c8600343758029009e4ef441183ff019a1b4c6b841e3837e003401486510c86204437586d3064a3f7a0dfd11503c606b42e683130ca2190c40d884b11ae06fc00a8917118e1ba491941bf909618540df41e38f2622cc88a81be8267464c09941df9a7e0bd401441ad8626003c328842b003a192c07480eb001a219c37b909d0532013c0d641bf903629b446941ad916629b4408410585ba47ca079c0011d3a394c5778e6481230bdc98d8029812217740799115075e1e54014829301e617740489115075e077c0d693bd136a04142488878820b03cc04880630bba077c0d69115075e4ef40df873f0b7e15740eb84030c5210e444b810508521eac5898ce10c3a553458041df812218540798063039a41141a0875e837f177407981f5136a)))) (q (q (ReplayFast.packedGroup 6 0x396072802888fb57fc011446f83ea119e199875688bb2f9461c82b3183910b672d8a3688573cdc7c88d6b056a37742b38f6088530d9c71a4427801a10840144217986e085a210ce9d1c4e0b04732441d9d864cba196c6c300fd003e007832c8837003c444440f801e57a2201c00f25fd0fde00789ae87db003c1fb4391801e0e421f4c00f19a50f6e0078cc887ab003c84b43bd801e130a1ddc00f210507fe00781fe8377003c0dd43b5801e3f321d7c00f0e610e86007917c873f003c416438b801e45821c3c00f11090d360078fea8667003c8aa4331801e19a218fc00f25c10c4e007926e861b003c90742ab801e2c52154c00f24290a96007948a8537003cae84223801e4a5a10ac00f0d7d07d600792608353003c91c4173801e42fa0acc00f2361045e007905e81d3003c35740c9801e467205ac00f2201025e00791788127003c831408b801e4102041c00f0db901fe00786588047003c011401d803a0ccc006802900fe19942118939081d01fe007801d0132411c0cc85cd04c2496c19995bb24ce003403f80b5134a02ac11190bf00460df495b954d07ee0a941f1401d8f2a022c00e80830f2e17040fa8f1d21a6024c90d8097141e28645738a16812f003c045808303ea170400e829b0166025a049c00d002e045c0498422816700345008028812f40fc53e408381061e5c2e7808b001a0c340144083811600340148797010500763cb808b001a00a4041801d0b9e0c3200ec00d003a07d404b80b3022d025e78e81f50b82434c04b40b3801e18742a885c121a6003485f8097140e20da04bc41d012d020e50c8a170622181c3168a0f168e0fb404d8aa114210076007808b001a020c086811726b612dc93f80b3003a285a059c00d0052173cb128ad681071e5c007800d07fe022c25b819b042a0cc41048abf21e223a488f80970b26020c59940978126022c0598a19012e28443088920812f022c50c800d00521b4c9ad8097142e08dc30195468167022c00680290f2e032404b85cf15da1b4c0594097801e003401485c1118a18746968097157d032600680290192173c4298abf1f7e1c4a064c797001a00a447580b386223e5a049c00f001a00a40598093028606e40b980230176107c2514093801e056405980e902e6008c04989e30f2e0ccc045800d005203242e78aed0da6107c7fe40c9846e022c50b90690a2a148c610409381d20034014809b029204f40d484ab01260aac76280c90f8611443b58efd199618fc15483cf0e023ff20d4c149013608dc199808b242e06a42e7800d1d3a1e5c47541a99432284450786d1203903a6199800d037249dc074822d27221a041494159801e02cc199808b001a00a43cb8e4d224a17040be8af3013605240a184b70e16169c0cc90bf0e8a008c62f84af07163bf404883db1706187418940b3801e0ccc0068abf0166050c0dc815902ea008c05d833082b3050c0dc81890332411a059c00d00520ccc55f879c8117003412381a901161734869925b037208f40598158821b1914a5840b39c822c6a047c58f0b3a0702045c08b011e02cc7b38247001a1e5418f40b3811e00343ca810c811f1e5c00680290352022c0a1879d011604f4047809b0292091c006820920f21f3c9869391012618f434087c5272a17343ca8e412c1e498c2d2851117060d340598348869b407c79e82591fd90c7ea1e93950c710aae0a48143012613c430e934c83531084045406d801e050c071806c821f13cc0a384ea8127050c5c4408b801e022c123800d157e23a41168677069a095404d90790d021f1433e863f04120914014879724c606a428a95cb028a3c940ef82ab0b9a39042d29053063e043c04986a11f5506a60078245048e00340458abf11d208b43cb8677069a095404d808320f219f410485cd2c1e39048b485a5095e06a45c183868353003c0d4438788363cea1a6c08b048e0034878408b848a0034014808b040e34b405d82ab0c7e191c05d820d048e17348698241036a1acc4ef916b069a06e41c390ee8117091c0068795287a022c11f81b48117003c08b943d228a043433886b30b9a194c0e08549011632940cc89f10045029600680a500510e6e0c08185009632521cbc01527310a663c38298870f169c2cb91c887070d840314379a0ea02421bbc3a11f490dbe88a8aa6869323ac00691151b790cc6006886f00510c4e00785a30b3a17fc58a80c701210c1ea848b5f0a3e2db20b2c165060e0dbc76843079d260dd471242f785ee21dc2f042f79b7236ec1b18db082cb05946e342f1802a44541788ae285eb54acaba895a85e344542098acb14e50b9e15f8c1918c60dac62442bf857e305461442bf86c60dc46294299802a09143cc42938b9a1d5a141c2831ace0dac6ab428386c60dc46ad424580421074b204227987a46fc5ea41cb8b9e10e2077cdcb1bf503b61708271273503a6006879d0051005e21081cb0506089c00680ab002e47c400a802905ce03bc857902d1e2e1904076824513d240ac20e80e900020a4c14c809f25ad0a6623d85570cde0b0c6bb42458506003401480ab002e03bc14c804907d6500c00040ed801a0a0c014800101de005c0d280ab1d22003407641fd976e398a077c795048a08dc173842103960a0c113800d0156005c8f88219002a00a41ff82bf13d206e404f926701de) (ReplayFast.packedGroup 6 0x25453192c914ad02560b8809482770824007800b009206ec0618035009a0114861813b222a013c4eb8b5f16da04fc5a78ae2827f44541108383165504ee01a800f018601349a78045218604ec09f81a920d2293a09fc035001e0134022934f01860124104800b03760c6c0cb81d3027d06ee2e681ba827f430c09d813f20d2260a0e9c04d008a430c49c822103a628d420c898283a704ec8344197806a003c026934f0092065c0618a6714ae1a8450b8939044226142168ff1146d065e01a800f009a0114861934f018604ec3878197149e0c8c193821d142d065e0268045218604ec18d9069035104fe09d809514c6295c5a78a16827704ec531851f14ad04ee299852314a5030e01a800f009a4d3c02290c3007e012400480070c4215248388af90d0a1cac1f2849f2c6e115409f813b0646030a09fd115009e06a44eb85590b664932061c4150275003e01a800f0a921724061813f0e72065c8e78500832f152409f87390412074c5d1867d045904fe321916f0451030e2a48621041218a4242868501ca1a2438c81af0d063e042f984a9061a0ccc0fd83150906127437a82df02f100d690c8798801f003c10486290c4200d424280e503a613cc2778f230be612a4255830d01861e44a0d8753016a0cbc82e843d063e04fc9b140c387e2030a09dc1a9149e292c3019340818708240614035801e188410480351752074c11885db0c7a18fc33b86f5027612ac06e84f28277065c310830d027613cc27785fb02b205048a38a1e83ef341c7d782bd1aa904ee1fc81d71da605e409d81f6832f18840cb41d38c4202ac39c81978f2242b40d68f23027603740acc30d03ed00d6007934f041219f41cb86db0efe1de42e7822d066606540ac85fb09aa12ac266830d006a008c18f8107029e065c138941707d900d610485cf0cfa08b436d8333032a056440b835303ea00d423341a9949a013c5b84197880e07fa0acc6210c5205642ff81d503a6008a0cac58f0ac211ba0acc8170db618843149325071e05642ff8e1f07da547a0acc1d70187101c0ac40358b9e165c890820902b217ec0fb81070046177401a8d851eda101a01ad1af080d003e10486290f861574a4f861d0f321cdc8019535001e006425580dd02060754a9693e9083617fc3bc81af072214540cb82cb07361bec10d84071f3e394401a8095812a18d2007c7c3293e400c3cc8683041218a41868195001e06a4321850106a2030c1fb872f1182022c36d875988d21d120d4d0030e6e187424280e503523e044609094801f1cdc801861d0d06082426c81970352425405588c10e4e003c3ab41a98026086c49c92ee832f157426593e909b2400c10486430a020fdc460419584120c343e1949f0f321cdca9a861d0aba1a0c31483a10046190c11781d302be121419786890e5e06a43a281f51cb21d642658179832e05e438181948eb3527c3cc873703ce03942428629003e1dec15781de8353191c25481a88e8b0ccc778474192f628bc3f18a3a8e7b03740ea952c8e771a6403f4733a22a013c5ba47318c8613aa1c4c38917ce47f21f2c62907ca1ca61048023069a1ca2395c5f90bce0114394c04d09d91c9e3a4874b0192020c3c842b1a3be0a4a156c2b105590de615883788e4b0ac47a1472385621f1a16cc2b105b11c8615890c0821b0ac4086471b85624c62014d51300511c66760802881ab0ac406a440f881e00a2006c00d00511c4e158943c8d270ac434943e987d200a2388c2b11ca91c2e1588efe8dff0ac462f46f385624e6a1eac3d500511bc61588d4a8ddb0ac4aa946eb8562239a374c2b124611b9e1588f788dcb0ac477646e3926e00a236fc8b700510ed61da80288dbb0ac487c41b3856206ca36bc2b11e811b561588f3e8da70ac447a46cf85622dea35fc2b123891ace15893168d5f0ac478b469f85623c6234ac2b125351a3e1588b108d135374014468594ea00a233cca71005119be158872a8cdb0ac4796466985621efa1efc2b107bd199615891448cb30ac49d046558562395a329c2b10cf119461588c8c8c9b0ac4562464b8562593a283c2b10a0d191615890ea80070ac40014643856247c231cd26b005118be15896008c470ac4afd460d85622a022f0c2b12b3d177eadc80288bbb0ac457f45db85624ad22e8c2b123a1173e15894208b4b0ac4a2c459585621fba2c6c2b122cd162e15894508b070ac49c8457f85624e722bdc2b120e915e6158930c8aeb0ac4984456f85624ada28ec2b122a1144615890d68a070ac48774501856241e227cc7e7005113de158907689930ac484c44c785621bca261c2b12115020e0418028896f1b7c01444b3856240b2176c2ed00510b8e1718028843b08740144231856208c216fc2df00510bae175802887e30fc401442d585aa00a2170c2e100510b96172802881cf039c01442d385a600a2165c2cb00510b3e167802885430a8401442a3854600a206fc0df0051086e10d802884570ac4115422d856208b2114c2b104510cde158833686730ac419c44af85621bc2078c2b101e10be617c802885e70bcc01444a58dc600a210fc21f00510bbe177802889470ac437543ff85620ffa200c2b108010fe615883f8865f0cbc01440db81b600a2070c0e100510a7e14f8028893b2b6401444858dce00a20f4c1e91f8600a223fd1db2359)) (q (ReplayFast.packedGroup 6 0x1a7c38d860d0cee12642318579013e008c0c380bb17ca089c11b8368844f320415b82268a0f13b41da85f30b32178c2c784f30b9e15d401f956889db0ed4176853b0a9217cc2cc859b0bc6163c055850709e619f42bf84991ece1bfc276827317ca157c354c6fb0d3115fe055857f04fe0ce22bfc67d09da2f942af86bd0d521b5a283c0ab076a0bb42a484e10f1615fc13f91030a0d1e2e17684e1008a02ac1da85490412158c2cc858f09321e7c28380bb0f16008a3cfc27d06711e2e23193a28ed72f94276cbbd056a30e2019c55d175e2ff46068bcd015e00ca1dac5f30bc61dac27982090ac20ed400682ed0a9216642c786a509da12623b5c2eb17e913b6104803f09da1dac88182e1016e2f945f482fd17911dae2f985e309e60a645fa44ed8be6178c1b484f317ea02ac2e742ed8be616642f1858f09d613b424a84930b060bb2398c23717091b7688a89b886d30da436e92b10e5702ac5fa436997be2fd4088889b07f210041b48bcd078a0dd40008c0d0f16301236ed10300023012329cddd0572373a241d0b514ba034448c40d38e56034c52f4429857e3b9a07cc48301f210a415f451d885608da1c7c16302ba0e3a1e9c6dd0e423112129c5cf0e6103ce323863d0ed500761298245003a363c32a877f001a19ac2708f5d0ca61d4499987071f3100766c7800d048a094c32a87a1003a11749d384230a3a1acc2fe87790d6e51541e9838d01e51ade3d0908f0dba57843bc90ce8a3b0e4c079401d83fe0e4c6c782450caa00740218b8f0f2a00341298d8f048a195435b866a83ff00746c7824504a6003428e82530f3e07fa3d0c78509d219aa28ec6550a3a061435bc4e714ed07fe00e8797001a1e5433586b72a6a07fc61986308f3f00746c782450caa0d8495590cb1b4d094e6c7825288cb143428784650ded1df67ed82bd1ab91dd62b1815d21551dce0009430864f177438783268ed716fc2334761912a1c2a2c9ce1f073e1d5a034c5930b2e01a23afccc519e91d76b2a90a309d202e4817873d8ef21b72395c0d301a2246a38cd115145d002e114822b00162332387c1b3001255e235bc063146d181630291848d17299c5618a6a832b18d40ca44678c6a119a342c3611da90d2e1b0834a8cd300743d646598a4e1ada0f6c6e103d9131626281bc865b147c8ff42f3841a0cb216cc2d905a507260e482f28caf451c0064655a5760bba31ac6570379177e18e8c5a894b2d4408843d5801a0f52089c1130bbd0fa625283e8873f16841cf45678ac619a217ccd2d05f112c604984b100fd14b688a8b5a8a0f2f9461c82b718e5141607385048147129c30c80a2833f0d840cf412d97ca31cc15d8c1c824b067c5234121824a32d40968121192d141610e82f8899b066c873412ba2be243a092c125025512be7328b291a2d0f8e24284ee84f3013c50641fd82e60f8a00bc56f015607f43c1801717ce556c327864b00121a7c088865504f1005e3c180ab0c8615bc6878017080104b60968ea119690b76628836517b909e68a3827883fb12bc34086cb03fa15bc08880ab0d3e130c16e44af8c9600fc28390890c96002459886cb0a0e04442b782750af6070a247cc41188617fa0fec0ab0d3e123c0fe8e8e893f2eec61a8c60825b3a84096448f8ade02ac321878b015619ac1e6c6f11a1e553a196c68b06590f2e39c839285b7256c027890e81fb0afc1b380fd1c69030e1e580c2857f03f471142b38cea123a141ce69087103f61b183711d0503e61b18371057e4aac07e8e2101f21ed416082b31fa23d4c08282db217a0f3486740f986e20d8c07e80f91ba20aec7a990111fa503f61b1837101fa0b1407c8fd0825f04bc1b8836318a904be6158367182d03f6141812e81f30a6495540a381f203f405140f980ae03e21c0d359070252b2241cbe117e60d8c5f7443d801a0fc43cc43fb97e22fb41b28bcc8387070c7be8f8b06ca37b20e1c1c30e0638547e583651fe9070e7fc8fcf06ca3862053c46d014d04be69483671a61049e00683fa8243049c0908c8e824b04940e1412b99ee04bc09543ed87da054c20fd115261629ca0a9d1151419036674981531ce900ce019800d2162159c3ed87bd01b2104e88a841316e1106e3138504883302ac1e3816306ad105680b8f0706d63f021fbc52d0a62256a1c8d11507210fb600a83e5a22a2b8a1cdc39b16da149c4ad439b8a72148c4ab4397a22a0c1a1c8c52d0a462d8a1b4cbdf179a0da45f641a18156183431f81a087070b9405580011fba18fc30682e50222000417b83c50cb10d4e7ac8ff3057a358a1a8c03f1c8208c218ad08f0cf612ba0fdc17500450446055801503f6091408841fb862a013c49481fa862b091418a43278c8613ca18ad115015628ba0ffc5af0b6e26fa0fdc0ab03fe02ac00a8a970f2a0c540fd8a98862b02ac0ff80ab002a2a5c00e891f0fba27e20ffd115151d07eea98898c83a7445458f41c39d4233dc08e8d4e837744545a141978cfa128a09fd11510d625ea09dd6330f85030e0e1868e812b19f43904021a6b23db2007c00f0042025429f810b094e2d5496a895926c61cf439485a717fd02560078245001e025437d8ffe812b1bec20f8f98806b1bec738400f806a1e4c0618035001e013402290c30092002c3108209037604ec055878702e213bc2798515093e) (q (ReplayFast.packedGroup 6 0xefc6bc4259802e002c0888d0719fa0dcc6a1400b82220ad416183611ee209646ef86ed0c821abc7b7800b06ce40ac7a8425986e63d6a115c0170d3e077a061c3c1078a030a114cf6b057235d2102c325064601ba101d04b026d0796104820d040d072e524851914950636293853716b501be4879229031a079440f82db039601ba0f2c2db03ca06340bf806f92ba0b6c037844883cb05c4487406f8b8a01bc48b91b912ae0c244a941cb8ab2171c0e58619122e46e4a43895712a6145422b85b12516248cb0291fe839718ac487895d033e2514b078955258e2534914881919c644240cd93e7007a03d420192cd12ad06363c982da824f0ffc093416d8ece17820b4c7770ed9034e0318a4e81a3140427740ad84f22b8a03dc0ef07bd01e612c826f197d00b63e483531a86002c0168c911132357415e8f54805b002c0698d430f9200b423a807b01a20af421a8f0b0fb63d5413887b301560444328822b1bb618f484d8d97023a014c056816900f1034669a82711aba02ac1158ce7045101ee00580d3005a109432e87c904061a1c02a807b1a7a1ad414a8d5d1abe044426380d11aad01ee00580d300aa096c23a802d1a8610d43ed87b300f604ae08d838481a7350c3e480d3057a3d5c1ae8f5481a7350c3e48d611a7a0d743be400b9a861f247ad8d65015e3f6c088889906ba32447f38027084a19840058ffb193209c479580550d0e081414b84c31f6a03461a283470f45002e7ed835d1fce198408880ab0e3a0344328800b0495034623a824704e23cac34386a308ea1fdc3fc87df0f620cd40688bd88167445446a406f816601bc3cb89008167445447c406f91e2013c81f88f280b7016c088808f0256013c059806f08662574565881f230e4c2a037c05b00de04ac059804f0c1200341f581cb125a18c40e385b5261607944b281671e3e034a059c05b0256023c059804f245102ce059812b811e01bc02d890f001a0fac48d8607136d023eaac811080df023c088806f2ab204aa047c05b121a06343f4405b802a10e448c40058aba016c11b8033000a023c13e81431dd243f2047c00504da157401987c30be616642f1858f011e13ac31b82ed02da4ca45c18c0085db0014170856f0705023e04780050aba158c0a394bf02db0014170804504da016c047855d0e6212343b9400584da016c2ae80330f8617cc2f184f313ca00140b682ed1f461cc4a1886d10f260bf2176c5e302da157401987c300b609b42f984f313ca0bb413e814927ee02a20b6c55d00661f0c02d826d0be6178c27989e505da05b413e94a4800b157401987c300b609b42f985e309e6279417685eb0b32166c2ce858f0aae153c00285130746163c2cd80330aba1f0c136805b0be6178c27989e505da3b2c04787570f321ce4398818528622ff425f8bae85db31fc5e08bc509722f0a136c26d05c60bb41b48c5c85db3d9c5cd855d00661f0c62c805b08ea44545ae426d84da016c2ae80330f860d4417683b5034e2f6c23a83a716b90ed67b38fa300b6157439842ed85da3d9c5cf43519ece0b8c1a88ba506d309fc19b435184da3d9c7d1805b0aba1cc40d38bcc80b72fd402d82ed81560b8c2cd858f0c46229c3ab426d9ece05b62ae85630092023c0c1405b8aba158c02d816d00b6157401987c305da0d441bf826c86a3158c2b0835b00b50bb602d85610ac602ac1ad42dd8d3e0b820b6c04906fa062202dc05b18c231440b6811105be0b741b3856f191105b6639805b86a205b402d82712b4e00cc71b86911dbd016e27a8be504e20bb41da85f30bc6157401987c309e6016c1b48bbc80b700cc9fb805a86d300342ae80330f8644547d18c671b6641ea176c11105be194464c82bd05d905b62ae856302da01241b480ab03110e8e13f8e2a82db05b444c836882db17cc2f1855d00661f0c1a884f302da0b7c5de83510be6178c2ae80330f8613cc0b682df1b66178c0068fa30be6157401987c309e6319c25f911513a105b67d1855d00661f0c1b480ab0222188c1d18c5917762e6c5eb8c5d097e11d40b689da87470e8c23183fb1771118e1b2839517a50fee2ae80330f8631345cc8c4f097e11d44ed435185c234242cd858f06a215bc3ab43838b36163c684875686a30b84022855d00661f0c1c18c810c960d421c1c38306a3157401987c318ae09b4625868101da0d421dacc73057a2ef21aec0ab0c860b7a019c033009a15742b0856317ea02ac0888643076a0fc41ae818907f50ed6019855d17ea02ac32182eb0532393c34185610b36163c4a743859b1e374a1b4cc5718960d461ca8c2e80671cac01942fda22a2dca019c59b0b1e0ed41a88032830f127c1b482fd175a0dcc5e34033830e2fd41698be505320e1400a8e4500650ed61da800d092604447228fa30b1e166424c86b106ee3e8c23144938b1e166424c87511c8a3e8c24943b58b1e16641da8498892715741368db30e61118e2ae8bd7222a39ea1dac6b10c990da624f8bdd06e6322217ec6cb0586127c5ea8373188d0bb65d68bc706da2ee2113c00d067900ce5d78c0517fa12fc01941878b32163c0c38d0905c215e424c4187808a16642c7818709321ac4ada41878b32163c46c8493028a061cb2a82eb283e2f9410480b718720bac17e8bca830f08242ae85630b32163c1768549076a13b428380452562) (ReplayFast.packedGroup 6 0x44412587870f0604440058faf06e63e22005c7950222002c18d833a801700041f88783000602ac15840018f2a0fe402a807b0f0e1e0c000800b000a2f7a005c1110156089472281868003015401b87870156002c000801f04ba12cc03b400b81ae002c03d87950ef61e243c180030156007c19b8061018606142c8866f17c1007e06b83c50ef61e243c18111003e030a02ac79507f21e243bd803700f6000402a8bdf17c2030a02ac0370342000200fcbef179e0db4607400b806e1e0c088800b003e000405d86e90d2a2bf200fc00b00f600dc3bd87890156000405783c521d22f8427b80ee8027004c96f9362801700dc3ca87870f121e0c02a800b113202ac3218111000202bc0698581025e06e400f86c709e627bc00a8a5b2cc2068c241401f837202ac288801f195a033409f40d3815612cc000807780ee451a005c79500f600dc3bd878900022f7c5f0800a80ab1e1c12e80d30f061e243bd8787006e01ec02a80ab0966035c5d78bb10d1d035e000803681a71e0c3c4877b0f0e00dc03d805501a6000405584b305862fac5f4868e81a71e1c12e405580aa09741618111000202bc4b48e7306da398202ac0550002044409780af878a0b6202ac111015634c45da822519e233ec1b680551a5101ee01b82bb0f2a1e1c1fc80af006e0aec3c38d1100f61e541fc877b0f121e0c108811115fa226c0618c0f06d62fba057c3c51a2101ee3ca83f9006e0b1410887870f061292030c0990093496c149403780921e543c3877b0f121e0c08880ab1d7e301c6028e3106ea0dac6e18e7f00c23be48178b0b006e140c1fc8571218d01863ca83c507f100de0558b0b006e432a024c7870f121e0c7478ebf0156190c088837306ce370c73f804902be018203bce910dd63ca202ac3c509ee01ea01cc97b009e275a013c027039a22a2013c2a713f500660bd81fa802f0574983400b81860fe2001c245002a1e6400c87510016091405587870f121dec00183f1227e03e2001c0f9002e0fe41e383c500063be200cc751001603f200bc111181e2f841b88bf2800702ac44d8b0b00064d3a005c0ab0032005c0058245002a1e641f8889080331ac405580172a8a1064005821d05be0bac46c8245037a00543aa874f0d4e1e643c4877b07e2401c1ab80130032009c23583bb08122fe2013c6270bfe16ac28484ff029e048400fd11500dd005e12285210156005c02495af00160a6416988d9048a06f43c187890ef61d5493d86b103ea007c31492592b56561c0df8184803f02ac0de80492b5e49ec0fa86b107e20b7c14c82d311b204442048ecf0db21c1400f80272029007e169829900920fc4204803902223b3c16f86d90e0a02acad582eb002a1b0400f87c31a5e13cc82d86270a9e31ea00fc3f1081205d405581bd0382098465885a30046007c05f86df00b500e605595ab2b0e06143648bfb20b5005e88a8016804f02ac0de80150d6207d4ab685ad0a9d005e12280ab002e05c40138127002a2b0c0d4903b149d005e0058027024e1e0c00b80ab048a005456180d3005e27ec9bd8a4c805f466481d8aaa804f002c1d98751002f0b7c175829905a602ac46c8111025e092c6ec80af0d6a0a743e987d50fae1f443f087af0f761fec00b802f193638146f280270252424c06b8dfd096a12f47c38dfe805f044414c824b05a6376435a82eb025e02bc16f80ab11b209b40178367212637d484a8275196d00be46580270252035c25a84bd097e236c7c38e0e802f04441698dd905d604bc057829904960b7c05588d90fe200bc00b826d06e60d9466e8fc704d204a40d3909500ee09d402a8f20802f0444175812f005e0a6412582d31bb202bc16f80ab11b2005c4658f8d1fd204a406b84b5097a3e1c46d401785be02ac088836d1ee63ec484a827505f63752005c24500720444055862308020fe435782310c1a005c3c3800900162cc4125812f058606de1368e168017005c0888d43001607da097c259110d03f608880d981fa036207cc165022100e633986770c8202ac08881c9205600e400680f901b2044201cc1110ce619dc0558641039240ac11a87b50cea19c431e80150eaa1d3c35686ab025e06dc0ff8ee1048200e488a8a0d15b602b4570843105e100e616082010f9a1f942b2934f00721b4418d8ae484830b9c3da82490cb62e9c5ca95dc836f04443da812f05ce059c0558c1b1dea090c32d824104a24d4476c841d036e11ac3828ef708361392120d115002a0f9450680ad083d04be173826f025e0afc1218363072a3b320ffcfe906d63ec20e4c6410cee19cc055811115fa0d641ad81c9046a19c40b086ad224e044457e83c503fe1e541f883771cb907fe0888afd078a02ac12081ff0801090600a800d0f31072611a86770ce204443398afd078a072400a866d087908d615a82950cea19cc33b86410c7a1d5435686ab052e049c64a8d8f07f20b9408880ab002a0d6457e8ed7048208d433c855708f6105211ac11115fa059c05581bd055208d476342b59b1e101c14bcd8f002a1e643568b8c846b08d41f64295815600546c781110ce619dc0b281850cea4d3c3cc4279a3c624ba137c37106ce10a2136c26d06e60d947bf426d9bde0d9c6f141f783ee0dcc67f8dd684b309646ad83651acd09661b9836d1aad002e00b81110016096467f82b71af6))))) (q (q (q (ReplayFast.packedGroup 6 0x19546e9805b0e720e4c025800d008607ec503812f0ef242ac26c84d10c6a188403692d5077a008c0ea808480db000400680c30087016c39c8635025e139c9a7805b0e721b8436d833300860a4ca5f839280870004006805b025e0764273934f09c21e4c3bc8739140e18843aa8393297e010c0ca86e9004601b436983971eb9065637086db0342037435f8195067d076636d86e10666139c9a784e10ef21ce450386212a6e1a941c9808b297e010c2b0902f0535074e5af804f148d068e88a804f16d9060e000875e825f00040fb4085800210246b4405b8f2600040068cd7000204bc02d87670ec61ddc342405b80020214006805b040e051c7b187950c4236240f69008810b000402d80e3025e0034370877f0ef2139c0c193a708ba1adc0ec80851b4d060e3ca877f09aa13843bc86e100b604bc0de800d0286060c31392d526520d342cc81d90d6d060e0de818300021dfc1a5418389ce138406e80e303fe0e5c48185c9092a022c86283550e5d016e0978795001a18840e9877f0ef2060c0d1820500023b6c02d8f8483ff000474c41a38002068c32a41d38002081c0c1c795030504be3ca800d025e374c0e941fb80022c220e9c001025e1e4c3ca800d0caa081c2708f5d222a2cac29c8944825f00340978001001a07ec09c886f00021e5427081d31d3107ee0008cd7001907de437800c83b300042b3815d1be5074e43891150a66148ca9d8b22838f000466b41839ba60032009d03f141900360c183cb0002004c0c184850122071c072800d0f26019488a894503a62a3c5588b2a838f060c006879303ba0196000910480533fbc7fa87011ff1004e0148012804311a42d580650d31004e00087670306121404880e5001a1884010856303b245cc00991050e3244544a28a8f164e071c93840218002079c010876707ba003420641ed8e0206ea0e6c0012295008600081d70041060e00081cd090a024407381f7081e060c24e81e701de25b43b285ef031243242e081ed033a1d6406441838002121404881cd03ee003407280e7040e060c39c8189067a037c00c41f787ce06f20eec719222a013c59541cd800205740af8f6d039a00040af815d1eda003420392d2839b0004006840b1d29060e663818283934d34b199338800b001433e80cd0ec20c9a02bc0012222015c25d8090838b000469b82bd1e1906fe23683b68377000474e41b780022fd40008dd300f61c2c02a41a78002167c3138c6d2c322e0a0d1c001274e117435941a1800202ec05c93a708ba433a0cbc00118e901a609c814300d1061e19c82268303000474d417b80022cba097c0011e9904a6000879c824f000421041219b1e0cda087c4a9021d002e00593310242093c661412184ce10da088d0ab29ed03f618693e6810b0604042818881a7002406940f98c420c9a077c6490c82032424e40d786d20b8a069c8e1228d033635e84a2802b0054377854d0a8a18ba061c6fb133900562dd80150c4a1b94057cdd30ca902ae76c8022814b321c6428c44811f18fc3794045808a19f43ae408d8002399203cc079011a02ec00086570d863a7a046c0791b1e00340008b2f043213847328f4b1c4e394c68080011d32467c0008275138501e66c7800d000201e403dcd170f1e399203cc001001a363c5fa8bf700aa12bc16b800d0f0a1c2a02ace9d1cca0b0c68b401da8ba46e43e1400380aa058c00e8003008a083c05c8023001a08646c780010e22003c0ee83d10845015600e800d0432000c274867d1b1e00043ca809518ee0c441e940038f2a000400e80791b1e003402a8501009a086426c84e306fa083c0cb86f105ae1ae461d876b0006058c1af81db02e6013480196330f86023435891bc80ab01e400e837d001a086402a807b0002363c006823705ae10aa03dc61d102501e610c801d001a01542e787d90b4a190c6c780010a3a1c3c00640558ade1c5c1bf877f2ab6190c687401d9b1e00340008055003a195417c80778d7a1dfc2e8401d80ee4aa400e40779b1e00042134061800212ba02ac0550f2a00343788d8f0002007421183cf0499016e1ba8de680ab00046c7820700aa0f3c00089b280ab363c00080a4806f3a440428f28803300642e0826080030914000402f807e173a00fc5990ac21cea005d33104ca01e2001d0ab0629000600a8799022202ac00a879500020fc4005802f222a000c0b88a4f1476007c4108343038a174c334839905b6161c1f9401f815605c400a8a4f007216dc00f8a0d067a4c0452486891496148c5a79069148e55ac526401f949e0cbc00f4003a22a00bc000800b05be0fc43ca8783000604440558171147604fc1588343057d00be047800107e21e540888027005e208451d402f80020fc43ca80ab005e018c8a98036805f445400083f10f2a1e0c088805502ce05bc2be802e806f11644e2401fa06a0b6a005d1150016007c01b800107e21e5402ac0ab00c605c4088930b22be2a6a01bc00107e21e540888015149e28ec41081c50ba6009c3348a6d00b5007e00f80010f2a0fc40558740803f00041f88795002a007c1dc81ba803f04441418795002a00e44c8919913ad002e3ca81110016007a017c0ab002a29345a08b7102e200ba005c783001600041f88003022202ac0b382b1036e1c0c651836d06e63eca00fd1150675002e0b387870f06) (ReplayFast.packedGroup 6 0x66c17d4397872e1b441c1433fa73e0cfc3bc902e85f74d8c23e42c3828604f40a4832f038e07fc2ee895901a50076377801c85770aec16182fb0e150fb622f80a880df4454037438799c2075c2dd86170aba3d3c1c392e301be0c321e0c5c301510efe1fb83c10a720efa1add115072d07761ad861107da0dc203cc07903b9035e03c80d6804f01e4013440180f2104a00ac079002900e603c8038831b01e40c641cb80f2072a1ffc0790db901be03c806e816701e405943fb80f2382a1fcc0790e3106a603c81a886df01e41b741d180f207421fbc07907ed0e4603c8390873701e41cd413f80f204fa17ac07905e90fce03c872283df01e40f741f380f207ca13bc07904ed06c603c81b0859b01e416643f180f2368a1f7c07911850fb603c8d2287d701e45c842e780f20b9a1f3c079280d0f9603c87b887c301e49bf43df80f24dda1eec07926850f4e03c88c887a301e457143cd80f221a21e3c07910550f1603c8b62878701e459243c180f22d9a1dfc07912a90ef603c8a4a877301e45b543b780f22c9a1dac07913a50e9e03c8b6c874701e45b8439980f22da21cbc07913a10e0e03c89d886f301e44eb437780f228ea1b9c079149d0dc603c8a4886db01e44bd436b80f229421b4c07916550d9e03c879886cb01e44fd436380f226421aec07908190a263f5828900250d6e3ad8770867b190c0fd8895215509e62e4960283f7157401987c2839f01e40e741d380f2483204dc09b015106d61ae84970151027e04f80a882030404291950c834746e40544153836a004a051c53d014607ea096c0790346292a092c317002502b603c84068153445403c80a916b2291c09687ab16c102a603c80a90b12486405640a980f202b431580a90f260492054c079015a0c740a9818d015203fc38692370cba291c0e98b5d0c1e22f445c879316c21d6c9db86cd09f6161422d8e0715b61a8c10d87f50ada18ec1a0871f0ab5054e0a98279015a0c1e30c961e84f301e45ac812d2a222d820a9c079015a14f45ac951102a5074e03c80ad025a2d840c981d30a7a54445ac41d38dde02b20c9c6fb04b9054e3c98b60825b1e4c056c07903a6064c0568a470f32466459d876700f202b40e98193148e466459d86091176454c4e786332076145418382f501f22d7425383ef0aa24b540b940ad80f244545af40a980f214b203ed02f017600cc0964013a22a01e403e80ad002629ca03ec07d237201e43c9835a80fb01e41b1807d034a02a488a892f07860cf418e8ca880fb01e488a89a300fa46e403c83650b8e054c88a8363125e2b7419e831d04f2197c973845f14e64bf426643658a82151c13cc07902a6445456f836304f224bc19e831d0df603fc6a98b0f1b4101f603c911513460d9403c8153222a0d8cb0f861900f90d9603c8153222a0d8c4d1836500fb09e403c911515ba2b6c315879315ca1b440cf8acf02fe2b8403e84310c1649447568d1b0e3a059c680839286cb01e488a853d15be2b6c1b1830f125d0d8e3c9921900f20d6e88a8add00f244544138ae482a701e40a94327807600fc16c427580f21ccc52841d380f2074a110c19906b506de03c8a49009e07ba0abc14703fd03e603c911529f1034e03c839680ef01e407c80770d02034c1168009062215ec13a4077857601dc16c40d380f2034c07cd37d03bd034e03c879900f203e42ee80d3112a1cfc11086810efe13cc2288157036d03e603c87810f31034e2b7864306c6034c30e832681a715bc321836301f2034c2ed436383be1dfc1e6436180f21012018c0312155022e10480950df6320c8c6808a86bf1bec0bc40ef83ea0ccc1494001800203ba1aec00108e5030e00080c280f7000403d4055800201521abc0010ed50d56000899c83cb00040f243538002194a101c001040508a6000822886a300046b7434d80021412096c00102590d2e0008f00868f00046494345800240221a1c0011ec507f600081fc867f000422e433b80021c9a19bc0010c710cd6000849c864700041bc431580023f6209bc001026d0bf60008efc8417000410540d58002035217dc0011e65097e000825e85f3000485642f18002332a177c0011ed907a600081e885db000470942eb80022e3a0efc00103bd0b9e0008d8885cb0004b2f42df80024afa089c00102250b6e000904a85b3000417c42d380023362161c00111150b0600093c8857f000499642bd80024bb215dc0010ca90ade0008c1e856b00045df42ad800231c2154c00118dd0a9e0008c68853b00046d4429b80023a5a14cc00118cd0a5e0008790852b000480242838002402a13ac0011f3109be0008cec84db00048074269800235ca132c0011b5909760008e9e84b30004781409180020242128c0011c4d081e0008206849f0004682424d80023eea125c001186109260008fb8848b00046364243800231aa120c0011d2908de0008e08846b00045fa422780022e7a112c0011741086600082ee841f00041f0420580023e52100c0011a2d07ee0008ce883ef00046c941ed800238fa0ecc001195d06860008e84832b00046d540af80023da2047c0011b3102160008f6a80db000466f4043837600042ea8d6c8083023c15640038086016c09780030081010e02d873904720004006804300da021486180c2810b00040068043015d01b6000800d0086)) (q (ReplayFast.packedGroup 6 0x1bdc8e386a5219a016472383a100c503360578541017603343778e46819b03d405786b1018720d400940bba37202be03e9115015e09dc05d85d70362030c057827701761514a36911507320fc405485291d6a498c2258ea881874d6c89d8382817701bc18e80a90a6e02bc13b807d222a1c3436580bb018604d4035807119c60e0a061d1150196033c7a78398817701f432f81b0815f02a488a830f00de48649658398807b066cb079047224e00f4201407d86d601f413b8417002602bc037831b2ba644d40d88939130d02be03e827706d613f40d88319130e066c823806b0cb101f61b3807d00de175c2a2961f06d606c4896831b06ba52a41d28e67057a3a9c0098693065d01f603e8a6b031606c41b5832b226a261c0cd85c707ce245c07a8a5f0a6204ca055c541015101f6315836680a7172c054402d85b2051401680531d6900b616c812701ca4bec0a280531d66362c73587031d6209ec0164053840e0b6405d812701c2079444a807d1cde301438380531d6d01f644a87010e0a2fa473680538ea21d3c3aa8239015500b617f8e42804b0a1c0a940098c0615aa002c009055a00140168d09004900b6156800504ba4044029817b0ce200b2029c009000a0ab4012c3f3036900162098005004a002403e81b507c2101c029866b0f0a023e11a870a80fb001401284130366165435e80090cca19143c2872521863ce40cb8a07210d014e00484dd0a9202a411282270e160d9a002c201000a0b92016c4c900061c82012c129000b0ab41858211004a1b2c16482ad03b2009400280d700120ab40da802d082605040a5402d8cfa02a41c281410a921324132400583b2009433e802d00120474037800500a606d403e80a90a9213240f68301015d01f6004829a80a7009406b82ac800b009433e82ad05ae0b443c28004804b07640168009004a0ab40dd81b50536014c1c280a90a861bec14a405381520e1408d81410a86014c21a87db0f6601f40ca81f704b62f6203ec4350fb61eccad282470241014e37d8268804b0094156402d855a09c4090402584fe0482004c0090825005605d816c801300541568009008e051c01286ef003a00b433a808109a621b2012c2ad0012051c00a80251a120b7c808817a804b00941b3402d83760b7c80883430e020d12012c2ad0012098c09c8147002a06ec01680250f02014c0d780030af61d4416f4053808e00540789205034e01f2016c5f90eca1c94232812f06860e440f94025808e0aa414b80f10c3e4c44040844d0c7a18fc16f94110df1002600a82ad005a023c04a81bb004a0a5c02983230012498c98840958a020134341827f26220a5c3b2827908cd023e1b3801503760a9c30c854b09e2177400e8090805b005409480150376023c15382ad0c86140413f856f005a030c04a82de8187190c34980958a9204ea016c5010c860dfc2b782ad04fe09c402680150376023c153802d038a58cc93983950a920924380824c811f19fc00a82ad011e190c280804d04fe1d0c9889273214e1524a4a86fb05bd023e3bb80150f2602440dd878105ce0c54009828b2aca014e13482c504b100963928090802b0f6c02981c7002a19ec047858b2bc20ab43c28413004a15743218501009a09c413f9085112a1d0c2de8d33211e02540a080bf2379025686c85a922860bec1ae8240811f005402980250cf60ab422380030db608b4118827f0e862b0c2b88466810b08240a6801d0626034a00ac41300a600941ed867b055a19ac389943b021a1c8425184d90876111c35c80a9010a023c76f80c3057e1dd404a801501a50256189850e811f09bc141847704d9021633d872104de0094335843b0152111c26c867b0e26014c1ed82ad010a3b7c1094085810a58cc1184085857e11dc1a84053804a19ec15682d10876134426c80cd0f0a4d842ae870b0c4a1c2c4ac80d3048900961ed867b004a1f0c228844b001206cc109402587b619ec04a84d9091253dca09945d004a094433582ad05a20d1c1a8846d0cc6099c042824f0826046c0a081830efe014c1148375042d02161a883470cd611b415683530572023c3bf8084811f0ae413395d70f9a1ec4ad2808f02820e12061c2b504960ae415b4095855a103404a812107b60ab433d84e305320cf4163904f09a2387c0618299041a1af406691470b2a03a43bf90870b42436204ac0950be217dc33d840d09c60a6408c86db0d1e000a08cc3db0cf602540668118858f4d84109c00302331c841aa40958cf6103421f83db055a0824116823104fe084c20a80952a1e106405f827921b20b1c43d838902311066156814d07091056156827f04261dfc86c4413870a0ab214cc5f50bde0a62074c5990ac203a424d440d87b619ec15684c90cd65784168945d0d760afc8f6879307d50f6e33d84e7116a114c2de82ad0cd61b3c2c6858b0f0a03241ed82e90dce098c31281a68817126405443eb872207bc28c83a7a22a0e9a129c5ed112a094a156c311011905b60b683668553188414b42a7a22a0faa14cc5fd0e79089615682a708ea0892113c227053211d415444098f0a0aea203c54b0f2619aa202c62102da0a5a14ec76706cd0a6e0ec818108ea0a6a0a5c19508ea0a72091c14b024601ba131c14303b2004c20281bb028e07fc38081811a12098a202cd0104c7094413181a087ef) (q (ReplayFast.packedGroup 6 0x67c01683b707a6205c1da849100261ac4007402d833e44544f583ef0786279440b835b09221e34009842f22dd003600292190bae02a43c9800d0d361a840098939001e4b2c184835a801f00143158063033e171488a83b7001e1c743ab874b14020cbc10d940e801b018c00680690a521b44384400f80c6445403486d103b9003688a851f0e1202c4009893906120e5a002c045009e445400283d1092220d401c80f507cd0016022911500aa00140db80af001a0fd40579115036e02a40278171001e06a492889a10c15003e05491150a4a1cfc1bc838d072606441a08167073a1cb4119806f065e0a1c142869b005a1b2c384400da22a06dc054804f210a003400a934f043606a44478078801b44540318a01033e086c1b44005808a445402a800f00de0bd418e870d0d9600340308171000a086a030c06f222a073c01f827d00c23d7c91f830d03a50186035806123ae077a030c089222a073c148830501ea0fda006c045222a0154054800f00de0bd418e870d0d9648dc34d8061070a00340488291060a0c0c07a8233051601ac1f3806f009e44541bc81910e5a03dc0e983d502ce0e8c2cb8ca0801b0b3c006836680c3081c148830304660a1a007c0a9222a013c007893906f201840318a0106120cbc072812d0432042c253853f12b1018600a8485065e039416c4055a22a013c02a8939013a0de403081b700ce152423f81a880c3484c1d3809d0d6212d4309851923de128422a88e31b020cbc21790550982032c365834900620b6202ac6b10b924454037831d00aa06dc1df851b24124c7c096806300d6444c2a9842f006207840b38ac3079606a40b7807880ab01bc18e9115009e01541d3839b01fe4284297881d02621b2c14880cb0122086c0b84055809e445429d85171b6a10bc21d83790f1a06a2022d03f03a20114302836e808b44540e8915306c61f7403786090c5a02a41e684b5243640ec20040438a8e02a201dc0150192020c14b4031a8ba1cdc018804d0076490484a403ba8ba0134341931129f600c48428209002a0df401d829706761a941f4403ba10a00c43418209010900c6104868328ba013498890850b7a00c2019c14f00dd00c600a873706761d5a017c1df01d6048a00fc1cd046d0056018801f00aa0014018801f064e018406a87930086007c0178297002a05ea017c0050062007c19387390bb5007e03d8595007600c4019800500861d9c022802f0cfa2254059801f06ae421c87d95e0803f076c01788950cfa00fc116827304161af406080c70bfe166c00f84c9011601dc2c9408b8cfa022c26440b3836601ee018803300f501160188033081100ee0188033000a010c0594033a552001401d806100de00c402180b9019a000c27084e709aa094c02285830b3200cc05b850d015202f4190818d048502f62fb85f5187a30fc238848e81771de47c040b980c25952059c5830575023e02681730221021635280c880c302140bd808500c2023c0189337024d023e059808500c2023c06e8739080902ce042817a811f018401880e3010a0374059808f080902ce03080850062010c103822b0c860a5c05d81ac811f176c093408580c2023c06e81b3011e018437080dd000a00ec0a280850086000c68092b104a60c7c2b1877f071e1ada047c061000a00ec0788105011e160c9588895017202f402187790efe40bc70f8e48811f00c4021833e810b033436a406180620154030803100860214047807a810b2254017800480c30184018c031010a05ea04ac2790ead00c60188f67000900c6018809505d207fa04ac1c7010b00c41c2815700861c9404280050bba06cc0628e1f02420e140a4827d013a18dc161408582420e140188005029209f417e4031819e02a4018853700dd00c601880cf0f2602ba034d115078900c628a8031035e021404a857b00d202cc1a582f080d3145401881af012a1014067804300d213bc0878fdc812b021428a8031019e02a40018151019e01a404a40858a2a00c40d78085000609fc68480d0810b1d4420240318dc2010c14c877f006101a63e187430c8500c60348005019e14540a180310f26034a018c6270062430a034c0430bee17c40348f670e16000a034c0bf00d206cc0014069817e17ec37080cf0a2a010c04292b101da0e3c39486d300d2455c06940858bf6033c28a8d1d0c8601341c78084817f17c42fb80430a2a02fc817814c819f0e14090809d00090336104820d000501f61de852306e5010e2f286210c36010c28a80cf00fa0fac057921f08be04f4b0c812080fb1e1402a87850c4201f406640cf8f0a187c31080cd28ba010c28a861b00de595406780a900aa0ce413e827f092d033e29a852b03dd03360668785024d03363c280430c3618842f283850a2a0fac05791ed243e504409c8322815f02a407c852903dd010e05780cb0f0a04a402180cd000a05243cf40cd815e1e14065805480871e1405780cb00860bf4002827d024102ee0a280048167050c00240af8c4202bcb2a80b30f0a0152059c385015f08040ab82ac80fb4cdc0bd406380fa44540318275207e06c2031d11501760e640318277015e146c03740af80c609dc37d911501760e6428c9019015d018e057854100c647b42f293f080c702bc2a080bb0b8a18ac03e80b324c6033487a904d0bca17cc2fd84ad0662) (ReplayFast.packedGroup 6 0x4ec80d803f002a08bcad790950f6e039417080130d420ca410240c1807e000c31080a90182518c84a84f30026129c35087510df609b2060c0050ea6000c34080a1007e005410e809900fe008431080a9037a1ddc3a887930e9a028c25384f307f20b7405291770556103c2b191730836005c0e140a5800a0fe40c2831d05d902862df800301521cdc0578c950eca136c341909503be09fc233407f8152005407280d503bd00fe084804f010a01ac010803f05de075c00286fb022a03ec6c6405182b6062201fc085014a030405481bd00fe00fc0018043010a0294ad380c10e9a188405482e700a202840ef84db0816027c0c240a5800602a40de8001015e04ec3b280a50eca00540de8122807f021400180a9002a06f401f8001015e04ec3b280a50247087c23740a58c4202a4001901b002a08bcad790950c7a1edc37a8144807f1ddc04280a9037a00fc03fc0b50df655b201fc7510006014403f804d007e102a03fc0510ea21d3404280030042506c03f80a184e21aa203fc00507f202a403bc6fb038500860a6804f028e1ddc010814f140e55142674021828e01dc0548621004213cc25485ed0be6051c0a681bd00fe014405a407f8e9a16aa03bc16126b1008601081470eee053403b84cb00ce1d34aa280150e2e016c27c8621037a0eec03f80a1079e4da463e40a1800a18840548137029101fe2ff83d91a7100860a380a50042053c0914021814a05440a38681029a02140358717037a17b426584a900fe01443a687510df616ac20586990042088401f82730141048e0a881470d021ddc0a680850e2e18840548015037a406c27985ff2836019c041807b0c521684091827105964da4ab6873a824702a40ef828d26ca048a0a8c621015217cc0fd84f2814b051c3bb814d010a02a416e814f0ea2281c26786fb014905360a3814d029f058c9ac414d828e05343b380c18eca03020a6c235028e1d443c980a91282053437d8ebc829b028c00a80d50df6004c0a5c6a11d71052603283f8828f06f400080b306b105161708ebc82870b3c1708002828318dc2f280cf0a1a169c873413d81de047209dc5e50bf20a5a09cc53703fd041e0358106826b0144044413389b2113a046c31d011904c60028372825f0c1c1b3412d85660722094c00506e1049e00283f88243004c08ec3170119046e04681a104d6060208cc3ad128d044600a80e50179043e01586ee821b01442d5410ba412003a084c079269d041e072806e820b005407280b682074454002837681ff033417d40f9819a008a040c0890102021a07bc3ed0a1903ce08d90e08147046c05140a182360282078c11b1c7503be08d818680df055403740ed829a01ba035c06b00dd0186030806e80ab0154037409b813601ba072c0e500dd03ae2a5806e81d314fc03740e38a8a01ba070c14100dd03760a3806e81b7052403740d7828a01ba06ac32f00dd034e083806e81a3042403740cf821601ba066c10300dd032e06d806e819304f403740c78b3e419a062c63501dd030e166842c801316bc00440c18e2a05a205fc0a905a5010602082d48003005400040bd802a0f8a05cc015066d02de0548f0e816700540f340af802a0cd2054c0150909028e2368554813b11b4225409988da1142045c46d0899022624d80a8810f125405440858a7602a2041c489015101ee24580a880f310ec0544077887e02a2035c5490151019e24080a880c302740544057890e02a202ac0870151014623080a8809f17240544045a22a0ed201ec6250a7a367c1c54039815241c4037402d8d6202a2015c0a90a9a01ba006c09900dd0016006800506ba1d1a006c005001a003e3c98062801b0034037831d000a445400781a5032200ac01680a900e214dc0d580f7263e0ee405189e4805b00ac006806f001e00e430a831d241200b44f24039a3720012016c16b0b660644830856b00a203dc38e842f2a7e004a015c00f001a001401681d7007200f421d802b037a0eba01ec6170aba1dbc315819f00de0c743129115008a110424880131402482410d873f0d620fbc2ef823921b203cc1e282230e9212c201cc76f0c56067c03780a90a6e00f4022873f0f5200e49ef4045a22a54441e1403d80de02a40d585bb222a00f448b83b6807b14dc3d4802b0073059c217837a805b00140568746801f003c3b7800d00de0c74002862b222a067c016803d241244244f2817d078500b63b780050c56067c00685c5005a066c1f391b9122e00e4054402d800a171425a876f0c56067c007800d00de0c7488a8731078e0ffc3d4873f23561d6c0bb83dd0a6e23fc386830f0d960ed429e8387080602b4406400f800a003c05491b9001e02a4006806f007a066c1f3961301ea030a007c00d00de003c016803daa220d6a016c5b10ede0014315819f0b8a1854006806f063a44540cd83e700724824262803d0785003e006806f0ede0014315819f0b8a1594007871d005a066c1f38917007303d40378537063a44543ad883511fe58e400983b703821c3410d86cb00ad00b630c85370ede18ac0cf831d222a0ffc91b875b0d4223fc009821b061e1c341c98239076a1b2ca5f8f44801f16c40028615001a01bc88a800f0eb615a43b8830f085e1b2c8d383b4801f16c430a90bb22510036002800d20e2186c2a694892432175c31591150df6)))) (q (q (ReplayFast.packedGroup 6 0x77c1518466805f496c017827f052500b601990950d060134227802c806f00cc0188366805b027c016925b0526201c0dc4031800600c2019c033002200da019c01128ba05fc019403780620d9a019c01100620d9c008945d043600c40318013128e00cc221812907620d6a019c01300660ea401240338d06013422783b1008a02ac00e4011806e00441b0824080230154165803d01ca01341048011061a0754066952c80230154171803d01ca013410480110066036c0648ec502b100ce10d803d00aa00dc07282e300b6082402680110d060174ad380590046034c0ac80332c66026202ec89500ba01340fd89cc80bb0134341809480b716a402d80e11d8a02b40fc405b8412013405681168023004407f4059ab4e0dfc8fe403d843600f4090403380d600cc1718ec4806f00dc02ac21b024100de01b803d843603ba01bc05b007a086c44a804d0d0607ec104801300aa136403584d7099603ac02c80990bfe23040b9806300ba076403a8ae7006d0176026868300820674828405581ca0154076405b8436004c02d80e10239016e02a80e500b63b14171806e80b7015401e8895009a07ec10490ab00b6017410781fd069e03e41ae405d81ca0b2c037405b912a013434181fb0412034c02f80d107ca0b2c150835f0d1a0a9202cc0db0241015610d801300aa036c08e405580aa225402686830412016c0b9805900ba01b202dc21b01ca2254096820903f6013401e80550c3a0184855805b06bd01b607282091d8a12dc3a2406181d245cc25391e502e50156072803d112a013434181fb041202649a6806b00aa05cc047805b06be3d3c4a0836680b7039410480c905960f94a9680fc807b00f40d1829c807b016c10d85fd0d06013404c801304121da43b38061042a1e6c1b3803d00fa01b4039807501d6011428f8fee80fb08243b48683009a026402d8061042a086c3b3809306ce1a44009807d00e6076203ec21b002603940758f8105c6049466d82571e3501863b385fd0412179c1b385c5073e1cfc3ab405b8d06013404c876700b60dfc1be90db06cd016e10d85fd0d06013404c801303f6082404986a1112a018458e829f07ae049402d80590d1a3e72030c21b0d06013404c80610f3603c2030c0e500c2036c26c81de80c303947c082e30436039444a812d0236004a02dc0a70046025c9fc4005800a072a028c00507f5013e00283bc807f00145304037800a2612014c00514990096002836c804300141b2401f81e6013c016840b100e1d5a00bc0150285000e0018793002a1dbc0128017158600a439a801f004200dc06a8061020d00de00283f903fe14e41b9868b130a030c1e44021827202a400a811101aa0d3404c401f800a009400b80290e6a2b0c1fc80030f2618840548015037a45dc2e680370be617b42fc85fb094e12a425582e7016a0ccc01f80510042007c16c853701a9014631080a9002a08740118099033202f42d582e1018e05e201fc09f026900de56186210152005405b84eb01ce103c04c8199013e497a014c00507f2000c3c980a9002a06f400080b3015e04ec3b2810503ea00a41588036805300140ff853906e657ac4c24017800a00941fc80030c4202a400a81bd0052039400b8001015e080c3b28037030a04e40844037818a087c06c4017802a00a407395ab004a000c31080a90e6e1ddc3a9874d0ea2061400b805122e600dc27585ed0b56031c0bc82dd059e016a01bc4d3037e17fc04f859f011100a600180a9037a02fc05e80b71e52061476b804b0be617b4254813b0b9a008c05a874d037e06640864025800a0fe40018621015206f40128029017e02f48e68f291dae4254025802302be0282014c005004a0fe40018621015200a4057820300fe06b2014c005004a005407395ab07f2188439b877728c62c2c00b917301410096002801307f2000c3c986210152009405e80bb239a425417386fb003e01f41d58028804b000c054802128c642540d680ae804300141fc80030152005402d8165059e1d440bc95650049000e00280a9002a0084001803707f200fc009808d0596569c85487510386559412a408d800a0304052803f00260fe401b800300420ca400a87930ea2028404286a1011a0b3c10240c1800a0fe401080e901410296010800505ee0fe201fc005006e1cdc01f83f90006008431080150eee1d443c982f7030a029407280e7059e005cad5828f22e6028c04f40a585ee02a400a82d901aa023404280a18df60b02046c6210152028c0df8b02807f00141fc80370006008431080a9002a06f416a82cb0d02054410e803f00d603a40468737013213cc94385ed09521d4c3a880b5051a41ac11d905d0386056c011408d807e0034002813f034100fe00a803f0005010602985c1013100de0018037011a02cc020909501710236002802101b20fe203fd09501b100de002800300420fe401b80d900d6005401fc2cb011900de00283f9015e1d942f785f501520be405981bd0002000c0108621007e2bf42088f29006e3a4422280c4807f02bc3b280a9027606f400080030c42005416a901b043e02e404c803f2a6a0314748403f8c4202a400180af0bde17d417c80b30821000e0108621015200540de8003007e02840608001015e04ec3b2901b01f6087c03f809901720b8406280a481f7188405480030182) (ReplayFast.packedGroup 5 0x1b8c3ab874b0436002499283fd275900060008080800b00040024003825200060018001025d000e00080030c4202a40038017003213c2003c0030e72005400080a9000e037c310800302260a5c00881ac80030004009813d0035000600e83670046000c10d8001002e138426f80df0e72044a013c3b3004d007e1f28102800300740118001003e0d9a011c01b025600541b3801b0a7a0c9401a401b803600b400a8022805b006c075836680470004072801f81721ce4001401b860e0d9c08280030152006639c813a8017014c04d808680130bac00d400789de006416c40018002001c0558192800f0004003800b0026008c03d8009031620e40e8400980f6019c21788390372496c0b3801f001201e4042869d020200fa011c515222a04c481980248017001c0058019000201ec041825e8017091c0774007800e000403d8083003200b40058012800f00b40098001010601ec02b8019000e15745ce944c800f001c016800100d6006400d92b30c7a08fa003c02d000201ac33f8023214e001c11e4023800201ac4038022805b000403d801901060354147401b82ca0e4c0934001800200b400c80650036049a011cac306cd006e1e58366800300cc0118019009600bc01884db01220a7c00d81bf005a0d9c001800112d900c60198023009600bc0168019011647e42ae857101e64e1c31380cb00620b62019c04b09ae15cc045403181aa036c00986a1289a4cc2011c1bf009600bc01182db005a0d9a011c019009600bc016803101e6136c048820d055e1bf431f86c501321574051917302ba57040118403283100c6025802f003200c426d80dd089e4dd41034031809600bc0df801905b2024406a80db041a0abc009863f0c8e193c04c8e4b007615742b883df289a002a017c67b026500b63c9802d00c61454217802f0a7a00c4094402f805e00b40278051065900be0168063085e03ac07181292172013a016c0630a2a0064217913701d6038c016844f013a011c30b85bb03d20c2c06a8013005e00c636885d8805f1a84a608068805b006433d8675005a035400981e3029500b616c82071d7a035c8358288803b14f40c94019885e1a0c0268033212a006401b801d0a2a00b422780eb0a7a00bc195866704fa00c4038830f008900c6840826e805f009402785b900e2115c23c402d803a00dc0198031024e006402180ab00565174031802d065600bc0dd86d102320d6a017c2e30ccd00b60948443009d007600e8036803300dc01681a3005a397c0168683009a02640199095024e010426c84db003215dc29e81b90ea20e0413e8076803308248b6817500320984017827d0502)) (q (ReplayFast.packedGroup 3 0xc0048021031e004400385150a6214a400286ef078200e400b83ed005217942f385e90c02186c07a850b00c6498c64186d10eb64924093877103e21c74013801f0d2e0bccaa54007800600440048021034a005403186d10c221d6c3b894690e1a1c2438e804f063a0494188869b01c61bbc01492490b8a001c09340158f260046004802103d604c2004c0030012502c0984009802a00240084017815618dc2f280f68023033c00885fb01c6538c0a040158006013c00292cb002a000c966800f000612843089209023e4a4a00ac02b03fd004607180cf21e60502004c003063a042a000c0530001000e88a8002800f) (q (ReplayFast.packedGroup 1 0xc03186d10c221d6c1b387710e3a54440028025000e026c015810f0372278c005804b0001001e0018005004a14a4058870900261a6c0068048800b) (ReplayFast.packedGroup 0 0x1115000600043028130800300043b7800e8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32837 : (runProg 6 (evenMask 217) (s32837,get4 s32837 0) p32837).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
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
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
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
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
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
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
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
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h27 h30 h56 h63 h64 h78 h80 h87 h92 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u91 := (R u27 Z1360 27)
  have u31 := (R u63 (R u27 (R u23 Z1590 23) 27) 63)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u23 Z2796 23) 56) 63)
  have u120 := (R u56 Z2840 56)
  have u59 := (R u63 (R u43 (R u27 Z3018 27) 43) 63)
  have u60 := (R u124 Z3052 124)
  have u191 := (R (R u63 (R (R (R (R Z3236 u31 31) u47 47) u55 55) u59 59) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u150 := (R Z3527 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u166 := (R Z3671 u206 206)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s32837 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3845,(R Z7776 u30 30),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5067 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1571 u78 78),(R (R Z6270 u16 16) u80 80),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨Z2329,(R Z7253 u92 92),Z2329,Z2329⟩⟩,⟨⟨Z167,Z4284,Z167,Z167⟩,⟨Z1031,Z5212,Z1031,Z1031⟩,⟨Z1864,Z6638,Z1864,Z1864⟩,⟨(R u113 Z2557 113),(R (R (R Z7350 u16 16) u55 55) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u23 Z320 23),Z4746,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1160 23),Z5466,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2025,Z6906,Z2025,Z2025⟩,⟨(R u56 Z2852 56),(R Z7457 u30 30),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4914 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1343,Z5817,Z1343,Z1343⟩,⟨Z2206,(R (R Z7054 u16 16) u80 80),Z2206,Z2206⟩,⟨(R u128 Z3196 128),(R (R Z7643 u30 30) u92 92),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4028,(R Z7834 u55 55),(R u65 Z32 65)⟩,⟨Z923,(R Z5093 u78 78),Z923,Z923⟩,⟨(R u128 Z1666 128),Z6326,(R u128 Z1666 128),(R u128 Z1666 128)⟩,⟨(R u109 Z2363 109),(R (R Z7295 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z188,Z4432,Z188,Z188⟩,⟨Z1077,Z5262,Z1077,Z1077⟩,⟨(R u45 Z1892 45),Z6762,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 Z2647 56),(R (R (R Z7368 u16 16) u30 30) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z357,Z4773,Z357,Z357⟩,⟨Z1215,Z5603,Z1215,Z1215⟩,⟨Z2056,(R (R Z6928 u16 16) u80 80),Z2056,Z2056⟩,⟨Z2953,Z7520,Z2953,Z2953⟩⟩,⟨⟨(R u107 Z556 107),Z4941,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u27 Z1415 27),(R Z5996 u30 30),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u107 Z2236 107),(R Z7115 u55 55),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3324,(R Z7665 u31 31),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4130 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z985 u87 87),(R Z5142 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1771,Z6474,Z1771,Z1771⟩,⟨(R u113 Z2508 113),(R (R Z7313 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4557,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1108,Z5305,Z1108,Z1108⟩,⟨(R Z1964 u166 166),Z6781,(R Z1964 u166 166),(R Z1964 u166 166)⟩,⟨(R u113 Z2719 113),Z7399,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z389,Z4811,Z389,Z389⟩,⟨Z1254,Z5711,Z1254,Z1254⟩,⟨Z2080,Z6964,Z2080,Z2080⟩,⟨Z2989,Z7567,Z2989,Z2989⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4986,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1494,Z6074,Z1494,Z1494⟩,⟨(R u107 Z2272 107),(R (R Z7183 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3417,(R Z7706 u31 31),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4184 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1002,(R Z5172 u78 78),Z1002,Z1002⟩,⟨(R u107 Z1818 107),(R Z6554 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2525 49),(R (R Z7332 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z285,Z4668,Z285,Z285⟩,⟨Z1133,Z5376,Z1133,Z1133⟩,⟨Z1985,(R Z6843 u92 92),Z1985,Z1985⟩,⟨Z2777,Z7430,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z446 65),Z4870,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1307,Z5759,Z1307,Z1307⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6994 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u45 Z3125 45),(R Z7598 u30 30),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R (R Z693 u16 16) u142 142),Z5024,(R (R Z693 u16 16) u142 142),(R (R Z693 u16 16) u142 142)⟩,⟨Z1516,(R (R Z6236 u16 16) u80 80),Z1516,Z1516⟩,⟨(R u109 Z2313 109),Z7225,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3635,(R (R Z7744 u31 31) u92 92),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R Z7783 u30 30),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5075 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1621 u91 91) u127 127),(R (R (R Z6282 u16 16) u55 55) u80 80),(R (R Z1621 u91 91) u127 127),(R (R Z1621 u91 91) u127 127)⟩,⟨(R u45 Z2333 45),(R Z7259 u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z175,Z4306,Z175,Z175⟩,⟨Z1038,Z5216,Z1038,Z1038⟩,⟨Z1875,Z6694,Z1875,Z1875⟩,⟨(R (R (R Z2600 u55 55) u59 59) u179 179),(R (R (R Z7355 u16 16) u80 80) u92 92),(R (R (R Z2600 u55 55) u59 59) u179 179),(R (R (R Z2600 u55 55) u59 59) u179 179)⟩⟩,⟨⟨Z333,(R Z4753 u78 78),Z333,Z333⟩,⟨(R (R (R (R u23 Z1174 23) u31 31) u55 55) u151 151),Z5473,(R (R (R (R u23 Z1174 23) u31 31) u55 55) u151 151),(R (R (R (R u23 Z1174 23) u31 31) u55 55) u151 151)⟩,⟨Z2035,Z6915,Z2035,Z2035⟩,⟨(R (R (R u56 (R Z2861 u55 55) 56) u64 64) u184 184),(R (R Z7465 u31 31) u55 55),(R (R (R u56 (R Z2861 u55 55) 56) u64 64) u184 184),(R (R (R u56 (R Z2861 u55 55) 56) u64 64) u184 184)⟩⟩,⟨⟨(R Z510 u78 78),Z4921,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1353,Z5838,Z1353,Z1353⟩,⟨(R u43 Z2216 43),(R (R (R Z7059 u16 16) u30 30) u80 80),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u128 Z3200 128),(R Z7648 u92 92),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4062,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z930,(R Z5097 u78 78),Z930,Z930⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6342,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7299 u16 16) u31 31) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z192,Z4450,Z192,Z192⟩,⟨(R Z1090 u87 87),Z5270,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u109 Z1924 109),(R (R Z6767 u16 16) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2664,(R (R Z7377 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨Z365,Z4778,Z365,Z365⟩,⟨(R u56 Z1220 56),Z5611,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u56 Z2061 56),Z6935,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R Z2970 u60 60),(R Z7526 u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z586 u16 16) u140 140),Z4950,(R (R Z586 u16 16) u140 140),(R (R Z586 u16 16) u140 140)⟩,⟨(R u27 Z1421 27),(R Z6018 u55 55),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u107 Z2240 107),(R Z7138 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3328,Z7676,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4150 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z990,(R Z5149 u78 78),Z990,Z990⟩,⟨Z1776,(R Z6494 u92 92),Z1776,Z1776⟩,⟨(R u113 Z2512 113),(R (R (R Z7317 u16 16) u55 55) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z244,Z4562,Z244,Z244⟩,⟨(R (R Z1121 u30 30) u150 150),Z5321,(R (R Z1121 u30 30) u150 150),(R (R Z1121 u30 30) u150 150)⟩,⟨(R Z1969 u166 166),Z6794,(R Z1969 u166 166),(R Z1969 u166 166)⟩,⟨Z2731,Z7405,Z2731,Z2731⟩⟩,⟨⟨Z398,Z4833,Z398,Z398⟩,⟨(R u27 Z1266 27),Z5720,(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨Z2088,(R Z6972 u92 92),Z2088,Z2088⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7574,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u45 Z625 45),Z5006,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1499,(R (R Z6106 u16 16) u80 80),Z1499,Z1499⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7190,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3491,Z7721,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z139,Z4214,Z139,Z139⟩,⟨Z1006,(R Z5181 u78 78),Z1006,Z1006⟩,⟨(R u107 Z1830 107),(R Z6576 u30 30),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2529 49),(R (R Z7336 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z294 u78 78),Z4686,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1137,Z5385,Z1137,Z1137⟩,⟨Z1989,(R Z6850 u30 30),Z1989,Z1989⟩,⟨(R Z2781 u120 120),(R Z7435 u30 30),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z471,Z4881,Z471,Z471⟩,⟨Z1315,Z5766,Z1315,Z1315⟩,⟨(R Z2176 u170 170),(R (R Z7001 u30 30) u31 31),(R Z2176 u170 170),(R Z2176 u170 170)⟩,⟨(R u109 Z3150 109),(R (R Z7602 u30 30) u55 55),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R (R (R Z697 u16 16) u30 30) u142 142),Z5034,(R (R (R Z697 u16 16) u30 30) u142 142),(R (R (R Z697 u16 16) u30 30) u142 142)⟩,⟨Z1547,(R (R Z6246 u16 16) u80 80),Z1547,Z1547⟩,⟨(R u109 Z2317 109),(R Z7230 u31 31),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3661,(R Z7752 u92 92),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3980 u78 78),(R (R Z7791 u30 30) u55 55),(R u65 Z24 65)⟩,⟨Z883,(R Z5080 u78 78),Z883,Z883⟩,⟨Z1625,Z6302,Z1625,Z1625⟩,⟨(R u45 Z2337 45),(R Z7280 u55 55),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z179,Z4334,Z179,Z179⟩,⟨Z1042,Z5238,Z1042,Z1042⟩,⟨Z1882,(R Z6721 u92 92),Z1882,Z1882⟩,⟨(R u113 Z2605 113),(R (R (R (R Z7359 u16 16) u55 55) u80 80) u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4759 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u56 (R u23 Z1205 23) 56),Z5481,(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z2047,(R (R Z6920 u16 16) u80 80),Z2047,Z2047⟩,⟨(R u49 Z2902 49),(R Z7503 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4927,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R Z1357 u92 92),(R (R Z5966 u16 16) u80 80),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2227 107),(R Z7073 u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3209,(R Z7653 u30 30),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4092,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z934,(R Z5118 u78 78),Z934,Z934⟩,⟨Z1742,(R Z6416 u30 30),Z1742,Z1742⟩,⟨(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),(R (R Z7303 u16 16) u80 80),(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176)⟩⟩,⟨⟨(R u1 Z206 1),Z4516,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1095,Z5279,Z1095,Z1095⟩,⟨(R u109 Z1936 109),(R (R (R Z6771 u16 16) u31 31) u80 80),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u124 Z2674 124),(R (R Z7383 u16 16) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R (R Z377 u16 16) u136 136),Z4794,(R (R Z377 u16 16) u136 136),(R (R Z377 u16 16) u136 136)⟩,⟨Z1241,Z5630,Z1241,Z1241⟩,⟨(R u56 Z2065 56),Z6944,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u124 Z2975 124),(R (R Z7531 u30 30) u31 31),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z590 u16 16) u140 140),Z4958,(R (R Z590 u16 16) u140 140),(R (R Z590 u16 16) u140 140)⟩,⟨Z1430,(R (R Z6040 u16 16) u80 80),Z1430,Z1430⟩,⟨(R u43 Z2244 43),(R (R Z7173 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3357,(R Z7690 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,(R Z4164 u78 78),Z88,Z88⟩,⟨Z994,(R Z5155 u78 78),Z994,Z994⟩,⟨Z1781,Z6518,Z1781,Z1781⟩,⟨(R u113 Z2516 113),(R (R (R Z7322 u16 16) u80 80) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z263,Z4570,Z263,Z263⟩,⟨Z1125,Z5347,Z1125,Z1125⟩,⟨Z1975,(R Z6808 u92 92),Z1975,Z1975⟩,⟨(R u56 Z2748 56),(R Z7413 u92 92),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z403 u80 80),Z4854,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1287,Z5733,Z1287,Z1287⟩,⟨(R Z2098 u120 120),Z6978,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7584,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u45 Z634 45),Z5013,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1504,Z6174,Z1504,Z1504⟩,⟨(R u45 Z2300 45),Z7200,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3517,Z7728,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z159,Z4234,Z159,Z159⟩,⟨Z1016,Z5197,Z1016,Z1016⟩,⟨Z1849,(R Z6584 u30 30),Z1849,Z1849⟩,⟨(R u113 Z2549 113),(R (R (R Z7340 u16 16) u55 55) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4733 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1143,Z5435,Z1143,Z1143⟩,⟨Z1993,(R (R Z6885 u16 16) u80 80),Z1993,Z1993⟩,⟨Z2785,(R Z7447 u92 92),Z2785,Z2785⟩⟩,⟨⟨Z483,(R Z4904 u78 78),Z483,Z483⟩,⟨Z1322,Z5774,Z1322,Z1322⟩,⟨Z2196,(R Z7005 u30 30),Z2196,Z2196⟩,⟨(R (R Z3179 u64 64) u190 190),Z7628,(R (R Z3179 u64 64) u190 190),(R (R Z3179 u64 64) u190 190)⟩⟩,⟨⟨(R (R (R Z750 u31 31) u47 47) u143 143),Z5045,(R (R (R Z750 u31 31) u47 47) u143 143),(R (R (R Z750 u31 31) u47 47) u143 143)⟩,⟨Z1554,(R (R (R Z6254 u16 16) u80 80) u92 92),Z1554,Z1554⟩,⟨(R u109 Z2321 109),(R Z7238 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3769,(R Z7757 u92 92),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4010,(R (R Z7812 u31 31) u55 55),(R u65 Z28 65)⟩,⟨Z908,(R Z5086 u78 78),Z908,Z908⟩,⟨(R (R (R (R Z1651 u16 16) u30 30) u64 64) u160 160),(R Z6310 u92 92),(R (R (R (R Z1651 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1651 u16 16) u30 30) u64 64) u160 160)⟩,⟨(R u109 Z2357 109),(R Z7287 u55 55),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z184,Z4351,Z184,Z184⟩,⟨(R u23 Z1056 23),Z5245,(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1887,(R (R Z6748 u16 16) u80 80),Z1887,Z1887⟩,⟨Z2626,(R (R (R Z7364 u16 16) u30 30) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R Z352 u87 87),(R Z4763 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1209 23),Z5494,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u56 Z2052 56),(R (R (R Z6924 u16 16) u31 31) u80 80),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u113 Z2937 113),Z7507,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z542 107),Z4932,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R (R (R u27 Z1383 27) u31 31) u59 59) u155 155),Z5986,(R (R (R (R u27 Z1383 27) u31 31) u59 59) u155 155),(R (R (R (R u27 Z1383 27) u31 31) u59 59) u155 155)⟩,⟨(R u107 Z2232 107),(R Z7098 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u128 (R (R Z3314 u120 120) u127 127) 128),(R (R Z7657 u30 30) u55 55),(R u128 (R (R Z3314 u120 120) u127 127) 128),(R u128 (R (R Z3314 u120 120) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4116,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 (R u23 Z954 23) 27),(R Z5125 u78 78),(R u27 (R u23 Z954 23) 27),(R u27 (R u23 Z954 23) 27)⟩,⟨Z1756,(R Z6458 u30 30),Z1756,Z1756⟩,⟨(R u49 Z2496 49),(R (R Z7308 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4553,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1101,Z5292,Z1101,Z1101⟩,⟨Z1955,(R (R Z6775 u16 16) u80 80),Z1955,Z1955⟩,⟨(R u113 Z2712 113),(R (R (R Z7389 u16 16) u55 55) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z382,Z4805,Z382,Z382⟩,⟨(R (R Z1250 u87 87) u120 120),Z5645,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u56 Z2069 56),Z6959,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u124 Z2985 124),(R Z7544 u31 31),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4981,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R (R (R Z1489 u30 30) u31 31) u157 157),Z6058,(R (R (R Z1489 u30 30) u31 31) u157 157),(R (R (R Z1489 u30 30) u31 31) u157 157)⟩,⟨(R u43 Z2251 43),(R (R Z7177 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3375,(R Z7699 u30 30),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4170 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z998,(R Z5163 u78 78),Z998,Z998⟩,⟨(R u43 Z1792 43),(R Z6542 u92 92),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2521 113),(R (R Z7326 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z272,Z4596,Z272,Z272⟩,⟨Z1129,Z5371,Z1129,Z1129⟩,⟨Z1981,Z6824,Z1981,Z1981⟩,⟨Z2759,(R Z7424 u92 92),Z2759,Z2759⟩⟩,⟨⟨(R u1 Z414 1),Z4862,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1302 u91 91),Z5753,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6988,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3105,(R Z7592 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u109 Z663 109),Z5019,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1509,(R Z6198 u30 30),Z1509,Z1509⟩,⟨(R u45 Z2309 45),Z7216,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3553,(R (R Z7736 u30 30) u92 92),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z163,Z4254,Z163,Z163⟩,⟨Z1022,Z5202,Z1022,Z1022⟩,⟨(R Z1859 u164 164),(R Z6594 u30 30),(R Z1859 u164 164),(R Z1859 u164 164)⟩,⟨(R u113 Z2553 113),(R (R Z7346 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z307,Z4741,Z307,Z307⟩,⟨Z1147,Z5454,Z1147,Z1147⟩,⟨(R (R (R Z2020 u47 47) u55 55) u167 167),(R (R Z6901 u16 16) u80 80),(R (R (R Z2020 u47 47) u55 55) u167 167),(R (R (R Z2020 u47 47) u55 55) u167 167)⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7451 u92 92),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z499,(R Z4910 u78 78),Z499,Z499⟩,⟨Z1339,Z5790,Z1339,Z1339⟩,⟨Z2202,(R Z7012 u31 31),Z2202,Z2202⟩,⟨(R u128 Z3186 128),Z7637,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨(R Z773 u80 80),(R Z5060 u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1566 u78 78),(R (R (R Z6262 u16 16) u31 31) u80 80),(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u109 Z2325 109),Z7246,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3799,(R (R Z7763 u55 55) u92 92),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3847,(R Z7777 u30 30),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5068 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1601,(R (R Z6274 u16 16) u80 80),Z1601,Z1601⟩,⟨(R u45 Z2330 45),(R (R Z7254 u55 55) u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z172,Z4288,Z172,Z172⟩,⟨Z1034,Z5213,Z1034,Z1034⟩,⟨Z1866,Z6658,Z1866,Z1866⟩,⟨(R u113 Z2558 113),(R (R Z7351 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z328,Z4749,Z328,Z328⟩,⟨(R (R (R (R u23 Z1170 23) u31 31) u55 55) u151 151),Z5467,(R (R (R (R u23 Z1170 23) u31 31) u55 55) u151 151),(R (R (R (R u23 Z1170 23) u31 31) u55 55) u151 151)⟩,⟨Z2026,(R Z6907 u92 92),Z2026,Z2026⟩,⟨(R u56 Z2853 56),(R (R Z7458 u30 30) u55 55),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4915 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1350,Z5818,Z1350,Z1350⟩,⟨(R u43 Z2210 43),(R (R Z7055 u16 16) u80 80),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u128 Z3197 128),(R (R Z7644 u31 31) u92 92),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4032,(R Z7837 u55 55),(R u65 Z34 65)⟩,⟨Z924,(R Z5094 u78 78),Z924,Z924⟩,⟨(R (R Z1672 u80 80) u92 92),Z6332,(R (R Z1672 u80 80) u92 92),(R (R Z1672 u80 80) u92 92)⟩,⟨(R Z2381 u78 78),(R (R Z7296 u16 16) u80 80),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z189,Z4434,Z189,Z189⟩,⟨Z1078,Z5263,Z1078,Z1078⟩,⟨(R u45 Z1904 45),(R (R Z6764 u16 16) u80 80),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2652 u60 60),(R (R (R Z7371 u16 16) u31 31) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z359,Z4774,Z359,Z359⟩,⟨(R u56 Z1216 56),Z5608,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2057 56),(R (R Z6930 u16 16) u80 80),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2963,(R (R Z7522 u30 30) u92 92),Z2963,Z2963⟩⟩,⟨⟨(R Z559 u91 91),Z4942,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u27 Z1416 27),Z6006,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u107 Z2237 107),(R Z7125 u55 55),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3325,Z7669,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4132 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z986 u91 91),(R Z5143 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1772,Z6476,Z1772,Z1772⟩,⟨(R u113 Z2509 113),(R (R Z7314 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4558,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1111,Z5314,Z1111,Z1111⟩,⟨(R Z1965 u166 166),(R Z6783 u92 92),(R Z1965 u166 166),(R Z1965 u166 166)⟩,⟨(R u113 Z2720 113),(R Z7401 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z391,Z4827,Z391,Z391⟩,⟨(R u27 Z1255 27),Z5712,(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2082,Z6967,Z2082,Z2082⟩,⟨Z2991,(R Z7568 u92 92),Z2991,Z2991⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4989,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1496,Z6078,Z1496,Z1496⟩,⟨(R u107 Z2273 107),(R (R Z7184 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3418,(R Z7708 u31 31),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4194,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1003,(R Z5173 u78 78),Z1003,Z1003⟩,⟨(R u107 Z1819 107),(R Z6562 u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2526 49),(R (R (R Z7333 u16 16) u80 80) u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z286,Z4673,Z286,Z286⟩,⟨Z1134,Z5377,Z1134,Z1134⟩,⟨Z1986,(R Z6844 u92 92),Z1986,Z1986⟩,⟨Z2778,(R Z7431 u55 55),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z449 65),Z4871,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1309,Z5761,Z1309,Z1309⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6996 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u109 Z3137 109),(R Z7599 u30 30),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R (R Z694 u16 16) u30 30) u142 142),Z5027,(R (R (R Z694 u16 16) u30 30) u142 142),(R (R (R Z694 u16 16) u30 30) u142 142)⟩,⟨Z1517,(R (R Z6238 u16 16) u80 80),Z1517,Z1517⟩,⟨(R u109 Z2314 109),Z7227,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3637,(R (R (R Z7745 u31 31) u55 55) u92 92),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R (R Z7784 u30 30) u55 55),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5077 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1622 u87 87) u127 127),(R (R (R Z6284 u16 16) u55 55) u80 80),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u45 Z2334 45),(R Z7261 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z176,Z4308,Z176,Z176⟩,⟨(R Z1039 u92 92),Z5217,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1876,Z6713,Z1876,Z1876⟩,⟨(R u113 Z2602 113),(R (R (R Z7356 u16 16) u80 80) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z335,(R Z4755 u78 78),Z335,Z335⟩,⟨Z1201,Z5474,Z1201,Z1201⟩,⟨Z2043,(R (R Z6917 u16 16) u80 80),Z2043,Z2043⟩,⟨(R (R (R u56 (R Z2862 u55 55) 56) u64 64) u184 184),(R Z7491 u92 92),(R (R (R u56 (R Z2862 u55 55) 56) u64 64) u184 184),(R (R (R u56 (R Z2862 u55 55) 56) u64 64) u184 184)⟩⟩,⟨⟨(R Z511 u78 78),Z4922,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1354 u92 92),Z5845,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2223 43),(R (R Z7062 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3202,(R (R Z7649 u55 55) u92 92),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4082,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z931,(R Z5100 u78 78),Z931,Z931⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6344,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2435,(R (R Z7300 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z193,Z4452,Z193,Z193⟩,⟨(R Z1091 u87 87),Z5271,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1925 109),(R (R Z6768 u16 16) u80 80),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u124 Z2668 124),(R (R Z7378 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z366,Z4779,Z366,Z366⟩,⟨(R u56 Z1221 56),Z5612,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2062,(R Z6936 u92 92),Z2062,Z2062⟩,⟨Z2971,(R Z7527 u92 92),Z2971,Z2971⟩⟩,⟨⟨(R (R Z587 u16 16) u140 140),Z4955,(R (R Z587 u16 16) u140 140),(R (R Z587 u16 16) u140 140)⟩,⟨Z1424,Z6022,Z1424,Z1424⟩,⟨(R u107 Z2241 107),(R Z7140 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3351,(R Z7679 u55 55),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4152 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z991,(R Z5150 u78 78),Z991,Z991⟩,⟨Z1778,(R Z6498 u30 30),Z1778,Z1778⟩,⟨(R u113 Z2513 113),(R (R Z7318 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z247,Z4564,Z247,Z247⟩,⟨Z1122,Z5322,Z1122,Z1122⟩,⟨Z1970,(R Z6796 u92 92),Z1970,Z1970⟩,⟨Z2734,Z7406,Z2734,Z2734⟩⟩,⟨⟨(R Z400 u80 80),Z4836,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u27 Z1267 27),Z5727,(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2090,(R Z6973 u30 30),Z2090,Z2090⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7576,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u45 Z627 45),Z5007,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1500,(R Z6134 u30 30),Z1500,Z1500⟩,⟨(R u107 Z2277 107),Z7191,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3493,(R Z7724 u55 55),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z141,Z4216,Z141,Z141⟩,⟨Z1007,(R Z5185 u78 78),Z1007,Z1007⟩,⟨Z1833,(R Z6578 u30 30),Z1833,Z1833⟩,⟨(R u49 Z2530 49),(R (R Z7337 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z295 u78 78),Z4688,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1138,Z5403,Z1138,Z1138⟩,⟨Z1990,(R Z6851 u30 30),Z1990,Z1990⟩,⟨(R Z2782 u120 120),Z7440,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z472,Z4889,Z472,Z472⟩,⟨Z1316,Z5768,Z1316,Z1316⟩,⟨(R Z2177 u170 170),(R Z7002 u30 30),(R Z2177 u170 170),(R Z2177 u170 170)⟩,⟨(R u109 Z3151 109),(R Z7603 u30 30),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143),Z5036,(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143),(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1549,(R (R Z6248 u16 16) u80 80),Z1549,Z1549⟩,⟨(R u109 Z2318 109),Z7234,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3665,(R Z7754 u92 92),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3984,(R Z7797 u31 31),(R u65 Z25 65)⟩,⟨Z894,(R Z5081 u78 78),Z894,Z894⟩,⟨(R (R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64) u160 160),Z6304,(R (R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R u45 Z2338 45),Z7281,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z180,Z4336,Z180,Z180⟩,⟨(R u23 Z1044 23),Z5239,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1884,(R Z6722 u30 30),Z1884,Z1884⟩,⟨(R u113 Z2613 113),(R (R (R Z7360 u16 16) u80 80) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4760 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1206 23),Z5483,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2048,(R (R Z6921 u16 16) u80 80),Z2048,Z2048⟩,⟨(R (R Z2916 u59 59) u185 185),(R Z7504 u31 31),(R (R Z2916 u59 59) u185 185),(R (R Z2916 u59 59) u185 185)⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z4928,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R Z1359 u92 92),Z5970,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2228 107),(R Z7086 u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R Z7654 u30 30),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4096,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z936,(R Z5119 u78 78),Z936,Z936⟩,⟨Z1746,Z6450,Z1746,Z1746⟩,⟨(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),(R (R (R Z7304 u16 16) u55 55) u80 80),(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176)⟩⟩,⟨⟨(R u1 Z207 1),Z4528,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1096,Z5280,Z1096,Z1096⟩,⟨Z1939,(R (R Z6772 u16 16) u80 80),Z1939,Z1939⟩,⟨(R Z2677 u120 120),(R (R Z7384 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R (R Z378 u16 16) u136 136),Z4802,(R (R Z378 u16 16) u136 136),(R (R Z378 u16 16) u136 136)⟩,⟨Z1244,Z5632,Z1244,Z1244⟩,⟨(R u56 Z2066 56),Z6947,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u124 Z2976 124),(R (R Z7536 u30 30) u55 55),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z591 u16 16) u140 140),Z4960,(R (R Z591 u16 16) u140 140),(R (R Z591 u16 16) u140 140)⟩,⟨Z1466,Z6042,Z1466,Z1466⟩,⟨(R u43 Z2246 43),(R (R Z7174 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3359,(R Z7692 u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4166 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z995,(R Z5158 u78 78),Z995,Z995⟩,⟨Z1782,Z6526,Z1782,Z1782⟩,⟨(R u113 Z2517 113),(R (R (R Z7323 u16 16) u30 30) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z267,Z4572,Z267,Z267⟩,⟨Z1126,Z5350,Z1126,Z1126⟩,⟨Z1976,(R Z6809 u30 30),Z1976,Z1976⟩,⟨(R u56 Z2749 56),(R Z7414 u30 30),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z404 u80 80),Z4859,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1290,Z5738,Z1290,Z1290⟩,⟨(R Z2099 u120 120),(R Z6979 u55 55),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7586,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R u109 Z657 109),Z5014,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1505,Z6178,Z1505,Z1505⟩,⟨(R u45 Z2301 45),Z7204,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3521,(R Z7730 u55 55),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z160,Z4236,Z160,Z160⟩,⟨Z1018,Z5198,Z1018,Z1018⟩,⟨Z1850,(R Z6586 u30 30),Z1850,Z1850⟩,⟨(R u113 Z2550 113),(R (R Z7341 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4734,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1144,Z5437,Z1144,Z1144⟩,⟨Z1994,Z6889,Z1994,Z1994⟩,⟨(R Z2786 u120 120),(R Z7448 u92 92),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z488,(R Z4905 u78 78),Z488,Z488⟩,⟨Z1323,Z5777,Z1323,Z1323⟩,⟨Z2199,(R (R Z7006 u30 30) u55 55),Z2199,Z2199⟩,⟨(R (R (R Z3181 u30 30) u64 64) u190 190),(R Z7633 u92 92),(R (R (R Z3181 u30 30) u64 64) u190 190),(R (R (R Z3181 u30 30) u64 64) u190 190)⟩⟩,⟨⟨Z764,Z5049,Z764,Z764⟩,⟨Z1556,(R (R (R Z6256 u16 16) u80 80) u92 92),Z1556,Z1556⟩,⟨(R u109 Z2322 109),(R Z7239 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3773,(R Z7759 u92 92),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4012,(R Z7813 u31 31),(R u65 Z29 65)⟩,⟨Z920,(R Z5089 u78 78),Z920,Z920⟩,⟨Z1653,(R Z6312 u92 92),Z1653,Z1653⟩,⟨(R u109 Z2358 109),Z7288,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z185,Z4352,Z185,Z185⟩,⟨(R u23 Z1057 23),Z5258,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1888,(R Z6754 u92 92),Z1888,Z1888⟩,⟨Z2628,(R (R (R Z7365 u16 16) u30 30) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z353,(R Z4766 u78 78),Z353,Z353⟩,⟨(R u56 (R u23 Z1210 23) 56),Z5497,(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z2053,(R (R Z6925 u16 16) u80 80),Z2053,Z2053⟩,⟨Z2942,(R Z7509 u55 55),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z545 107),Z4935,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R (R (R u27 Z1385 27) u31 31) u59 59) u155 155),(R Z5990 u92 92),(R (R (R (R u27 Z1385 27) u31 31) u59 59) u155 155),(R (R (R (R u27 Z1385 27) u31 31) u59 59) u155 155)⟩,⟨(R u107 Z2233 107),(R Z7109 u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3317,(R Z7658 u30 30),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4124 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z972,(R Z5138 u78 78),Z972,Z972⟩,⟨Z1768,(R Z6460 u30 30),Z1768,Z1768⟩,⟨(R u49 Z2505 49),(R (R Z7309 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4554,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1102,Z5293,Z1102,Z1102⟩,⟨Z1956,(R (R (R Z6776 u16 16) u55 55) u80 80),Z1956,Z1956⟩,⟨(R u113 Z2713 113),(R (R Z7390 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z383,Z4806,Z383,Z383⟩,⟨(R (R Z1251 u87 87) u120 120),Z5708,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2076,Z6960,Z2076,Z2076⟩,⟨(R u124 Z2986 124),Z7552,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z613 u80 80),Z4982,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R (R Z1490 u30 30) u31 31) u157 157),(R Z6062 u92 92),(R (R (R Z1490 u30 30) u31 31) u157 157),(R (R (R Z1490 u30 30) u31 31) u157 157)⟩,⟨(R u107 Z2269 107),(R (R (R Z7178 u16 16) u80 80) u92 92),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3378,(R Z7700 u30 30),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4171 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z999,(R Z5166 u78 78),Z999,Z999⟩,⟨(R u43 Z1801 43),(R Z6546 u92 92),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2522,(R (R Z7327 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z276,Z4616,Z276,Z276⟩,⟨Z1130,Z5373,Z1130,Z1130⟩,⟨Z1982,(R Z6826 u55 55),Z1982,Z1982⟩,⟨Z2768,(R Z7425 u30 30),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z434 65),Z4863,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1304 u91 91),Z5754,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6990,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u63 (R u45 Z3108 45) 63),(R Z7593 u92 92),(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨(R u109 Z664 109),Z5021,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1510,Z6206,Z1510,Z1510⟩,⟨(R u45 Z2310 45),(R Z7217 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3613,(R (R Z7737 u30 30) u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z164,Z4256,Z164,Z164⟩,⟨Z1025,Z5203,Z1025,Z1025⟩,⟨(R Z1860 u164 164),(R Z6608 u31 31),(R Z1860 u164 164),(R Z1860 u164 164)⟩,⟨(R u113 Z2554 113),(R (R Z7347 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u23 Z308 23),Z4742,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1149 23),Z5459,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R (R (R Z2021 u47 47) u55 55) u167 167),Z6902,(R (R (R Z2021 u47 47) u55 55) u167 167),(R (R (R Z2021 u47 47) u55 55) u167 167)⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R Z7453 u30 30) u31 31),(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z500,(R Z4911 u78 78),Z500,Z500⟩,⟨Z1340,Z5791,Z1340,Z1340⟩,⟨Z2203,Z7032,Z2203,Z2203⟩,⟨(R u128 Z3188 128),Z7639,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨(R Z774 u80 80),(R Z5063 u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1568 u78 78),(R (R (R Z6264 u16 16) u31 31) u80 80),(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u109 Z2326 109),(R (R Z7248 u30 30) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3817,(R Z7764 u92 92),Z3817,Z3817⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3848,(R (R Z7779 u30 30) u55 55),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5071 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1619 u87 87) u91 91),(R (R Z6278 u16 16) u80 80),(R (R Z1619 u87 87) u91 91),(R (R Z1619 u87 87) u91 91)⟩,⟨(R u45 Z2331 45),(R Z7255 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z173,Z4290,Z173,Z173⟩,⟨(R Z1036 u92 92),Z5214,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1873,(R Z6678 u55 55),Z1873,Z1873⟩,⟨Z2574,(R (R (R (R Z7353 u16 16) u30 30) u80 80) u92 92),Z2574,Z2574⟩⟩,⟨⟨Z330,(R Z4751 u78 78),Z330,Z330⟩,⟨(R (R (R (R u23 Z1172 23) u31 31) u55 55) u151 151),Z5468,(R (R (R (R u23 Z1172 23) u31 31) u55 55) u151 151),(R (R (R (R u23 Z1172 23) u31 31) u55 55) u151 151)⟩,⟨Z2028,(R Z6908 u30 30),Z2028,Z2028⟩,⟨(R u56 Z2856 56),(R Z7459 u30 30),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4916 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1351,Z5823,Z1351,Z1351⟩,⟨(R u43 Z2212 43),(R (R Z7056 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u128 Z3198 128),(R Z7646 u92 92),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨Z35,Z4044,(R Z7843 u55 55),Z35⟩,⟨Z926,(R Z5095 u78 78),Z926,Z926⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6334,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z7297 u16 16) u80 80) u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z190,Z4442,Z190,Z190⟩,⟨Z1088,Z5268,Z1088,Z1088⟩,⟨Z1913,(R (R Z6765 u16 16) u80 80),Z1913,Z1913⟩,⟨(R u124 Z2662 124),(R (R (R Z7373 u16 16) u31 31) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z360,Z4775,Z360,Z360⟩,⟨(R u56 Z1217 56),Z5609,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2058,Z6933,Z2058,Z2058⟩,⟨Z2965,(R (R Z7523 u31 31) u92 92),Z2965,Z2965⟩⟩,⟨⟨Z565,Z4943,Z565,Z565⟩,⟨(R u27 Z1418 27),Z6010,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u107 Z2238 107),(R (R Z7128 u30 30) u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3326,Z7673,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4140 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z988 u87 87) u91 91),(R Z5146 u78 78),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1774,(R Z6482 u55 55),Z1774,Z1774⟩,⟨(R u113 Z2510 113),(R (R Z7315 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4559,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1114,Z5316,Z1114,Z1114⟩,⟨(R Z1966 u166 166),(R Z6784 u30 30),(R Z1966 u166 166),(R Z1966 u166 166)⟩,⟨(R u113 Z2725 113),(R Z7402 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z392,Z4828,Z392,Z392⟩,⟨(R u27 Z1257 27),Z5715,(R u27 Z1257 27),(R u27 Z1257 27)⟩,⟨Z2084,Z6969,Z2084,Z2084⟩,⟨Z2992,(R Z7569 u30 30),Z2992,Z2992⟩⟩,⟨⟨Z618,Z5002,Z618,Z618⟩,⟨Z1497,Z6086,Z1497,Z1497⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R (R Z7185 u16 16) u55 55) u80 80),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3420,(R (R Z7709 u31 31) u55 55),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4196,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1004,(R Z5176 u78 78),Z1004,Z1004⟩,⟨(R u107 Z1827 107),(R (R Z6570 u30 30) u31 31),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2527 49),(R (R (R Z7334 u16 16) u30 30) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z289,Z4675,Z289,Z289⟩,⟨Z1135,Z5380,Z1135,Z1135⟩,⟨Z1987,(R Z6846 u92 92),Z1987,Z1987⟩,⟨Z2779,Z7432,Z2779,Z2779⟩⟩,⟨⟨Z455,Z4874,Z455,Z455⟩,⟨Z1310,Z5762,Z1310,Z1310⟩,⟨Z2155,(R Z6997 u92 92),Z2155,Z2155⟩,⟨(R u109 Z3139 109),(R Z7600 u30 30),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R (R Z695 u16 16) u30 30) u142 142),Z5030,(R (R (R Z695 u16 16) u30 30) u142 142),(R (R (R Z695 u16 16) u30 30) u142 142)⟩,⟨Z1518,(R (R Z6242 u16 16) u80 80),Z1518,Z1518⟩,⟨(R u109 Z2315 109),(R Z7228 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3639,(R Z7748 u92 92),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R Z7787 u30 30),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5078 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1623 u87 87) u91 91) u127 127),(R (R Z6286 u16 16) u80 80),(R (R (R Z1623 u87 87) u91 91) u127 127),(R (R (R Z1623 u87 87) u91 91) u127 127)⟩,⟨(R u45 Z2335 45),(R Z7263 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z177,Z4330,Z177,Z177⟩,⟨(R Z1040 u92 92),Z5220,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1877,(R (R Z6715 u16 16) u80 80),Z1877,Z1877⟩,⟨(R u113 Z2603 113),(R (R (R Z7357 u16 16) u80 80) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z341,(R Z4757 u78 78),Z341,Z341⟩,⟨(R u23 Z1202 23),Z5476,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2044,(R (R Z6918 u16 16) u80 80),Z2044,Z2044⟩,⟨(R (R (R u56 (R Z2864 u55 55) 56) u64 64) u184 184),(R Z7492 u30 30),(R (R (R u56 (R Z2864 u55 55) 56) u64 64) u184 184),(R (R (R u56 (R Z2864 u55 55) 56) u64 64) u184 184)⟩⟩,⟨⟨Z512,Z4924,Z512,Z512⟩,⟨(R Z1355 u92 92),Z5855,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R (R (R u43 Z2225 43) u47 47) u59 59) u171 171),(R (R (R Z7065 u16 16) u55 55) u80 80),(R (R (R (R u43 Z2225 43) u47 47) u59 59) u171 171),(R (R (R (R u43 Z2225 43) u47 47) u59 59) u171 171)⟩,⟨Z3203,(R Z7650 u92 92),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4083,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z932,(R Z5116 u78 78),Z932,Z932⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6354,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R (R Z2456 u47 47) u64 64) u176 176),(R (R Z7301 u16 16) u80 80),(R (R (R Z2456 u47 47) u64 64) u176 176),(R (R (R Z2456 u47 47) u64 64) u176 176)⟩⟩,⟨⟨(R u1 Z195 1),Z4464,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1093,Z5272,Z1093,Z1093⟩,⟨(R u109 Z1930 109),(R (R (R Z6769 u16 16) u80 80) u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u124 Z2669 124),(R (R Z7379 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z369,Z4782,Z369,Z369⟩,⟨Z1238,Z5615,Z1238,Z1238⟩,⟨(R u56 Z2063 56),(R Z6937 u30 30),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R Z2972 u60 60),(R (R Z7528 u55 55) u92 92),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R (R Z588 u16 16) u140 140),Z4956,(R (R Z588 u16 16) u140 140),(R (R Z588 u16 16) u140 140)⟩,⟨Z1425,Z6034,Z1425,Z1425⟩,⟨Z2242,(R (R Z7142 u30 30) u55 55),Z2242,Z2242⟩,⟨Z3352,(R Z7682 u55 55),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4156 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z992,(R Z5151 u78 78),Z992,Z992⟩,⟨Z1779,Z6506,Z1779,Z1779⟩,⟨(R u113 Z2514 113),(R (R Z7320 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z261,Z4566,Z261,Z261⟩,⟨Z1123,Z5325,Z1123,Z1123⟩,⟨Z1972,(R Z6797 u30 30),Z1972,Z1972⟩,⟨(R u56 Z2736 56),Z7409,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z401 u80 80),Z4849,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1279,Z5730,Z1279,Z1279⟩,⟨Z2093,Z6975,Z2093,Z2093⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z7578 u92 92),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u45 Z628 45),Z5010,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1501,(R (R Z6170 u16 16) u80 80),Z1501,Z1501⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z7192 u92 92),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3495,Z7725,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z149,Z4224,Z149,Z149⟩,⟨Z1008,Z5193,Z1008,Z1008⟩,⟨Z1837,(R Z6580 u30 30),Z1837,Z1837⟩,⟨(R u49 Z2531 49),(R (R Z7338 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z296,Z4702,Z296,Z296⟩,⟨Z1140,Z5410,Z1140,Z1140⟩,⟨Z1991,(R (R Z6853 u30 30) u55 55),Z1991,Z1991⟩,⟨(R Z2783 u120 120),Z7442,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z475,Z4892,Z475,Z475⟩,⟨Z1317,Z5769,Z1317,Z1317⟩,⟨(R Z2178 u170 170),(R Z7003 u30 30),(R Z2178 u170 170),(R Z2178 u170 170)⟩,⟨(R Z3153 u127 127),Z7614,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143),Z5037,(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143),(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1550,(R (R Z6250 u16 16) u80 80),Z1550,Z1550⟩,⟨(R u109 Z2319 109),(R Z7235 u55 55),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3756,(R Z7755 u92 92),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4006,(R (R Z7805 u31 31) u55 55),(R u65 Z26 65)⟩,⟨Z906,(R Z5082 u78 78),Z906,Z906⟩,⟨(R (R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64) u160 160),Z6306,(R (R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R u45 Z2339 45),(R Z7284 u55 55),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z181,Z4349,Z181,Z181⟩,⟨(R u23 Z1045 23),Z5241,(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1885,(R (R Z6732 u16 16) u80 80),Z1885,Z1885⟩,⟨(R u113 Z2614 113),(R (R (R (R Z7362 u16 16) u30 30) u31 31) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4761 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1207 23),Z5486,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2049,(R (R (R Z6922 u16 16) u80 80) u92 92),Z2049,Z2049⟩,⟨(R u113 Z2924 113),Z7505,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4929,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u27 Z1362 27),Z5972,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2229 107),(R Z7092 u55 55),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u128 (R u124 Z3303 124) 128),(R Z7655 u30 30),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4102,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u27 (R u23 Z941 23) 27),(R Z5121 u78 78),(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨Z1754,(R Z6454 u92 92),Z1754,Z1754⟩,⟨(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),(R (R Z7305 u16 16) u80 80),(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176)⟩⟩,⟨⟨(R u1 Z213 1),Z4534,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1098,Z5287,Z1098,Z1098⟩,⟨Z1943,(R (R Z6773 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u49 Z2688 49),(R (R (R Z7385 u16 16) u55 55) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u136 136),Z4803,(R (R Z379 u16 16) u136 136),(R (R Z379 u16 16) u136 136)⟩,⟨(R Z1248 u87 87),Z5638,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2067,(R Z6949 u92 92),Z2067,Z2067⟩,⟨(R u124 Z2983 124),(R Z7540 u31 31),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z593,Z4961,Z593,Z593⟩,⟨(R (R (R Z1487 u30 30) u31 31) u157 157),Z6044,(R (R (R Z1487 u30 30) u31 31) u157 157),(R (R (R Z1487 u30 30) u31 31) u157 157)⟩,⟨(R u43 Z2247 43),(R (R Z7175 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3372,(R Z7693 u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4168 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z996,(R Z5159 u78 78),Z996,Z996⟩,⟨Z1784,Z6528,Z1784,Z1784⟩,⟨(R u113 Z2518 113),(R (R (R Z7324 u16 16) u31 31) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z269,Z4582,Z269,Z269⟩,⟨Z1127,Z5363,Z1127,Z1127⟩,⟨Z1979,(R Z6819 u92 92),Z1979,Z1979⟩,⟨(R u56 Z2750 56),Z7419,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z405 u80 80),Z4860,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1299,Z5741,Z1299,Z1299⟩,⟨(R Z2100 u120 120),Z6980,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R (R Z7588 u30 30) u92 92),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u109 Z659 109),Z5015,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1506,Z6186,Z1506,Z1506⟩,⟨(R u45 Z2306 45),(R Z7205 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3524,(R (R (R Z7733 u30 30) u31 31) u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z161,Z4246,Z161,Z161⟩,⟨Z1019,Z5199,Z1019,Z1019⟩,⟨Z1853,(R (R Z6590 u30 30) u55 55),Z1853,Z1853⟩,⟨(R u113 Z2551 113),(R (R (R Z7343 u16 16) u80 80) u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,Z4736,Z300,Z300⟩,⟨Z1145,Z5438,Z1145,Z1145⟩,⟨Z1995,(R Z6892 u30 30),Z1995,Z1995⟩,⟨(R (R Z2834 u120 120) u127 127),(R Z7449 u92 92),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z489,(R Z4906 u78 78),Z489,Z489⟩,⟨Z1327,Z5781,Z1327,Z1327⟩,⟨Z2200,(R Z7007 u30 30),Z2200,Z2200⟩,⟨(R (R (R Z3182 u30 30) u64 64) u190 190),(R Z7634 u30 30),(R (R (R Z3182 u30 30) u64 64) u190 190),(R (R (R Z3182 u30 30) u64 64) u190 190)⟩⟩,⟨⟨Z767,(R Z5057 u78 78),Z767,Z767⟩,⟨Z1558,(R (R (R Z6258 u16 16) u30 30) u80 80),Z1558,Z1558⟩,⟨(R u109 Z2323 109),Z7241,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3793,(R (R Z7760 u55 55) u92 92),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4024,Z7819,(R u65 Z30 65)⟩,⟨Z921,(R Z5091 u78 78),Z921,Z921⟩,⟨(R u128 Z1655 128),(R Z6314 u30 30),(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u109 Z2360 109),(R (R Z7293 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z186,Z4362,Z186,Z186⟩,⟨Z1067,Z5259,Z1067,Z1067⟩,⟨Z1889,Z6757,Z1889,Z1889⟩,⟨(R u56 Z2634 56),(R (R (R Z7366 u16 16) u30 30) u80 80),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z354,Z4769,Z354,Z354⟩,⟨(R u56 (R u23 Z1211 23) 56),Z5501,(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z2054,(R (R Z6926 u16 16) u80 80),Z2054,Z2054⟩,⟨Z2946,(R Z7512 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z547 107),Z4937,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R (R u27 Z1386 27) u31 31) u59 59) u155 155),(R Z5992 u92 92),(R (R (R (R u27 Z1386 27) u31 31) u59 59) u155 155),(R (R (R (R u27 Z1386 27) u31 31) u59 59) u155 155)⟩,⟨(R u107 Z2234 107),(R Z7110 u31 31),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3321,(R Z7662 u31 31),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4126 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z983 u87 87) u91 91),(R Z5139 u78 78),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z1769,Z6466,Z1769,Z1769⟩,⟨(R u113 Z2506 113),(R (R (R Z7310 u16 16) u80 80) u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4555,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1105,Z5298,Z1105,Z1105⟩,⟨Z1959,(R (R Z6777 u16 16) u80 80),Z1959,Z1959⟩,⟨(R u113 Z2714 113),(R (R (R Z7392 u16 16) u55 55) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z385,Z4807,Z385,Z385⟩,⟨(R (R Z1252 u87 87) u120 120),Z5709,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2077,(R Z6961 u92 92),Z2077,Z2077⟩,⟨(R u124 Z2987 124),Z7553,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4983,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R (R Z1492 u31 31) u157 157),(R Z6066 u30 30),(R (R Z1492 u31 31) u157 157),(R (R Z1492 u31 31) u157 157)⟩,⟨(R u107 Z2270 107),(R (R (R Z7179 u16 16) u30 30) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3380,(R (R Z7702 u30 30) u55 55),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4172 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1000,(R Z5167 u78 78),Z1000,Z1000⟩,⟨(R u43 Z1804 43),(R Z6550 u92 92),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2523 49),(R (R Z7328 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z277,Z4652,Z277,Z277⟩,⟨Z1131,Z5374,Z1131,Z1131⟩,⟨Z1983,Z6837,Z1983,Z1983⟩,⟨Z2769,Z7428,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z437 65),Z4866,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1305,Z5755,Z1305,Z1305⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6992 u30 30) u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u45 Z3115 45),(R Z7595 u92 92),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z665 u78 78),Z5022,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1513,Z6218,Z1513,Z1513⟩,⟨(R u45 Z2311 45),(R Z7218 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3632,(R (R (R Z7738 u30 30) u55 55) u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z165,Z4270,Z165,Z165⟩,⟨Z1027,Z5206,Z1027,Z1027⟩,⟨(R Z1862 u164 164),(R (R Z6620 u31 31) u55 55),(R Z1862 u164 164),(R Z1862 u164 164)⟩,⟨(R u113 Z2555 113),(R (R Z7348 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z309,Z4743,Z309,Z309⟩,⟨(R u23 Z1151 23),Z5464,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R (R (R Z2022 u47 47) u55 55) u167 167),Z6904,(R (R (R Z2022 u47 47) u55 55) u167 167),(R (R (R Z2022 u47 47) u55 55) u167 167)⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),(R Z7455 u30 30),(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z501,(R Z4912 u78 78),Z501,Z501⟩,⟨Z1341,Z5797,Z1341,Z1341⟩,⟨Z2204,(R (R Z7037 u16 16) u80 80),Z2204,Z2204⟩,⟨Z3191,(R Z7640 u55 55),Z3191,Z3191⟩⟩,⟨⟨(R Z775 u80 80),(R Z5064 u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1569 u78 78),(R (R Z6266 u16 16) u80 80),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u109 Z2327 109),(R Z7250 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3823,(R (R Z7772 u30 30) u31 31),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3849,(R Z7782 u30 30),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5073 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1620 u87 87) u91 91) u127 127),(R (R Z6280 u16 16) u80 80),(R (R (R Z1620 u87 87) u91 91) u127 127),(R (R (R Z1620 u87 87) u91 91) u127 127)⟩,⟨(R u45 Z2332 45),(R (R Z7257 u30 30) u31 31),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z174,Z4296,Z174,Z174⟩,⟨(R Z1037 u92 92),Z5215,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1874,(R Z6690 u55 55),Z1874,Z1874⟩,⟨(R u49 Z2579 49),(R (R (R (R Z7354 u16 16) u31 31) u80 80) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z331,(R Z4752 u78 78),Z331,Z331⟩,⟨(R (R (R (R u23 Z1173 23) u31 31) u55 55) u151 151),Z5471,(R (R (R (R u23 Z1173 23) u31 31) u55 55) u151 151),(R (R (R (R u23 Z1173 23) u31 31) u55 55) u151 151)⟩,⟨Z2032,Z6913,Z2032,Z2032⟩,⟨(R u56 Z2859 56),(R Z7462 u31 31),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z509,(R Z4919 u78 78),Z509,Z509⟩,⟨Z1352,Z5830,Z1352,Z1352⟩,⟨(R u43 Z2214 43),(R (R (R Z7058 u16 16) u80 80) u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u128 Z3199 128),(R Z7647 u92 92),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4052 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z927,(R Z5096 u78 78),Z927,Z927⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6338 u55 55),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7298 u16 16) u30 30) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z191,Z4444,Z191,Z191⟩,⟨(R Z1089 u87 87),Z5269,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u109 Z1918 109),(R (R Z6766 u16 16) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2663 124),(R (R (R (R Z7374 u16 16) u31 31) u55 55) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z363,Z4776,Z363,Z363⟩,⟨(R u56 Z1219 56),Z5610,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u56 Z2059 56),Z6934,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R Z2968 u60 60),(R Z7525 u92 92),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z579,Z4947,Z579,Z579⟩,⟨(R u27 Z1419 27),Z6012,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u107 Z2239 107),(R (R Z7134 u55 55) u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3327,(R Z7675 u55 55),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4146 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z989,(R Z5148 u78 78),Z989,Z989⟩,⟨Z1775,Z6486,Z1775,Z1775⟩,⟨(R u113 Z2511 113),(R (R Z7316 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4560,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1119 u30 30) u150 150),Z5317,(R (R Z1119 u30 30) u150 150),(R (R Z1119 u30 30) u150 150)⟩,⟨(R Z1967 u166 166),Z6788,(R Z1967 u166 166),(R Z1967 u166 166)⟩,⟨(R u113 Z2726 113),(R Z7403 u31 31),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z395,Z4832,Z395,Z395⟩,⟨(R u27 Z1258 27),Z5719,(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨Z2086,Z6971,Z2086,Z2086⟩,⟨Z2997,Z7571,Z2997,Z2997⟩⟩,⟨⟨(R u45 Z622 45),Z5003,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1498,Z6094,Z1498,Z1498⟩,⟨(R u107 Z2275 107),(R (R Z7186 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3488,Z7716,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4210,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1005,(R Z5178 u78 78),Z1005,Z1005⟩,⟨(R u107 Z1828 107),(R Z6574 u30 30),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2528 49),(R (R (R Z7335 u16 16) u31 31) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z292,Z4676,Z292,Z292⟩,⟨Z1136,Z5382,Z1136,Z1136⟩,⟨Z1988,(R Z6849 u30 30),Z1988,Z1988⟩,⟨Z2780,(R Z7434 u92 92),Z2780,Z2780⟩⟩,⟨⟨Z459,Z4878,Z459,Z459⟩,⟨Z1311,Z5763,Z1311,Z1311⟩,⟨Z2175,(R Z6999 u92 92),Z2175,Z2175⟩,⟨(R u109 Z3141 109),(R Z7601 u30 30),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R (R Z696 u30 30) u142 142),Z5031,(R (R Z696 u30 30) u142 142),(R (R Z696 u30 30) u142 142)⟩,⟨Z1546,(R (R Z6244 u16 16) u80 80),Z1546,Z1546⟩,⟨(R u109 Z2316 109),(R Z7229 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3641,(R Z7750 u92 92),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3976,(R (R Z7788 u30 30) u55 55),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5079 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1624 u87 87) u91 91) u127 127),(R (R Z6288 u16 16) u80 80),(R (R (R Z1624 u87 87) u91 91) u127 127),(R (R (R Z1624 u87 87) u91 91) u127 127)⟩,⟨(R u45 Z2336 45),Z7276,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z178,Z4332,Z178,Z178⟩,⟨(R Z1041 u92 92),Z5237,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1879,Z6719,Z1879,Z1879⟩,⟨(R u113 Z2604 113),(R (R (R Z7358 u16 16) u80 80) u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z344,(R Z4758 u78 78),Z344,Z344⟩,⟨(R u23 Z1203 23),Z5479,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2046,(R (R Z6919 u16 16) u80 80),Z2046,Z2046⟩,⟨(R (R (R u56 (R Z2865 u55 55) 56) u64 64) u184 184),(R Z7502 u92 92),(R (R (R u56 (R Z2865 u55 55) 56) u64 64) u184 184),(R (R (R u56 (R Z2865 u55 55) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u43 Z519 43),Z4926,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1356 u92 92),Z5962,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2226 107),(R (R Z7066 u16 16) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3204,(R (R Z7652 u30 30) u31 31),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4084,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z933,(R Z5117 u78 78),Z933,Z933⟩,⟨Z1731,(R Z6366 u30 30),Z1731,Z1731⟩,⟨(R (R (R Z2457 u16 16) u47 47) u176 176),(R (R Z7302 u16 16) u80 80),(R (R (R Z2457 u16 16) u47 47) u176 176),(R (R (R Z2457 u16 16) u47 47) u176 176)⟩⟩,⟨⟨(R u1 Z200 1),Z4514,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1094 u87 87),Z5275,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u109 Z1931 109),(R (R (R Z6770 u16 16) u30 30) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2670,(R (R Z7381 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z372,Z4789,Z372,Z372⟩,⟨Z1239,Z5627,Z1239,Z1239⟩,⟨Z2064,Z6942,Z2064,Z2064⟩,⟨(R u124 Z2973 124),(R Z7529 u92 92),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z589 u140 140),Z4957,(R Z589 u140 140),(R Z589 u140 140)⟩,⟨Z1427,(R (R Z6038 u16 16) u80 80),Z1427,Z1427⟩,⟨(R u43 Z2243 43),(R (R Z7149 u31 31) u55 55),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3353,Z7683,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z87,(R Z4160 u78 78),Z87,Z87⟩,⟨Z993,(R Z5152 u78 78),Z993,Z993⟩,⟨Z1780,Z6514,Z1780,Z1780⟩,⟨(R u113 Z2515 113),(R (R Z7321 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z262,Z4568,Z262,Z262⟩,⟨Z1124,Z5342,Z1124,Z1124⟩,⟨Z1973,Z6801,Z1973,Z1973⟩,⟨(R u56 Z2745 56),Z7411,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z402,Z4853,Z402,Z402⟩,⟨Z1286,Z5732,Z1286,Z1286⟩,⟨(R Z2096 u120 120),Z6976,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7579 u30 30),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u45 Z633 45),Z5012,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1503,(R (R Z6172 u16 16) u80 80),Z1503,Z1503⟩,⟨(R u45 Z2299 45),(R Z7193 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3496,(R Z7727 u55 55),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z158,Z4228,Z158,Z158⟩,⟨Z1009,Z5195,Z1009,Z1009⟩,⟨Z1838,(R Z6582 u30 30),Z1838,Z1838⟩,⟨(R u49 Z2532 49),(R (R Z7339 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z297 u78 78),Z4704,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1142,Z5433,Z1142,Z1142⟩,⟨Z1992,(R (R Z6860 u31 31) u55 55),Z1992,Z1992⟩,⟨(R Z2784 u120 120),(R (R Z7444 u30 30) u92 92),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z478,Z4896,Z478,Z478⟩,⟨Z1321,Z5772,Z1321,Z1321⟩,⟨Z2195,(R Z7004 u30 30),Z2195,Z2195⟩,⟨Z3158,Z7623,Z3158,Z3158⟩⟩,⟨⟨(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143),Z5042,(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143),(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1552,(R (R Z6252 u16 16) u80 80),Z1552,Z1552⟩,⟨(R u109 Z2320 109),Z7236,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3765,(R (R Z7756 u55 55) u92 92),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4008,(R Z7806 u31 31),(R u65 Z27 65)⟩,⟨Z907,(R Z5083 u78 78),Z907,Z907⟩,⟨(R (R (R (R Z1650 u16 16) u31 31) u64 64) u160 160),Z6308,(R (R (R (R Z1650 u16 16) u31 31) u64 64) u160 160),(R (R (R (R Z1650 u16 16) u31 31) u64 64) u160 160)⟩,⟨(R u109 Z2356 109),Z7285,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z182,Z4350,Z182,Z182⟩,⟨(R u23 Z1046 23),Z5242,(R u23 Z1046 23),(R u23 Z1046 23)⟩,⟨Z1886,Z6736,Z1886,Z1886⟩,⟨(R u113 Z2617 113),(R (R (R Z7363 u16 16) u30 30) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4762 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u56 (R u23 Z1208 23) 56),Z5492,(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z2051,(R (R (R Z6923 u16 16) u30 30) u80 80),Z2051,Z2051⟩,⟨(R u113 Z2928 113),Z7506,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4931,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R (R (R (R u27 Z1382 27) u31 31) u59 59) u155 155),Z5984,(R (R (R (R u27 Z1382 27) u31 31) u59 59) u155 155),(R (R (R (R u27 Z1382 27) u31 31) u59 59) u155 155)⟩,⟨(R u107 Z2230 107),(R Z7097 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u128 (R u124 Z3309 124) 128),(R Z7656 u30 30),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4104,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u27 Z945 27),(R Z5122 u78 78),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1755,(R Z6456 u92 92),Z1755,Z1755⟩,⟨(R Z2483 u80 80),(R (R Z7307 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z221 65),Z4536,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1099,Z5290,Z1099,Z1099⟩,⟨Z1947,(R (R Z6774 u16 16) u80 80),Z1947,Z1947⟩,⟨(R u113 Z2708 113),(R (R Z7388 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z380,Z4804,Z380,Z380⟩,⟨(R (R Z1249 u87 87) u120 120),Z5641,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u56 Z2068 56),(R Z6950 u30 30),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u124 Z2984 124),(R (R Z7543 u31 31) u55 55),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z606,Z4964,Z606,Z606⟩,⟨(R (R (R Z1488 u30 30) u31 31) u157 157),Z6054,(R (R (R Z1488 u30 30) u31 31) u157 157),(R (R (R Z1488 u30 30) u31 31) u157 157)⟩,⟨(R u43 Z2249 43),(R (R Z7176 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3373,(R Z7695 u92 92),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4169 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z997,(R Z5160 u78 78),Z997,Z997⟩,⟨(R u43 Z1789 43),(R (R Z6534 u30 30) u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2519 113),(R (R Z7325 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z270,Z4584,Z270,Z270⟩,⟨Z1128,Z5368,Z1128,Z1128⟩,⟨Z1980,(R Z6820 u30 30),Z1980,Z1980⟩,⟨Z2754,Z7423,Z2754,Z2754⟩⟩,⟨⟨Z406,Z4861,Z406,Z406⟩,⟨(R Z1301 u91 91),Z5745,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R Z2101 u120 120),(R Z6982 u92 92),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z7590 u92 92),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R u109 Z660 109),Z5016,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1507,(R Z6194 u92 92),Z1507,Z1507⟩,⟨(R u45 Z2308 45),Z7215,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3525,(R (R Z7735 u30 30) u92 92),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z162,Z4248,Z162,Z162⟩,⟨Z1021,Z5200,Z1021,Z1021⟩,⟨Z1856,(R (R Z6592 u30 30) u55 55),Z1856,Z1856⟩,⟨(R u113 Z2552 113),(R (R (R Z7344 u16 16) u30 30) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z304,Z4738,Z304,Z304⟩,⟨Z1146,Z5441,Z1146,Z1146⟩,⟨(R (R (R Z2017 u47 47) u55 55) u167 167),Z6895,(R (R (R Z2017 u47 47) u55 55) u167 167),(R (R (R Z2017 u47 47) u55 55) u167 167)⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R Z7450 u55 55) u92 92),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z495,(R Z4908 u78 78),Z495,Z495⟩,⟨Z1338,Z5789,Z1338,Z1338⟩,⟨Z2201,(R Z7010 u31 31),Z2201,Z2201⟩,⟨(R u128 Z3185 128),(R Z7635 u31 31),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨(R Z772 u80 80),(R Z5058 u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1563,(R (R (R Z6260 u16 16) u30 30) u80 80),Z1563,Z1563⟩,⟨(R u109 Z2324 109),Z7244,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3794,(R Z7761 u92 92),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4026,Z7833,(R u65 Z31 65)⟩,⟨Z922,(R Z5092 u78 78),Z922,Z922⟩,⟨(R u128 Z1660 128),(R Z6316 u30 30),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 Z2361 109),(R (R Z7294 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z187,Z4430,Z187,Z187⟩,⟨Z1076,Z5260,Z1076,Z1076⟩,⟨Z1890,Z6758,Z1890,Z1890⟩,⟨(R u56 Z2635 56),(R (R (R (R Z7367 u16 16) u30 30) u55 55) u80 80),(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨Z356,Z4771,Z356,Z356⟩,⟨(R u56 Z1214 56),Z5598,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u56 Z2055 56),(R (R Z6927 u16 16) u80 80),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2952,(R Z7514 u31 31),Z2952,Z2952⟩⟩,⟨⟨(R u107 Z551 107),Z4939,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u27 Z1414 27),(R Z5994 u30 30),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u107 Z2235 107),Z7112,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3322,(R (R Z7664 u31 31) u55 55),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4128 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z984 u87 87) u91 91),(R Z5140 u78 78),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z1770,Z6470,Z1770,Z1770⟩,⟨(R u113 Z2507 113),(R (R (R Z7311 u16 16) u30 30) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4556,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1107,Z5301,Z1107,Z1107⟩,⟨Z1962,Z6779,Z1962,Z1962⟩,⟨(R u113 Z2718 113),(R (R Z7393 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z386,Z4808,Z386,Z386⟩,⟨(R Z1253 u120 120),Z5710,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2079,(R Z6962 u30 30),Z2079,Z2079⟩,⟨(R u124 Z2988 124),(R Z7558 u55 55),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z615 u92 92),Z4985,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1493,(R Z6068 u30 30),Z1493,Z1493⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z7181 u16 16) u80 80),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3415,(R Z7703 u30 30),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4182 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1001,(R Z5170 u78 78),Z1001,Z1001⟩,⟨(R u107 Z1815 107),(R Z6552 u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2524 49),(R (R Z7330 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z283,Z4656,Z283,Z283⟩,⟨Z1132,Z5375,Z1132,Z1132⟩,⟨Z1984,(R (R Z6839 u30 30) u92 92),Z1984,Z1984⟩,⟨Z2770,Z7429,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z440 65),Z4868,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1306 u91 91),Z5756,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6993 u31 31) u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R (R Z7597 u30 30) u31 31),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R (R (R Z692 u16 16) u30 30) u142 142),Z5023,(R (R (R Z692 u16 16) u30 30) u142 142),(R (R (R Z692 u16 16) u30 30) u142 142)⟩,⟨Z1514,(R (R Z6234 u16 16) u80 80),Z1514,Z1514⟩,⟨(R (R (R u45 Z2312 45) u47 47) u173 173),Z7223,(R (R (R u45 Z2312 45) u47 47) u173 173),(R (R (R u45 Z2312 45) u47 47) u173 173)⟩,⟨Z3633,(R (R Z7739 u30 30) u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z166,Z4276,Z166,Z166⟩,⟨Z1028,Z5209,Z1028,Z1028⟩,⟨(R Z1863 u164 164),Z6630,(R Z1863 u164 164),(R Z1863 u164 164)⟩,⟨(R u113 Z2556 113),(R (R Z7349 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u23 Z310 23),Z4745,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1154 23),Z5465,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2023,Z6905,Z2023,Z2023⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z7456 u30 30),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z505,(R Z4913 u78 78),Z505,Z505⟩,⟨Z1342,Z5809,Z1342,Z1342⟩,⟨Z2205,(R (R Z7053 u16 16) u80 80),Z2205,Z2205⟩,⟨(R u128 Z3195 128),Z7641,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z776,(R Z5066 u78 78),Z776,Z776⟩,⟨(R Z1570 u78 78),(R (R Z6268 u16 16) u80 80),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u109 Z2328 109),(R Z7251 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3842,(R (R (R Z7773 u30 30) u31 31) u55 55),Z3842,Z3842⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32837 ok32837)
