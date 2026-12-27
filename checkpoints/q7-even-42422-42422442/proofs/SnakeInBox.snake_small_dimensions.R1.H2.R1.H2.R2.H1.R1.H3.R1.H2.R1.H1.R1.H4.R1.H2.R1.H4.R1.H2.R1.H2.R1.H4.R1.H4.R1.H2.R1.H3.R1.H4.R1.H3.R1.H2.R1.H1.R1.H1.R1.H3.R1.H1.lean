import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s28683 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277173) (lf 57349) (lf 57349)) (node (lf 57727649128457) (lf 8264979098121896673304) (lf 57727649128457) (lf 57727649128457)) (node (lf 1646665) (lf 122606552842276) (lf 1646665) (lf 1646665)) (node (lf 16846282987) (lf 8781713118765142343716) (lf 16846282987) (lf 16846282987))) (node (node (lf 92918464454789) (lf 89620801880094) (lf 92918464454789) (lf 92918464454789)) (node (lf 129754184655018) (lf 8265042151815214858270) (lf 129754184655018) (lf 129754184655018)) (node (lf 8781650092016033906830) (lf 792708304966385672) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662549) (lf 1062942977796046890) (lf 16443662549) (lf 16443662549))) (node (node (lf 1243006692703223812) (lf 954876383787122766) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 34638441930791) (lf 7379562415175108132908) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777865) (lf 91263491948556) (lf 1777865) (lf 1777865)) (node (lf 8658083937) (lf 1153025966801928248) (lf 8658083937) (lf 8658083937))) (node (node (lf 105014031999119) (lf 900825488254632000) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216672815) (lf 1144014369366966326) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990887) (lf 8707655914397899292686) (lf 1990887) (lf 1990887)) (lf 3359023))) (node (node (node (lf 1597579) (lf 3506559) (lf 1597579) (lf 1597579)) (node (lf 1044931881915957384) (lf 1144026465739718680) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 119310502109321) (lf 792708304429219848) (lf 119310502109321) (lf 119310502109321)) (node (lf 130307430383788) (lf 8560081975002093977638) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 5033517067) (lf 878307491996762156) (lf 5033517067) (lf 5033517067)) (node (lf 61027123585067) (lf 7600833269868454576168) (lf 61027123585067) (lf 61027123585067)) (node (lf 8265082710607389065360) (lf 1152996279987929096) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17249001717) (lf 855780690384846896) (lf 17249001717) (lf 17249001717))) (node (node (lf 2080579607) (lf 864774701003046936) (lf 2080579607) (lf 2080579607)) (node (lf 1405158271937331240) (lf 9371873825534146887724) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1728667) (lf 1062942977795899404) (lf 1728667) (lf 1728667)) (node (lf 3252619) (lf 1153029265336860732) (lf 3252619) (lf 3252619))) (node (node (lf 1400995) (lf 123154967003232) (lf 1400995) (lf 1400995)) (node (lf 1144019871287689374) (lf 927853686309896256) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7315693637) (lf 765693304271880212) (lf 7315693637) (lf 7315693637)) (lf 3178813))) (node (node (node (lf 11074183301) (lf 13087408252) (lf 11074183301) (lf 11074183301)) (node (lf 1053936882281627786) (lf 6862963501421172195358) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15772278987) (lf 6125057697579801018376) (lf 15772278987) (lf 15772278987)) (node (lf 7449976913) (lf 1062940778772791334) (lf 7449976913) (lf 7449976913))) (node (node (lf 9961593105863866925062) (lf 116561319460910) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 4362477609) (lf 8264979106917989695528) (lf 4362477609) (lf 4362477609)) (node (lf 9003002018649834406036) (lf 8560226073697495678984) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114816747) (lf 9445588746434104508464) (lf 17114816747) (lf 17114816747))) (node (node (lf 3825410069) (lf 927828394321231902) (lf 3825410069) (lf 3825410069)) (node (lf 138001260109995) (lf 105561438289966) (lf 138001260109995) (lf 138001260109995)) (node (lf 778319) (lf 140746078748684) (lf 778319) (lf 778319)) (node (lf 3326221) (lf 9445777905315035807806) (lf 3326221) (lf 3326221))) (node (node (lf 30239724199943) (lf 6862945483724127797272) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953567408) (lf 9371954905720602493000) (lf 12953567408) (lf 12953567408)) (node (lf 7449944167) (lf 765702100364902436) (lf 7449944167) (lf 7449944167)) (lf 3391829))) (node (node (node (lf 7305658333200028598407) (lf 107212585271320) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926672416805) (lf 6863008537417445982238) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535523106831) (lf 7674593206973476683784) (lf 44535523106831) (lf 44535523106831)) (node (lf 7047094321) (lf 801734196187250730) (lf 7047094321) (lf 7047094321))) (node (node (lf 114910844559497) (lf 112163273834560) (lf 114910844559497) (lf 114910844559497)) (node (lf 12282388627) (lf 864785690750468140) (lf 12282388627) (lf 12282388627)) (node (lf 2023575) (lf 747687700647411724) (lf 2023575) (lf 2023575)) (node (lf 115457138711704186634616894) (lf 8707718984583891894322) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1532059) (lf 112161729937452) (lf 1532059) (lf 1532059)) (node (lf 35738356244527) (lf 7084387493895012302902) (lf 35738356244527) (lf 35738356244527)) (node (lf 1153045214564909264) (lf 1062963868517138444) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3195173)) (node (node (lf 22542605918217) (lf 837753097467314200) (lf 22542605918217) (lf 22542605918217)) (node (lf 125907840344261) (lf 936823494854443016) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047028777) (lf 1062939679261130788) (lf 7047028777) (lf 7047028777)) (lf 3228003)))) (node (node (node (node (lf 155659) (lf 3187075) (lf 155659) (lf 155659)) (node (lf 128104447402149) (lf 918839887300919320) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259970569) (lf 122606955495466) (lf 57729259970569) (lf 57729259970569)) (node (lf 15772246187) (lf 765703200144965670) (lf 15772246187) (lf 15772246187))) (node (node (lf 110511187435657) (lf 878296496611885096) (lf 110511187435657) (lf 110511187435657)) (node (lf 34637904994347) (lf 112160790249502) (lf 34637904994347) (lf 34637904994347)) (node (lf 6510223439) (lf 8707655911099364409352) (lf 6510223439) (lf 6510223439)) (node (lf 2023543) (lf 7231979454286396899370) (lf 2023543) (lf 2023543))) (node (node (lf 10268876947) (lf 1008922877850550356) (lf 10268876947) (lf 10268876947)) (node (lf 105015642742935) (lf 8265006130714777223212) (lf 105015642742935) (lf 105015642742935)) (node (lf 680011) (lf 1044926379994693644) (lf 680011) (lf 680011)) (node (lf 8658067521) (lf 1153051255569743928) (lf 8658067521) (lf 8658067521))) (node (node (lf 999903581552427150) (lf 1008911879311720512) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115691405471) (lf 7600959380553625829434) (lf 106115691405471) (lf 106115691405471)) (node (lf 1925315) (lf 1071934784022183950) (lf 1925315) (lf 1925315)) (lf 3309873))) (node (node (node (lf 872488965) (lf 107212585435160) (lf 872488965) (lf 872488965)) (node (lf 58827831877675) (lf 1143997876692549656) (lf 58827831877675) (lf 58827831877675)) (node (lf 128107132035209) (lf 882780298318807048) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449731119) (lf 8781451911086266007590) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624500363) (lf 954857689941966892) (lf 13624500363) (lf 13624500363)) (node (lf 61026049777679) (lf 9371720700947792756776) (lf 61026049777679) (lf 61026049777679)) (node (lf 696403) (lf 1044909887320457224) (lf 696403) (lf 696403)) (node (lf 16443580633) (lf 1098975073886732336) (lf 16443580633) (lf 16443580633))) (node (node (lf 10671562903) (lf 954846693550620696) (lf 10671562903) (lf 10671562903)) (node (lf 34638710399027) (lf 1144008871808827436) (lf 34638710399027) (lf 34638710399027)) (node (lf 9224371956932425629850) (lf 96761050169356) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3383707) (lf 1153035862406725692) (lf 3383707) (lf 3383707))) (node (node (lf 10773348923201055662114) (lf 6346391613663047041048) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 35738356260921) (lf 1144026468424073280) (lf 35738356260921) (lf 35738356260921)) (node (lf 6778560549) (lf 1062930883168141332) (lf 6778560549) (lf 6778560549)) (lf 3350935))) (node (node (node (lf 1006706695) (lf 878296495538143256) (lf 1006706695) (lf 1006706695)) (node (lf 26941055131685) (lf 7600833264370896437278) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871749) (lf 738665109706276872) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449944113) (lf 8781505954281794551846) (lf 7449944113) (lf 7449944113))) (node (node (lf 113809185431687) (lf 864791194952532022) (lf 113809185431687) (lf 113809185431687)) (node (lf 106114751766673) (lf 7600923341861002149928) (lf 106114751766673) (lf 106114751766673)) (node (lf 729111) (lf 9445669789237164769288) (lf 729111) (lf 729111)) (node (lf 1144052310303654074) (lf 8781587024572645507120) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 84628054252196339615170568) (lf 1144001176435408926) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1126004372998013082) (lf 116561923440686) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1827023) (lf 127550328635404) (lf 1827023) (lf 1827023)) (node (lf 3293455) (lf 9445795923012080205892) (lf 3293455) (lf 3293455))) (node (node (lf 88859811120682653817520134) (lf 756688308603781144) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17181450416) (lf 116561923768404) (lf 17181450416) (lf 17181450416)) (node (lf 16040927463) (lf 8560054952304818077732) (lf 16040927463) (lf 16040927463)) (lf 3424599))) (node (node (node (lf 9740205143286557491204) (lf 878296495940796446) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 33538124849165) (lf 9371765731446508404766) (lf 33538124849165) (lf 33538124849165)) (node (lf 100948774286038799349235726) (lf 9445480638052814864392) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13577380159482652917808) (lf 93462515351594) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 114361021636750) (lf 105564056027200) (lf 114361021636750) (lf 114361021636750)) (node (lf 8929061901273685835922) (lf 1144008871808188460) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5973385289) (lf 90163711868940) (lf 5973385289) (lf 5973385289)) (node (lf 141304358953151) (lf 104457765879864) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12550627475) (lf 102264245534766) (lf 12550627475) (lf 12550627475)) (node (lf 35738356211743) (lf 918839889314185270) (lf 35738356211743) (lf 35738356211743)) (node (lf 827427) (lf 1071986461069115404) (lf 827427) (lf 827427)) (lf 3162407)) (node (node (lf 57727649128487) (lf 954846689523777560) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412634141899923931268) (lf 116009482878988) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241481) (lf 936838887815741476) (lf 15638241481) (lf 15638241481)) (lf 3342697)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 97318121808009) (lf 864774699660869656) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595147973) (lf 129756532932668) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429788191944845590572) (lf 8707628905994274553894) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7379454313395251101828) (lf 1008898686447255592) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26941189316623) (lf 9371954882630858309662) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858316945) (lf 7010564463514253410312) (lf 114912858316945) (lf 114912858316945)) (node (lf 2089207) (lf 9445588743135569625130) (lf 2089207) (lf 2089207))) (node (node (lf 10268876933) (lf 1144037463741677664) (lf 10268876933) (lf 10268876933)) (node (lf 1107986125593821334) (lf 7600959372857044434988) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810643) (lf 792726996127137804) (lf 1810643) (lf 1810643)) (node (lf 17249067201) (lf 1044939574134423612) (lf 17249067201) (lf 17249067201))) (node (node (lf 6510092319) (lf 1008916277358231624) (lf 6510092319) (lf 6510092319)) (node (lf 140200686117023) (lf 1144026468021420090) (lf 140200686117023) (lf 140200686117023)) (node (lf 1597603) (lf 1062927584633257998) (lf 1597603) (lf 1597603)) (lf 3424567))) (node (node (node (lf 1409392645) (lf 107213927612460) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532266470469812234) (lf 6862945487022662680606) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560262138234951729288) (lf 1152996279987568648) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1144045712696983758) (lf 1062940778772758566) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1206988890263601156) (lf 94568939749420) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 91277957943849737030778894) (lf 927833887449923624) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1728659) (lf 1152996279987961864) (lf 1728659) (lf 1728659)) (node (lf 140753999134936) (lf 936845484885508144) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 12282159251) (lf 756691608480841758) (lf 12282159251) (lf 12282159251)) (node (lf 67624059232299) (lf 1008906378532012078) (lf 67624059232299) (lf 67624059232299)) (node (lf 8389369941) (lf 1153018270220419084) (lf 8389369941) (lf 8389369941)) (node (lf 3260681) (lf 1071986461069115452) (lf 3260681) (lf 3260681))) (node (node (lf 11611218085) (lf 7379409281792660979736) (lf 11611218085) (lf 11611218085)) (node (lf 35738222010417) (lf 954868682440998976) (lf 35738222010417) (lf 35738222010417)) (node (lf 15638241445) (lf 747687701855387684) (lf 15638241445) (lf 15638241445)) (lf 3195205))) (node (node (node (lf 10134560903) (lf 878304192119652376) (lf 10134560903) (lf 10134560903)) (node (lf 33538124898341) (lf 9371720695450234617886) (lf 33538124898341) (lf 33538124898341)) (node (lf 130306960629957) (lf 8707601867903835865096) (lf 130306960629957) (lf 130306960629957)) (node (lf 8657936489) (lf 8781713119864653971494) (lf 8657936489) (lf 8657936489))) (node (node (lf 711647915559436422) (lf 1008913531129298998) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 105564995944592) (lf 9371810772940340330536) (lf 105564995944592) (lf 105564995944592)) (node (lf 1777863) (lf 738668406630367244) (lf 1777863) (lf 1777863)) (node (lf 70926889361469) (lf 9445795912016963928112) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 118757524684948) (lf 927833891879370792) (lf 118757524684948) (lf 118757524684948)) (node (lf 68723570860077) (lf 954876376337989678) (lf 68723570860077) (lf 68723570860077)) (node (lf 8657838161) (lf 140746078781452) (lf 8657838161) (lf 8657838161)) (node (lf 3293461) (lf 9445795929609149972560) (lf 3293461) (lf 3293461))) (node (node (lf 819747502366670982) (lf 7084324427007554584600) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1630403) (lf 139651667968124) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 792723698129174564) (lf 16040911047) (lf 16040911047)) (lf 3318163))) (node (node (node (lf 9740205152083657170948) (lf 878304192522305566) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 90673421238059478307651620) (lf 9371783745845017919518) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912858300559) (lf 765686707470549000) (lf 114912858300559) (lf 114912858300559)) (node (lf 16443662515) (lf 1044928579018096682) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 1008916280780783688) (lf 10134659219) (lf 10134659219)) (node (lf 16443023509) (lf 918834391084875820) (lf 16443023509) (lf 16443023509)) (node (lf 5973286937) (lf 936838887815544844) (lf 5973286937) (lf 5973286937)) (node (lf 9445881521099733975230) (lf 129749620326456) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14765211796) (lf 9664692270) (lf 14765211796) (lf 14765211796)) (node (lf 69823350956063) (lf 864791192335286326) (lf 69823350956063) (lf 69823350956063)) (node (lf 942147) (lf 747675607227482126) (lf 942147) (lf 942147)) (lf 3309863)) (node (node (lf 31339370061861) (lf 7084369463003828371480) (lf 31339370061861) (lf 31339370061861)) (node (lf 5302198343) (lf 122607358050316) (lf 5302198343) (lf 5302198343)) (node (lf 1925227) (lf 1153011673150750756) (lf 1925227) (lf 1925227)) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 792726454291169416) (lf 927853683625541656) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 119311039013061) (lf 140752454680636) (lf 119311039013061) (lf 119311039013061)) (node (lf 130307833233580) (lf 792724797640802342) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1138699) (lf 878301994438541356) (lf 1138699) (lf 1138699)) (node (lf 61026184060943) (lf 6862963506918730334248) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912724066449) (lf 936823494652919816) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577880247) (lf 9445795908718429044778) (lf 16577880247) (lf 16577880247))) (node (node (lf 14295408773) (lf 774702708455473176) (lf 14295408773) (lf 14295408773)) (node (lf 35737953558553) (lf 1008918478260535340) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056415) (lf 855777391849848844) (lf 2056415) (lf 2056415)) (node (lf 3162371) (lf 936856480001851452) (lf 3162371) (lf 3162371))) (node (node (lf 352291) (lf 13691388028) (lf 352291) (lf 352291)) (node (lf 140200551833759) (lf 1144016568390221882) (lf 140200551833759) (lf 140200551833759)) (node (lf 7852597349) (lf 9445588727742406836238) (lf 7852597349) (lf 7852597349)) (lf 3277113))) (node (node (node (lf 4630814725) (lf 107215269789760) (lf 4630814725) (lf 4630814725)) (node (lf 129204227498123) (lf 756691607138664478) (lf 129204227498123) (lf 129204227498123)) (node (lf 7181295691) (lf 6272559592575707807752) (lf 7181295691) (lf 7181295691)) (node (lf 139654017630414) (lf 855775192826740774) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1171471) (lf 107214597963822) (lf 1171471) (lf 1171471)) (node (lf 35737416622121) (lf 7084369471799921393704) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762089264516544363790356) (lf 8781505937789120135176) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523849851) (lf 1153018270220517424) (lf 8523849851) (lf 8523849851))) (node (node (lf 6715326495144419672198) (lf 837756401773658142) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015911276715) (lf 1144016568389681198) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832804045) (lf 107756703383564) (lf 14832804045) (lf 14832804045)) (node (lf 3195149) (lf 1153055653616320572) (lf 3195149) (lf 3195149))) (node (node (lf 15369347237) (lf 8264852997332330070040) (lf 15369347237) (lf 15369347237)) (node (lf 4362543153) (lf 927853686846767176) (lf 4362543153) (lf 4362543153)) (node (lf 16443547845) (lf 8707610890496253411364) (lf 16443547845) (lf 16443547845)) (lf 3424585))) (node (node (node (lf 11208351879) (lf 927848735823216664) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723179) (lf 112160789610526) (lf 59927477723179) (lf 59927477723179)) (node (lf 1062970472298815690) (lf 6567788562548890320904) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 8657936433) (lf 792726996932493354) (lf 8657936433) (lf 8657936433))) (node (node (lf 927828394254614662) (lf 927848738104918074) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11289668611578869858322) (lf 1008898683830009896) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1827015) (lf 1062927584632881164) (lf 1827015) (lf 1827015)) (node (lf 114852675792889672658288700) (lf 1062947375842558002) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3959676955) (lf 819749699845537836) (lf 3959676955) (lf 3959676955)) (node (lf 1423205656265465914) (lf 1144030862041055278) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 9445746397716005191888) (lf 1062953972912341004) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3473695)) (node (node (lf 1035927981061849222) (lf 7822194189957278826520) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 11953940559313576148996) (lf 9371954912317672259668) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266164902) (lf 9445525689442251440164) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473761))) (node (node (node (lf 92919001325703) (lf 112163273555998) (lf 92919001325703) (lf 92919001325703)) (node (lf 130303739125925) (lf 8265006123018195828766) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092566125297862) (lf 8560054936911655288840) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007157) (lf 855777391849996330) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 116561924350036) (lf 12013756563) (lf 12013756563)) (node (lf 16375906452) (lf 918836590108164140) (lf 16375906452) (lf 16375906452)) (node (lf 14564368537) (lf 1153011673150554124) (lf 14564368537) (lf 14564368537)) (node (lf 2105473) (lf 1044939574134423608) (lf 2105473) (lf 2105473))) (node (node (lf 1302559) (lf 1008906381753581622) (lf 1302559) (lf 1302559)) (node (lf 34638576082975) (lf 112162400862262) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990885) (lf 9445480641351349747726) (lf 1990885) (lf 1990885)) (lf 3244331)) (node (node (lf 57728185999397) (lf 7084387477402337886232) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503843527) (lf 129757338238988) (lf 15503843527) (lf 15503843527)) (node (lf 16040960235) (lf 9445588739837034741796) (lf 16040960235) (lf 16040960235)) (lf 3482023))))) (node (node (node (node (node (lf 90117) (lf 3309941) (lf 90117) (lf 90117)) (node (lf 57728185999369) (lf 837753101896597528) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259987013) (lf 1062965521542905892) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 9445795905419894161444) (lf 16040943819) (lf 16040943819))) (node (node (lf 110510650499205) (lf 107212987924510) (lf 110510650499205) (lf 110510650499205)) (node (lf 129753983303844) (lf 927853684028194846) (lf 129753983303844) (lf 129753983303844)) (node (lf 1712209) (lf 792708305234821128) (lf 1712209) (lf 1712209)) (node (lf 2007283) (lf 1071950177185005610) (lf 2007283) (lf 2007283))) (node (node (lf 10182981044251920580612) (lf 1008919579315667022) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93696104730989123407757334) (lf 918839888643096620) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564270233) (lf 855775192826560524) (lf 14564270233) (lf 14564270233)) (node (lf 8658083905) (lf 1153035862406725688) (lf 8658083905) (lf 8658083905))) (node (node (lf 999886538786652302) (lf 112163072114752) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823216672799) (lf 918839889582620730) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892547) (lf 8781442890692871716878) (lf 1892547) (lf 1892547)) (lf 3457327))) (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (node (lf 1044931881915941000) (lf 8265096191712208519192) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 128106595131529) (lf 74770548883464) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 8707655927592038826022) (lf 1957999) (lf 1957999))) (node (node (lf 10403045515) (lf 112161730093100) (lf 10403045515) (lf 10403045515)) (node (lf 61026049810447) (lf 7822194198753371848744) (lf 61026049810447) (lf 61026049810447)) (node (lf 1008921229322190992) (lf 855758700152324104) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17249001705) (lf 1044931877552980016) (lf 17249001705) (lf 17249001705))) (node (node (lf 3691192343) (lf 900803498022076440) (lf 3691192343) (lf 3691192343)) (node (lf 1405154423445192728) (lf 8265096202707324796972) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 2056395) (lf 1071950177184858124) (lf 2056395) (lf 2056395)) (node (lf 3285391) (lf 1044949469739221052) (lf 3285391) (lf 3285391))) (node (node (lf 1466531) (lf 1144037460319125600) (lf 1466531) (lf 1466531)) (node (lf 1144019871287656606) (lf 954875284074168384) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7315693605) (lf 765693304540315668) (lf 7315693605) (lf 7315693605)) (lf 3195197))) (node (node (node (lf 13221666949) (lf 139651064135806) (lf 13221666949) (lf 13221666949)) (node (lf 8633913990596238000266) (lf 7084324430306089467934) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893197963) (lf 6272631650169745866760) (lf 13893197963) (lf 13893197963)) (node (lf 7449976881) (lf 1071947978161750054) (lf 7449976881) (lf 7449976881))) (node (node (lf 87420906365067) (lf 123156241842222) (lf 87420906365067) (lf 87420906365067)) (node (lf 11215908654132681343016) (lf 9371783751342576058408) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 9003002017000365523092) (lf 8707800026287440527368) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114816699) (lf 8707746005082144538672) (lf 17114816699) (lf 17114816699))) (node (node (lf 31337759285257) (lf 954849992085504030) (lf 31337759285257) (lf 31337759285257)) (node (lf 855786745484361882) (lf 1144019866924613678) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1040479) (lf 104457765879820) (lf 1040479) (lf 1040479)) (node (lf 3162383) (lf 8781713133058793504830) (lf 3162383) (lf 3162383))) (node (node (lf 88858040197222780681601030) (lf 7084306412609045069848) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 17181450430) (lf 954876384391102542) (lf 17181450430) (lf 17181450430)) (node (lf 7047274535) (lf 765702100633337892) (lf 7047274535) (lf 7047274535)) (lf 3473749))) (node (node (node (lf 1122313) (lf 1144021517937393688) (lf 1122313) (lf 1122313)) (node (lf 33538393350157) (lf 7084369466302363254814) (lf 33538393350157) (lf 33538393350157)) (node (lf 61028331806735) (lf 8560036922513145774088) (lf 61028331806735) (lf 61028331806735)) (node (lf 8657707057) (lf 8707664936990316838954) (lf 8657707057) (lf 8657707057))) (node (node (lf 96766755192968) (lf 927848738507571264) (lf 96766755192968) (lf 96766755192968)) (node (lf 16308953267) (lf 112161729134636) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002143725928598) (lf 765702099425329164) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 115457138711704186097745982) (lf 8781505960878864318514) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 10671579283) (lf 927836090902626348) (lf 10671579283) (lf 10671579283)) (node (lf 35738356244511) (lf 7822257256844736544822) (lf 35738356244511) (lf 35738356244511)) (node (lf 843877) (lf 1153035862406725644) (lf 843877) (lf 843877)) (lf 3227941)) (node (node (lf 57727112241189) (lf 864774695634190360) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713432342661) (lf 950373879711924232) (lf 112713432342661) (lf 112713432342661)) (node (lf 13282128667113555558440) (lf 1153011673150717988) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3178857)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318121824393) (lf 7600923333064909127704) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729796874249) (lf 116010288382000) (lf 57729796874249) (lf 57729796874249)) (node (lf 9224444023324234301610) (lf 7231889380094826070054) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110512261177481) (lf 837761900606865448) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941189349391) (lf 1144026466142371870) (lf 26941189349391) (lf 26941189349391)) (node (lf 6510223433) (lf 9002803816279254106120) (lf 6510223433) (lf 6510223433)) (node (lf 8523800691) (lf 8560145027595900534826) (lf 8523800691) (lf 8523800691))) (node (node (lf 10268876947) (lf 116561319788628) (lf 10268876947) (lf 10268876947)) (node (lf 855784546461073558) (lf 864785694777147436) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1007691) (lf 1062940778772611084) (lf 1007691) (lf 1007691)) (node (lf 70926889394241) (lf 1153055653616320568) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 8191210140077751713934) (lf 105562780958784) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200686117051) (lf 8265042167208377647162) (lf 140200686117051) (lf 140200686117051)) (node (lf 1925283) (lf 855761998687207438) (lf 1925283) (lf 1925283)) (lf 3162419))) (node (node (node (lf 1409359877) (lf 89620802043934) (lf 1409359877) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 6346436652957855711262) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8560262142083443769540) (lf 936823494652559368) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 69826438094895) (lf 91263492096038) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 909820593553129611) (lf 954870334929666092) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 61027123585039) (lf 819747494782418984) (lf 61027123585039) (lf 61027123585039)) (node (lf 1745107) (lf 1062924286098374664) (lf 1745107) (lf 1745107)) (node (lf 17248887001) (lf 1153018270220484656) (lf 17248887001) (lf 17248887001))) (node (node (lf 10268893319) (lf 1008889889079164952) (lf 10268893319) (lf 10268893319)) (node (lf 34638710399019) (lf 837769590141796398) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810525) (lf 1044931877552914444) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 1062977062656868412) (lf 3178761) (lf 3178761))) (node (node (lf 88255274378863047984037892) (lf 711652307095502872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592317) (lf 8265069192104676802624) (lf 4362592317) (lf 4362592317)) (node (lf 15906709733) (lf 1153002877057728532) (lf 15906709733) (lf 15906709733)) (lf 3375425))) (node (node (node (lf 2617319431) (lf 107212584632344) (lf 2617319431) (lf 2617319431)) (node (lf 33538393350187) (lf 7822194193255813709854) (lf 33538393350187) (lf 33538393350187)) (node (lf 121510062301381) (lf 7010501413119470108680) (lf 121510062301381) (lf 121510062301381)) (node (lf 8657952849) (lf 9445588740936546369574) (lf 8657952849) (lf 8657952849))) (node (node (lf 113810124972175) (lf 112163273752630) (lf 113810124972175) (lf 113810124972175)) (node (lf 106114751733905) (lf 7822284270745919422504) (lf 106114751733905) (lf 106114751733905)) (node (lf 974919) (lf 8707908112678497615880) (lf 974919) (lf 974919)) (node (lf 68727732084797) (lf 8707908134668730171440) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 84122774184073) (lf 774711504548495400) (lf 84122774184073) (lf 84122774184073)) (node (lf 1126002723126591642) (lf 123158993305646) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2089183) (lf 129749620326412) (lf 2089183) (lf 2089183)) (node (lf 3178773) (lf 8707908152260916215888) (lf 3178773) (lf 3178773))) (node (node (lf 100616656707719) (lf 774702701878804504) (lf 100616656707719) (lf 100616656707719)) (node (lf 1597507) (lf 1144030867275890772) (lf 1597507) (lf 1597507)) (node (lf 16577798375) (lf 8707628904894762926116) (lf 16577798375) (lf 16577798375)) (lf 3490135))) (node (node (node (lf 9740205152082650513412) (lf 107212987285534) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 59927477723173) (lf 7084387480700872769566) (lf 59927477723173) (lf 59927477723173)) (node (lf 100949364644900102929465358) (lf 6494019600652427411464) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380158383141290032) (lf 855777391849963562) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 114361021636744) (lf 107215269625920) (lf 114361021636744) (lf 114361021636744)) (node (lf 12013838485) (lf 6863008545114027376684) (lf 12013838485) (lf 12013838485)) (node (lf 5973385241) (lf 90163980304396) (lf 5973385241) (lf 5973385241)) (node (lf 141304358887615) (lf 107756703416376) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12550627467) (lf 105562780467246) (lf 12550627467) (lf 12550627467)) (node (lf 69823350956087) (lf 7600923349557583544374) (lf 69823350956087) (lf 69823350956087)) (node (lf 876647) (lf 1153051255569743884) (lf 876647) (lf 876647)) (lf 3211559)) (node (node (lf 31338833174537) (lf 1008889885857529880) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412670170696942895236) (lf 122606552645644) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241449) (lf 1044925280483246116) (lf 15638241449) (lf 15638241449)) (lf 3195245)))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 1597573) (lf 1597573)) (node (lf 128104984289445) (lf 918844285347495960) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107132035271) (lf 129757338239036) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307900154029) (lf 8781415882289246978086) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7379454317793297612932) (lf 92369916493864) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61026184060967) (lf 1144001175227432990) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912858284177) (lf 7674647250169005228040) (lf 114912858284177) (lf 114912858284177)) (node (lf 2023655) (lf 8707800044979138199594) (lf 2023655) (lf 2023655))) (node (node (lf 1253525) (lf 139651063988348) (lf 1253525) (lf 1253525)) (node (lf 1107989974220062870) (lf 8265042159511796252716) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810635) (lf 801734195516096524) (lf 1810635) (lf 1810635)) (node (lf 141304358772929) (lf 1062953972912341052) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 6510092313) (lf 113263389048910) (lf 6510092313) (lf 6510092313)) (node (lf 105015911309471) (lf 8265069188806141919290) (lf 105015911309471) (lf 105015911309471)) (node (lf 8929278100447367282850) (lf 1071934784022216718) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522871))) (node (node (node (lf 2483134469) (lf 13087408174) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 7084306415907579953182) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8560262142083443769480) (lf 639585917635510280) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139654017663206) (lf 1071947978161717286) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 147337511018506) (lf 107213927448620) (lf 147337511018506) (lf 147337511018506)) (node (lf 1450033) (lf 1008898681950552104) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 7674701293364533772296) (lf 1744981) (lf 1744981)) (node (lf 135256306680024) (lf 1044931877553012784) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 10671546503) (lf 774706006990356510) (lf 10671546503) (lf 10671546503)) (node (lf 34638576115755) (lf 864793387331960878) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305045) (lf 97860561813516) (lf 15101305045) (lf 15101305045)) (node (lf 3293449) (lf 1099008059235991612) (lf 3293449) (lf 3293449))) (node (node (lf 11342749829) (lf 918821195602968600) (lf 11342749829) (lf 11342749829)) (node (lf 4362575929) (lf 1008911877969543232) (lf 4362575929) (lf 4362575929)) (node (lf 16443613413) (lf 747687702123823140) (lf 16443613413) (lf 16443613413)) (lf 3227973))) (node (node (node (lf 11208302727) (lf 878307490654584856) (lf 11208302727) (lf 11208302727)) (node (lf 24741897609229) (lf 819741997224280094) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132676) (lf 9445471630853560107016) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315726417) (lf 9445795906519405789222) (lf 7315726417) (lf 7315726417))) (node (node (lf 927820697673220230) (lf 878307492936286266) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 105564995911824) (lf 954875282463555624) (lf 105564995911824) (lf 105564995911824)) (node (lf 2023641) (lf 747675606019325964) (lf 2023641) (lf 2023641)) (node (lf 68727329366077) (lf 9445804919216218685488) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 118757524684936) (lf 1008898685172187176) (lf 118757524684936) (lf 118757524684936)) (node (lf 68723839311917) (lf 1008919572671741998) (lf 68723839311917) (lf 68723839311917)) (node (lf 106390194929471084095537232) (lf 882809985133166604) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3424537) (lf 8781713156148537688168) (lf 3424537) (lf 3424537))) (node (node (lf 1035927981128999074) (lf 7379472332187444281368) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1663171) (lf 9371900865823608832078) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 792723698397610020) (lf 16040911015) (lf 16040911015)) (lf 3375457))) (node (node (node (lf 84122371432583) (lf 864780749256523806) (lf 84122371432583) (lf 84122371432583)) (node (lf 90673421238059478307602444) (lf 7379562407478526738462) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912858267791) (lf 7010528434717234380808) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577880243) (lf 1062942977796014122) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403094675) (lf 109964250021960) (lf 10403094675) (lf 10403094675)) (node (lf 11946721428) (lf 7600878308063751618604) (lf 11946721428) (lf 11946721428)) (node (lf 15101272277) (lf 1044925280483049484) (lf 15101272277) (lf 15101272277)) (node (lf 9445881521099197104318) (lf 130849266171960) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1802394) (lf 139647641436206) (lf 1802394) (lf 1802394)) (node (lf 34638576148527) (lf 9371810780636921724982) (lf 34638576148527) (lf 34638576148527)) (node (lf 106994141370981130044981282) (lf 747675607495917582) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326247)) (node (node (lf 26940786647049) (lf 918834389742698520) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893181639) (lf 14160461836) (lf 13893181639) (lf 13893181639)) (node (lf 7315742763) (lf 8560145024297365651492) (lf 7315742763) (lf 7315742763)) (lf 3375473)))) (node (node (node (node (lf 1597575) (lf 3408255) (lf 1597575) (lf 1597575)) (node (lf 1044931881915957412) (lf 954875281389813784) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128107132035269) (lf 738665108095467528) (lf 128107132035269) (lf 128107132035269)) (node (lf 1067481769849749676) (lf 792724797909237798) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1006739467) (lf 837764099630121004) (lf 1006739467) (lf 1006739467)) (node (lf 34637770743847) (lf 7084324435803647606824) (lf 34637770743847) (lf 34637770743847)) (node (lf 123709085556881) (lf 1044909887320424456) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114783975) (lf 801737494722134064) (lf 17114783975) (lf 17114783975))) (node (node (lf 1745045) (lf 83572547764248) (lf 1745045) (lf 1745045)) (node (lf 31339772715033) (lf 112161729773612) (lf 31339772715033) (lf 31339772715033)) (node (lf 1826971) (lf 882798990016725004) (lf 1826971) (lf 1826971)) (node (lf 3187075) (lf 1044942872669356092) (lf 3187075) (lf 3187075))) (node (node (lf 417827) (lf 139651668115582) (lf 417827) (lf 417827)) (node (lf 864796144299327646) (lf 918844288031850560) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7047258181) (lf 8781713106670514438158) (lf 7047258181) (lf 7047258181)) (lf 3309881))) (node (node (node (lf 10000343173) (lf 13691805840) (lf 10000343173) (lf 10000343173)) (node (lf 129205167022219) (lf 9371702681051725103134) (lf 129205167022219) (lf 129205167022219)) (node (lf 13893214411) (lf 666607515668217864) (lf 13893214411) (lf 13893214411)) (node (lf 1144045712696983758) (lf 882796790993616934) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 43433863667727) (lf 107214866432046) (lf 43433863667727) (lf 43433863667727)) (node (lf 3288719401) (lf 918834390816440360) (lf 3288719401) (lf 3288719401)) (node (lf 102762974726248130400632852) (lf 9445588724443871952904) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389615675) (lf 8560145030894435418160) (lf 8389615675) (lf 8389615675))) (node (node (lf 1253401) (lf 864777999537930270) (lf 1253401) (lf 1253401)) (node (lf 105015911211163) (lf 112163071459374) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810645) (lf 114354578456588) (lf 1810645) (lf 1810645)) (node (lf 3244301) (lf 8707800055974254477374) (lf 3244301) (lf 3244301))) (node (node (lf 8412490009117514285188) (lf 711652312329994264) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 70922862534705) (lf 954875284611039304) (lf 70922862534705) (lf 70922862534705)) (node (lf 16443547813) (lf 9445480653445977653284) (lf 16443547813) (lf 16443547813)) (lf 3359055))) (node (node (node (lf 13355835527) (lf 954870333587488792) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964941) (lf 927828389891784734) (lf 59926403964941) (lf 59926403964941)) (node (lf 1062970472097464516) (lf 747672308692598792) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7315529777) (lf 8560081977201117233194) (lf 7315529777) (lf 7315529777))) (node (node (lf 97316511015049) (lf 1008913531397734458) (lf 97316511015049) (lf 97316511015049)) (node (lf 11289920815357227327522) (lf 9371954888128416448552) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 2023647) (lf 1071934784021839884) (lf 2023647) (lf 2023647)) (node (lf 114852675792889672121417788) (lf 1153019369732145202) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1302683) (lf 837764098355052588) (lf 1302683) (lf 1302683)) (node (lf 1423205656265465900) (lf 123153624596526) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1013431976714764496) (lf 1071961172301299724) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3490079)) (node (node (lf 1384489) (lf 8264916047727113371672) (lf 1384489) (lf 1384489)) (node (lf 97926681115941660810297348) (lf 1144037459111149664) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 801730897652367396) (lf 1908841) (lf 1908841)) (lf 3490145))) (node (node (node (lf 110511187370119) (lf 927848736225869854) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304007577765) (lf 864777998195752990) (lf 130304007577765) (lf 130304007577765)) (node (lf 8191291231262545068174) (lf 8707628889501600137224) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1675407238955417700) (lf 882798990016872490) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 7748434236364146507923) (lf 123158994116704) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 7600896322462261133356) (lf 1499191) (lf 1499191)) (node (lf 15101272265) (lf 765703198936973324) (lf 15101272265) (lf 15101272265)) (node (lf 8658083965) (lf 1062953972912341048) (lf 8658083965) (lf 8658083965))) (node (node (lf 4228112399) (lf 864793392700719162) (lf 4228112399) (lf 4228112399)) (node (lf 69823216705583) (lf 954863184882860086) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876163) (lf 765690006005432334) (lf 1876163) (lf 1876163)) (lf 3309867)) (node (node (lf 57727112224777) (lf 918836588765986840) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893165191) (lf 950356289404665892) (lf 13893165191) (lf 13893165191)) (node (lf 16846266603) (lf 8707800041680603316260) (lf 16846266603) (lf 16846266603)) (lf 3178869))))) (node (node (node (node (node (lf 90119) (lf 3252619) (lf 90119) (lf 90119)) (node (lf 97318121824421) (lf 9371783742546483036184) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729796874309) (lf 1062972118612672548) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943787) (lf 6494019617145101828134) (lf 16040943787) (lf 16040943787))) (node (node (lf 110512261111941) (lf 1144021518340046878) (lf 110512261111941) (lf 110512261111941)) (node (lf 129754184655012) (lf 954875281792466974) (lf 129754184655012) (lf 129754184655012)) (node (lf 53331750412361) (lf 7674638242969750470664) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007269) (lf 1098971775351881770) (lf 2007269) (lf 2007269))) (node (node (lf 1243039678052057092) (lf 113262784905294) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 93696104730988573316399126) (lf 7600923344060025405484) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777817) (lf 882796790993436684) (lf 1777817) (lf 1777817)) (node (lf 70927023611969) (lf 1062977062656868408) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 999903581552459926) (lf 927847086018904128) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823216607263) (lf 8265006138411358617658) (lf 69823216607263) (lf 69823216607263)) (node (lf 1892515) (lf 8781451897892126474254) (lf 1892515) (lf 1892515)) (lf 3178801))) (node (node (node (lf 7158066364012550996100) (lf 123158389325859) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1008889887736987672) (lf 1400875) (lf 1400875)) (node (lf 128107668971721) (lf 74770817318920) (lf 128107668971721) (lf 128107668971721)) (node (lf 8523735119) (lf 8781442903887011250214) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476787339) (lf 112163273670700) (lf 11476787339) (lf 11476787339)) (node (lf 34637770711055) (lf 8264916056523206393896) (lf 34637770711055) (lf 34637770711055)) (node (lf 1008921229322158224) (lf 882780298319200264) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17248985321) (lf 1062946276330897456) (lf 17248985321) (lf 17248985321))) (node (node (lf 3691241495) (lf 112160387760152) (lf 3691241495) (lf 3691241495)) (node (lf 1405158271937216536) (lf 1008900882853265452) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 1663131) (lf 1153014971685486604) (lf 1663131) (lf 1663131)) (node (lf 3318163) (lf 1062963868517138492) (lf 3318163) (lf 3318163))) (node (node (lf 1351717) (lf 139647641436284) (lf 1351717) (lf 1351717)) (node (lf 1144019321196298398) (lf 1008918479602712640) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 7852564549) (lf 81367887446036) (lf 7852564549) (lf 7852564549)) (lf 3244349))) (node (node (node (lf 13221798021) (lf 878288798956634136) (lf 13221798021) (lf 13221798021)) (node (lf 1053944578863022218) (lf 7379472335485979164702) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912724082885) (lf 6493992579054663139336) (lf 114912724082885) (lf 114912724082885)) (node (lf 8657952873) (lf 1153012772662378534) (lf 8657952873) (lf 8657952873))) (node (node (lf 113809185431691) (lf 123158389325870) (lf 113809185431691) (lf 113809185431691)) (node (lf 106114751766697) (lf 7379562412976084877352) (lf 106114751766697) (lf 106114751766697)) (node (lf 729159) (lf 8781587002582412951560) (lf 729159) (lf 729159)) (node (lf 16846315707) (lf 8560226095687728234544) (lf 16846315707) (lf 16846315707))) (node (node (lf 3825410057) (lf 1008893187614048286) (lf 3825410057) (lf 3825410057)) (node (lf 1126004372998078634) (lf 1008916274136809518) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 778271) (lf 107756703416332) (lf 778271) (lf 778271)) (node (lf 3211535) (lf 9003083069142965534782) (lf 3211535) (lf 3211535))) (node (node (lf 88859811120685952419553314) (lf 918826693161189400) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 140750441922736) (lf 1008919579919646798) (lf 140750441922736) (lf 140750441922736)) (node (lf 7449927719) (lf 7010528450110397169700) (lf 7449927719) (lf 7449927719)) (lf 3490133))) (node (node (node (lf 40134926082057) (lf 756694358199435294) (lf 40134926082057) (lf 40134926082057)) (node (lf 59927477755949) (lf 918834390145351710) (lf 59927477755949) (lf 59927477755949)) (node (lf 43435743043599) (lf 8707610875103090622472) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380159482921549904) (lf 8781451913285289263146) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 114358941237384) (lf 1008911880586788928) (lf 114358941237384) (lf 114358941237384)) (node (lf 16308986035) (lf 927836086473179180) (lf 16308986035) (lf 16308986035)) (node (lf 1777753) (lf 792723697592205324) (lf 1777753) (lf 1777753)) (node (lf 115457138711701987074490430) (lf 9445588747533616136242) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10671579275) (lf 1008900884195442732) (lf 10671579275) (lf 10671579275)) (node (lf 69823350956091) (lf 8264979114614571089974) (lf 69823350956091) (lf 69823350956091)) (node (lf 876645) (lf 1062977062656868364) (lf 876645) (lf 876645)) (lf 3309861)) (node (node (lf 31339370061863) (lf 900803493190025240) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412670172896167502018) (lf 936823495659749384) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257865) (lf 855774093315112996) (lf 15638257865) (lf 15638257865)) (lf 3211625)))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (node (lf 128104984289447) (lf 7822284261949826400280) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135754527527676485877828) (lf 122607358148656) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1941613) (lf 7674611237864660615206) (lf 1941613) (lf 1941613))) (node (node (lf 6198790635083801870468) (lf 864783498371137576) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 61026184060971) (lf 8265096195010743402526) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912858317001) (lf 9445525674049088651272) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523800631) (lf 8707718980185845383210) (lf 8523800631) (lf 8523800631))) (node (node (lf 1220755) (lf 123156242071648) (lf 1220755) (lf 1220755)) (node (lf 1107989974220161190) (lf 9371810775139363586092) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 104576584825608356753915930) (lf 1071947978161569804) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8657838145) (lf 882809985133166652) (lf 8657838145) (lf 8657838145))) (node (node (lf 4362330137) (lf 1144019868133081152) (lf 4362330137) (lf 4362330137)) (node (lf 106115691372703) (lf 954875283671515194) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990851) (lf 882783596854083598) (lf 1990851) (lf 1990851)) (lf 3195187))) (node (node (node (lf 2483101701) (lf 107212988088350) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532267570048622626) (lf 756691601904173086) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 7969930299079227113608) (lf 1044909887320064008) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 140203773485263) (lf 855775192826708006) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1206988890263601156) (lf 1008900885470511148) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 91277957943850287122169894) (lf 837761893560336424) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728707) (lf 1071931485487333384) (lf 1728707) (lf 1728707)) (node (lf 1153056760913527000) (lf 855780690384879664) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 12282175639) (lf 83572548403224) (lf 12282175639) (lf 12282175639)) (node (lf 33539064487979) (lf 864791188308672558) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321749) (lf 1062946276330831884) (lf 6510321749) (lf 6510321749)) (node (lf 3211529) (lf 1071984262045827132) (lf 3211529) (lf 3211529))) (node (node (lf 10773348921001831055364) (lf 6715326495137909162008) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4362592313) (lf 9371873836529263165504) (lf 4362592313) (lf 4362592313)) (node (lf 16443580645) (lf 6272640672762163413028) (lf 16443580645) (lf 16443580645)) (lf 3547567))) (node (node (node (lf 2617368583) (lf 819744752580083736) (lf 2617368583) (lf 2617368583)) (node (lf 26941055131661) (lf 8264916051025648255006) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323589) (lf 7231862342004387381256) (lf 130306155323589) (lf 130306155323589)) (node (lf 8657952817) (lf 8707908129171172032550) (lf 8657952817) (lf 8657952817))) (node (node (lf 113810124955787) (lf 927848737836482614) (lf 113810124955787) (lf 113810124955787)) (node (lf 105564995944616) (lf 8265006128515753967656) (lf 105564995944616) (lf 105564995944616)) (node (lf 974871) (lf 9445777875628221857800) (lf 974871) (lf 974871)) (node (lf 70926889558125) (lf 8781695110963702595632) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 84122707067016) (lf 819747500822282280) (lf 84122707067016) (lf 84122707067016)) (node (lf 35738222026797) (lf 13691224110) (lf 35738222026797) (lf 35738222026797)) (node (lf 1826975) (lf 130849266171916) (lf 1826975) (lf 1826975)) (node (lf 3195157) (lf 8781695128555888640080) (lf 3195157) (lf 3195157))) (node (node (lf 127005875314855) (lf 6715389545532692463640) (lf 127005875314855) (lf 127005875314855)) (node (lf 565315) (lf 123158993535072) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 8781415881189735350308) (lf 15638257863) (lf 15638257863)) (lf 3359067))) (node (node (node (lf 79791760605869319544422404) (lf 819744752982736926) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926403915789) (lf 918836589168640030) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929432590) (lf 6567806576947399835656) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1990771) (lf 882798990016839722) (lf 1990771) (lf 1990771))) (node (node (lf 1204243) (lf 112163609403464) (lf 1204243) (lf 1204243)) (node (lf 16443138213) (lf 7084369473998944649260) (lf 16443138213) (lf 16443138213)) (node (lf 6510288969) (lf 855774093314916364) (lf 6510288969) (lf 6510288969)) (node (lf 140204578824383) (lf 114354578489400) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1261716) (lf 13691387950) (lf 1261716) (lf 1261716)) (node (lf 35738356146207) (lf 7822284278442500816950) (lf 35738356146207) (lf 35738356146207)) (node (lf 942183) (lf 738668408241160206) (lf 942183) (lf 942183)) (lf 3227943)) (node (node (lf 57728185999399) (lf 1143997876691910680) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670172895966150788) (lf 122606955347980) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638012073) (lf 1062939679261163556) (lf 15638012073) (lf 15638012073)) (lf 3260781)))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 1138823) (lf 1138823)) (node (lf 128104447385737) (lf 8265042148516679974936) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455614601) (lf 130856849883196) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307497500845) (lf 9445498668943998795814) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7379454317793767399558) (lf 94568939110444) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 34637904994319) (lf 774711497971826728) (lf 34637904994319) (lf 34637904994319)) (node (lf 123709085573265) (lf 74770817679368) (lf 123709085573265) (lf 123709085573265)) (node (lf 2023607) (lf 9445669807928862441514) (lf 2023607) (lf 2023607))) (node (node (lf 14295441557) (lf 711652313672171544) (lf 14295441557) (lf 14295441557)) (node (lf 9076653868811560468630) (lf 927853684967718956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 93462246801420) (lf 2056413) (lf 2056413)) (node (lf 17248821441) (lf 1071961172301299772) (lf 17248821441) (lf 17248821441))) (node (node (lf 303139) (lf 116561923932244) (lf 303139) (lf 303139)) (node (lf 140200551866551) (lf 1008908579434659898) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876069) (lf 1152999578522845198) (lf 1876069) (lf 1876069)) (lf 3178809))) (node (node (node (lf 4630618117) (lf 107214598701110) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431499) (lf 918826693563842590) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262142083443753096) (lf 639585917903945736) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 131407344877774) (lf 1098969576328593446) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1206988890263601156) (lf 1144008874291871788) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 26941189365801) (lf 92367298609192) (lf 26941189365801) (lf 26941189365801)) (node (lf 64327135043605) (lf 8560145008904202862600) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753999036632) (lf 1062946276330930224) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 12282224791) (lf 86871082647582) (lf 12282224791) (lf 12282224791)) (node (lf 94905178124558541550600218) (lf 112162668757038) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101305037) (lf 4026990604) (lf 15101305037) (lf 15101305037)) (node (lf 3326217) (lf 1153051255569743932) (lf 3326217) (lf 3326217))) (node (node (lf 15369314469) (lf 7600770210677578252312) (lf 15369314469) (lf 15369314469)) (node (lf 4362575921) (lf 9371954901322555981888) (lf 4362575921) (lf 4362575921)) (node (lf 15906676933) (lf 7010510435711887654948) (lf 15906676933) (lf 15906676933)) (lf 3260741))) (node (node (node (lf 13355786375) (lf 900827138058944536) (lf 13355786375) (lf 13355786375)) (node (lf 59926403964965) (lf 837756396002197534) (lf 59926403964965) (lf 59926403964965)) (node (lf 990906280989769924) (lf 6272640657369000624136) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7315726385) (lf 9445804913718660546598) (lf 7315726385) (lf 7315726385))) (node (node (lf 927828394321764490) (lf 900827140340645946) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 864788446778294416) (lf 1008918477992099880) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1777815) (lf 792711602964119564) (lf 1777815) (lf 1777815)) (node (lf 68727329235005) (lf 882803388063383602) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 118757524668552) (lf 1144006673993547816) (lf 118757524668552) (lf 118757524668552)) (node (lf 1423172670715281452) (lf 113258019799086) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 141302345474257) (lf 936853181466918924) (lf 141302345474257) (lf 141302345474257)) (node (lf 3359007) (lf 9445795942803289505896) (lf 3359007) (lf 3359007))) (node (node (lf 1035920284480454790) (lf 918828892184477720) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1613893) (lf 9371954909019137376334) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 8560081973902582349860) (lf 16577781927) (lf 16577781927)) (lf 3408225))) (node (node (node (lf 92918464454791) (lf 878307491057238046) (lf 92918464454791) (lf 92918464454791)) (node (lf 97318390292645) (lf 918839887703572510) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405666967695) (lf 7231889363602151653384) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846315699) (lf 1071950177184972842) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013707411) (lf 113263389466702) (lf 12013707411) (lf 12013707411)) (node (lf 16376021156) (lf 8264961094718503436332) (lf 16376021156) (lf 16376021156)) (node (lf 14564368585) (lf 1062939679260966924) (lf 14564368585) (lf 14564368585)) (node (lf 9445881518900173848766) (lf 134148203708472) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 14765211796) (lf 864791193677463606) (lf 14765211796) (lf 14765211796)) (node (lf 34638576148511) (lf 954875283403079734) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892581) (lf 8707610878401625505806) (lf 1892581) (lf 1892581)) (lf 3162411)) (node (node (lf 57727649128485) (lf 8264961083723387158552) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503794375) (lf 14965768204) (lf 15503794375) (lf 15503794375)) (node (lf 7449960491) (lf 8707718976887310499876) (lf 7449960491) (lf 7449960491)) (lf 3408241)))) (node (node (node (node (lf 1204363) (lf 3441023) (lf 1204363) (lf 1204363)) (node (lf 8560081976655523119240) (lf 1008918476918358040) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912455598217) (lf 747672307484426248) (lf 114912455598217) (lf 114912455598217)) (node (lf 130307833036972) (lf 7231916401692590342182) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 2885787659) (lf 878304193461829676) (lf 2885787659) (lf 2885787659)) (node (lf 25841409253391) (lf 7379472340983537303592) (lf 25841409253391) (lf 25841409253391)) (node (lf 123709085524113) (lf 1062924286098341896) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114783927) (lf 8781451916583824146480) (lf 17114783927) (lf 17114783927))) (node (node (lf 14295408773) (lf 819738704729260056) (lf 14295408773) (lf 14295408773)) (node (lf 35737953443865) (lf 1144026467081895980) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728715) (lf 936842186350477324) (lf 1728715) (lf 1728715)) (node (lf 3195139) (lf 1062957271447273532) (lf 3195139) (lf 3195139))) (node (node (lf 1351843) (lf 1008919575893114958) (lf 1351843) (lf 1351843)) (node (lf 1144019871287689398) (lf 7600959383852160712768) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 7047258149) (lf 6272631656766815633428) (lf 7047258149) (lf 7047258149)) (lf 3391803))) (node (node (node (lf 11074084997) (lf 123156242235488) (lf 11074084997) (lf 11074084997)) (node (lf 837764100167843978) (lf 774706000413687838) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15772262603) (lf 7674512142180183867400) (lf 15772262603) (lf 15772262603)) (node (lf 7449976937) (lf 936839987327369254) (lf 7449976937) (lf 7449976937))) (node (node (lf 9961448981879698046982) (lf 13691543598) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 4362477615) (lf 8264961092519480180776) (lf 4362477615) (lf 4362477615)) (node (lf 134704470204565) (lf 7674728314962298044424) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523833403) (lf 8707718983484380266544) (lf 8523833403) (lf 8523833403))) (node (node (lf 3825410071) (lf 900806796556959774) (lf 3825410071) (lf 3825410071)) (node (lf 138001528610987) (lf 927847081589604398) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810637) (lf 127550328602636) (lf 1810637) (lf 1810637)) (node (lf 3260685) (lf 8707908142365311565886) (lf 3260685) (lf 3260685))) (node (node (lf 1368103) (lf 6346436649659320827928) (lf 1368103) (lf 1368103)) (node (lf 96718788228421268288241712) (lf 1008918480139583560) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15369543845) (lf 6494019616045590200356) (lf 15369543845) (lf 15369543845)) (lf 3457359))) (node (node (node (lf 11208417415) (lf 1008895936929988632) (lf 11208417415) (lf 11208417415)) (node (lf 33538393350181) (lf 1008893184392413214) (lf 33538393350181) (lf 33538393350181)) (node (lf 1062970472298815684) (lf 747672308961034248) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 8657903697) (lf 8707655929791062081578) (lf 8657903697) (lf 8657903697))) (node (node (lf 114908697059465) (lf 107214866972730) (lf 114908697059465) (lf 114908697059465)) (node (lf 11289920813158002606098) (lf 1144006672785571880) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 2023623) (lf 81367618715660) (lf 2023623) (lf 2023623)) (node (lf 2089087) (lf 7231979458684443410482) (lf 2089087) (lf 2089087))) (node (node (lf 1269907) (lf 864785696119324716) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 1144037459110920238) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 1153025966801928204) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3522847)) (node (node (lf 26940786663461) (lf 774702707113295896) (lf 26940786663461) (lf 26940786663461)) (node (lf 11953940565910645915652) (lf 116007604027400) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274569) (lf 90163980468260) (lf 7047274569) (lf 7047274569)) (lf 3514795))) (node (node (node (lf 110512261111943) (lf 954870333990141982) (lf 110512261111943) (lf 110512261111943)) (node (lf 96768634470564) (lf 9371810767442782191646) (lf 96768634470564) (lf 96768634470564)) (node (lf 8781650092566125297806) (lf 9002776794681489833992) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1675403390463279188) (lf 936842186350624810) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 1220629) (lf 13691805820) (lf 1220629) (lf 1220629)) (node (lf 34638441930803) (lf 8264979109117012951084) (lf 34638441930803) (lf 34638441930803)) (node (lf 1843417) (lf 792724797103849484) (lf 1843417) (lf 1843417)) (node (lf 70927023841377) (lf 1071961172301299768) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 86441664369572064459407374) (lf 112162669461562) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216705567) (lf 1008906380411404342) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876131) (lf 8781415869095107444750) (lf 1876131) (lf 1876131)) (lf 3391789)) (node (node (lf 31339370061833) (lf 7600896311467144855576) (lf 31339370061833) (lf 31339370061833)) (node (lf 15503777927) (lf 1004399484933111844) (lf 15503777927) (lf 15503777927)) (node (lf 15906726091) (lf 8707908128071660404772) (lf 15906726091) (lf 15906726091)) (lf 3195253))))) (node (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (node (lf 92919941079177) (lf 7379562404179991855128) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120437257) (lf 1004399485335765034) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846250155) (lf 765703199876530214) (lf 16846250155) (lf 16846250155))) (node (node (lf 92919001391241) (lf 774711505823563816) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941189349415) (lf 1008918477321011230) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436465225) (lf 8560081958509419560968) (lf 5436465225) (lf 5436465225)) (node (lf 2007253) (lf 1153014971685634090) (lf 2007253) (lf 2007253))) (node (node (lf 1243039678253408260) (lf 1144027568137027662) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 105015642841255) (lf 7822284272944942678060) (lf 105015642841255) (lf 105015642841255)) (node (lf 761883) (lf 936839987327189004) (lf 761883) (lf 761883)) (node (lf 8658067553) (lf 1153049056546455608) (lf 8658067553) (lf 8658067553))) (node (node (lf 999903581552459918) (lf 954868683783176256) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115691405495) (lf 9371810782835944980538) (lf 106115691405495) (lf 106115691405495)) (node (lf 1990891) (lf 78069352562702) (lf 1990891) (lf 1990891)) (lf 3244337))) (node (node (node (lf 1089541) (lf 89620399390744) (lf 1089541) (lf 1089541)) (node (lf 32438747504683) (lf 9371954879332323426328) (lf 32438747504683) (lf 32438747504683)) (node (lf 119311039013001) (lf 855758700151930888) (lf 119311039013001) (lf 119311039013001)) (node (lf 8523735087) (lf 9445525690541763067942) (lf 8523735087) (lf 8523735087))) (node (node (lf 11476885643) (lf 927836092177694764) (lf 11476885643) (lf 11476885643)) (node (lf 61027123585063) (lf 774711503206318120) (lf 61027123585063) (lf 61027123585063)) (node (lf 1008921229187940496) (lf 936823494652952584) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17248985305) (lf 1071953475719856176) (lf 17248985305) (lf 17248985305))) (node (node (lf 10268893331) (lf 927825095786348568) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 9371954890327439704108) (lf 1531963) (lf 1531963)) (node (lf 2056347) (lf 96760781733900) (lf 2056347) (lf 2056347)) (node (lf 3416479) (lf 1071971067906097212) (lf 3416479) (lf 3416479))) (node (node (lf 10773096719422698307588) (lf 6198817661073102192664) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1581121) (lf 112163071950912) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 1062930883168108564) (lf 7852564517) (lf 7852564517)) (lf 3277117))) (node (node (node (lf 1105927) (lf 774708756306296856) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 918828892587130910) (lf 1417261) (lf 1417261)) (node (lf 130306155323595) (lf 738665109437841416) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449944145) (lf 8560145025396877279270) (lf 7449944145) (lf 7449944145))) (node (node (lf 87420906365063) (lf 878304194132918326) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318390276241) (lf 918839888374661160) (lf 97318390276241) (lf 97318390276241)) (node (lf 974937) (lf 9002947931467330224136) (lf 974937) (lf 974937)) (node (lf 16846250171) (lf 8707800048277673082928) (lf 16846250171) (lf 16846250171))) (node (node (lf 5973155865) (lf 86871083286558) (lf 5973155865) (lf 5973155865)) (node (lf 1126004372998078618) (lf 113263388508206) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843423) (lf 114354578489356) (lf 1843423) (lf 1843423)) (node (lf 3244303) (lf 9445804926912800079934) (lf 3244303) (lf 3244303))) (node (node (lf 88859811084653856798556166) (lf 8264898033328603856920) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140750441922736) (lf 1008922878454530132) (lf 140750441922736) (lf 140750441922736)) (node (lf 7986798631) (lf 7674611236765148987428) (lf 7986798631) (lf 7986798631)) (lf 3359063))) (node (node (node (lf 9740061028098481635332) (lf 774708756708950046) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59926672416781) (lf 8264961087021922041886) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644900102929465414) (lf 9002758780282980319240) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577380159482921353264) (lf 9445534699940041080874) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 936845489248256136) (lf 1008913531800387648) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 16308920467) (lf 1008900880973807660) (lf 16308920467) (lf 16308920467)) (node (lf 6510288981) (lf 801730896981164044) (lf 6510288981) (lf 6510288981)) (node (lf 115457101795695841518534718) (lf 8707800049377184710706) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12550660251) (lf 94567664681004) (lf 12550660251) (lf 12550660251)) (node (lf 35738356211759) (lf 9371783759039157452854) (lf 35738356211759) (lf 35738356211759)) (node (lf 942181) (lf 1153049056546455564) (lf 942181) (lf 942181)) (lf 3326245)) (node (node (lf 26940786663433) (lf 112160386957336) (lf 26940786663433) (lf 26940786663433)) (node (lf 7822338331541218279556) (lf 1004417075240370184) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257833) (lf 882795691481989156) (lf 15638257833) (lf 15638257833)) (lf 3260777)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 128104447402121) (lf 8265006119719660945432) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485877768) (lf 130856849883192) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8389500973) (lf 8560054953404329705510) (lf 8389500973) (lf 8389500973))) (node (node (lf 7379382255801213173892) (lf 112163273637928) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 34637904994343) (lf 1008893186271871006) (lf 34637904994343) (lf 34637904994343)) (node (lf 123709085573325) (lf 801715504489578504) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023667) (lf 8781505956480817807402) (lf 2023667) (lf 2023667))) (node (node (lf 14295408787) (lf 123158389555296) (lf 14295408787) (lf 14295408787)) (node (lf 1107989974220161174) (lf 918844286689673260) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827037) (lf 1153012772662198284) (lf 1827037) (lf 1827037)) (node (lf 17249067233) (lf 936853181466918972) (lf 17249067233) (lf 17249067233))) (node (node (lf 6509813785) (lf 112163608985672) (lf 6509813785) (lf 6509813785)) (node (lf 140200686117047) (lf 1008918479200059450) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990819) (lf 1044913185855340558) (lf 1990819) (lf 1990819)) (lf 3227955))) (node (node (node (lf 4630585349) (lf 94568939913260) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 6715371534432717832222) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560226109437932765320) (lf 1062924286097981448) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 140203773452495) (lf 1044926379994841126) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 147335430619140) (lf 1008913530458210348) (lf 147335430619140) (lf 147335430619140)) (node (lf 91277957943850287122137102) (lf 864783491727212584) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1990867) (lf 1098953083654209544) (lf 1990867) (lf 1990867)) (node (lf 140753999134952) (lf 882802288551755824) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 10671546515) (lf 1143997877900525592) (lf 10671546515) (lf 10671546515)) (node (lf 33539064422427) (lf 112162400288814) (lf 33539064422427) (lf 33539064422427)) (node (lf 8389402717) (lf 1071953475719790604) (lf 8389402717) (lf 8389402717)) (node (lf 3227913) (lf 1153049056546455612) (lf 3227913) (lf 3227913))) (node (node (lf 10773348923200854310916) (lf 6862900447727854010392) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592305) (lf 8265096213702441074752) (lf 4362592305) (lf 4362592305)) (node (lf 15638241477) (lf 6494001601647080685604) (lf 15638241477) (lf 15638241477)) (lf 3178821))) (node (node (node (lf 9597689991) (lf 878301993096364056) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416811) (lf 774706005648179230) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306960662733) (lf 8560027915313891016712) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449747505) (lf 9445777892120896274470) (lf 7449747505) (lf 7449747505))) (node (node (lf 113810124955783) (lf 1008906383028650038) (lf 113810124955783) (lf 113810124955783)) (node (lf 97318323159184) (lf 864783495753891880) (lf 97318323159184) (lf 97318323159184)) (node (lf 103367511432038938879508502) (lf 9445795890026731372552) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 70926889558077) (lf 8781713125362212110384) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 972861642219094152) (lf 112161461501992) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 68723839311931) (lf 139651667968046) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 134148203708428) (lf 1843297) (lf 1843297)) (node (lf 3227925) (lf 8781713142954398154832) (lf 3227925) (lf 3227925))) (node (node (lf 127005875298439) (lf 6862963498122637312024) (lf 127005875298439) (lf 127005875298439)) (node (lf 1614019) (lf 1144037464345657440) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 9445498667844487168036) (lf 15638257831) (lf 15638257831)) (lf 3391835))) (node (node (node (lf 9740205152083657170950) (lf 878301993499017246) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 59927477723149) (lf 8264979101420431556638) (lf 59927477723149) (lf 59927477723149)) (node (lf 131405666967755) (lf 765686707202113544) (lf 131405666967755) (lf 131405666967755)) (node (lf 7852679219) (lf 936842186350592042) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422724115) (lf 954873085252239432) (lf 3422724115) (lf 3422724115)) (node (lf 16443138197) (lf 7379517379178834346028) (lf 16443138197) (lf 16443138197)) (node (lf 6510288921) (lf 882795691481792524) (lf 6510288921) (lf 6510288921)) (node (lf 9445881521099734106334) (lf 127550328635448) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14765211796) (lf 123154966773806) (lf 14765211796) (lf 14765211796)) (node (lf 69823350956079) (lf 8265006136212335362102) (lf 69823350956079) (lf 69823350956079)) (node (lf 942187) (lf 8707601871202370748430) (lf 942187) (lf 942187)) (lf 3260711)) (node (node (lf 57727112241161) (lf 6863008534118911098904) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630279) (lf 116010288283660) (lf 1630279) (lf 1630279)) (node (lf 1049465172316979368) (lf 1071946878650122276) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3309933)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 128104984289417) (lf 9371846792941266337816) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595147913) (lf 140751649374268) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307833233612) (lf 6567833615037838524454) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 7379454317793767399556) (lf 819749701120606252) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 61027123601455) (lf 6715389554328785485864) (lf 61027123601455) (lf 61027123601455)) (node (lf 123709085556937) (lf 855758700152291336) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114783987) (lf 8707908131370195288106) (lf 17114783987) (lf 17114783987))) (node (node (lf 1220741) (lf 756688309945958424) (lf 1220741) (lf 1220741)) (node (lf 35737953558569) (lf 954875282731991084) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810587) (lf 93462515236876) (lf 1810587) (lf 1810587)) (node (lf 141304291655872) (lf 1153025966801928252) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 319523) (lf 123158993698912) (lf 319523) (lf 319523)) (node (lf 140200551866527) (lf 9371954898024021098554) (lf 140200551866527) (lf 140200551866527)) (node (lf 7315726437) (lf 8781505941087655018510) (lf 7315726437) (lf 7315726437)) (lf 3211577))) (node (node (node (lf 4630683653) (lf 107214867136570) (lf 4630683653) (lf 4630683653)) (node (lf 129205167038635) (lf 8264898036627138740254) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663051) (lf 7674485120582419595272) (lf 1663051) (lf 1663051)) (node (lf 139654017663182) (lf 1153012772662345766) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 147337511018500) (lf 1144021519279570988) (lf 147337511018500) (lf 147337511018500)) (node (lf 3288719405) (lf 1144006672784932904) (lf 3288719405) (lf 3288719405)) (node (lf 102762974726248130400632900) (lf 8707718961494147710984) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140753864818904) (lf 1071953475719888944) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 12282159239) (lf 819742003264143390) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124557991190806554) (lf 1008908577555300398) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843421) (lf 104457765847052) (lf 1843421) (lf 1843421)) (node (lf 3178765) (lf 1153052355081388092) (lf 3178765) (lf 3178765))) (node (node (lf 11611185285) (lf 7822131139562495524888) (lf 11611185285) (lf 11611185285)) (node (lf 8657575997) (lf 1144019866925105216) (lf 8657575997) (lf 8657575997)) (node (lf 15906676901) (lf 8560036937906308562980) (lf 15906676901) (lf 15906676901)) (lf 3342661))) (node (node (node (lf 10134610055) (lf 112163273506840) (lf 10134610055) (lf 10134610055)) (node (lf 33538124898317) (lf 864777994169073694) (lf 33538124898317) (lf 33538124898317)) (node (lf 1062963875027697860) (lf 6494001586253917896712) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8657936465) (lf 792726996664057898) (lf 8657936465) (lf 8657936465))) (node (node (lf 927828394321764486) (lf 112163273785402) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1466419) (lf 1144026466813460520) (lf 1466419) (lf 1466419)) (node (lf 1728711) (lf 78069352218636) (lf 1728711) (lf 1728711)) (node (lf 114852675792889672658419804) (lf 1044932977064640562) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1269787) (lf 94567664042028) (lf 1269787) (lf 1269787)) (node (lf 11658900736126696767532) (lf 1008922871206674478) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 141302345441489) (lf 1044939574134423564) (lf 141302345441489) (lf 141302345441489)) (lf 3408159)) (node (node (lf 8486322021408760414342) (lf 7600833261072361553944) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11953868501719538221060) (lf 1144027563506499662) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15503777959) (lf 8707655926492527198244) (lf 15503777959) (lf 15503777959)) (lf 3440993))) (node (node (node (lf 110510650499207) (lf 900827138461597726) (lf 110510650499207) (lf 110510650499207)) (node (lf 130304007577771) (lf 7822284265248361283614) (lf 130304007577771) (lf 130304007577771)) (node (lf 131405532684431) (lf 7674611221371986198536) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224480056519836713138) (lf 1153014971685601322) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10403111059) (lf 116561924087892) (lf 10403111059) (lf 10403111059)) (node (lf 16376021140) (lf 7379535393577343860780) (lf 16376021140) (lf 16376021140)) (node (lf 1777877) (lf 1071946878649925644) (lf 1777877) (lf 1777877)) (node (lf 9408965512754617893054) (lf 140746078781496) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1802388) (lf 112162401026102) (lf 1802388) (lf 1802388)) (node (lf 69823216705591) (lf 1008918478931623990) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925349) (lf 8781397854696597929998) (lf 1925349) (lf 1925349)) (lf 3195179)) (node (node (lf 31338833158153) (lf 819738703387082776) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490512007) (lf 129756532932620) (lf 13490512007) (lf 13490512007)) (node (lf 7181262891) (lf 8781505953182282924068) (lf 7181262891) (lf 7181262891)) (lf 3457393)))) (node (node (node (node (lf 1335435) (lf 3473791) (lf 1335435) (lf 1335435)) (node (lf 1044928033423917192) (lf 112160387596312) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107668906181) (lf 765686706262343688) (lf 128107668906181) (lf 128107668906181)) (node (lf 1067481769849749676) (lf 7674638259462424887334) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 2885804043) (lf 864785697394393132) (lf 2885804043) (lf 2885804043)) (node (lf 61026049810471) (lf 918828893258219560) (lf 61026049810471) (lf 61026049810471)) (node (lf 1008921229322191048) (lf 1071931485487300616) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577781943) (lf 96761050234928) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 837753103238774808) (lf 1237015) (lf 1237015)) (node (lf 11511056563710617518104) (lf 8265069181109560524844) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 2056403) (lf 1044928579017981964) (lf 2056403) (lf 2056403)) (node (lf 3219847) (lf 1071964470836232252) (lf 3219847) (lf 3219847))) (node (node (lf 1368227) (lf 1008922874427998292) (lf 1368227) (lf 1368227)) (node (lf 9371810785588751548574) (lf 8265042170506912530496) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7852630117) (lf 738671706776043540) (lf 7852630117) (lf 7852630117)) (lf 3473723))) (node (node (node (lf 13221568645) (lf 123158389719136) (lf 13221568645) (lf 13221568645)) (node (lf 1053944578930204834) (lf 6715389548831227346974) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 13758980235) (lf 8707529810309797806088) (lf 13758980235) (lf 13758980235)) (node (lf 8657952877) (lf 1044926379994873894) (lf 8657952877) (lf 8657952877))) (node (node (lf 9961593097067773902854) (lf 13691805742) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 4362477613) (lf 9371765736944066543656) (lf 4362477613) (lf 4362477613)) (node (lf 8117540287063797563540) (lf 8781532959386884407304) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114816755) (lf 8781505959779352690736) (lf 17114816755) (lf 17114816755))) (node (node (lf 1677893641) (lf 112160790413342) (lf 1677893641) (lf 1677893641)) (node (lf 102816351084699) (lf 1008911876090232878) (lf 102816351084699) (lf 102816351084699)) (node (lf 794719) (lf 129749620293644) (lf 794719) (lf 794719)) (node (lf 3293453) (lf 8781695118660283990078) (lf 3293453) (lf 3293453))) (node (node (lf 30239724216359) (lf 6715371531134182948888) (lf 30239724216359) (lf 30239724216359)) (node (lf 141300197744817) (lf 112163608821832) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892455) (lf 6567806592340562624548) (lf 1892455) (lf 1892455)) (lf 3375445))) (node (node (node (lf 13356032135) (lf 1008913529116033048) (lf 13356032135) (lf 13356032135)) (node (lf 26941055082509) (lf 1144001175226794014) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 7010510420318724866056) (lf 1695823) (lf 1695823)) (node (lf 8657903665) (lf 9445525692740786323498) (lf 8657903665) (lf 8657903665))) (node (node (lf 114910844559503) (lf 1144021520219095098) (lf 114910844559503) (lf 114910844559503)) (node (lf 12550856883) (lf 819749693805674540) (lf 12550856883) (lf 12550856883)) (node (lf 1630359) (lf 81367887151116) (lf 1630359) (lf 1630359)) (node (lf 115457138711704186634747998) (lf 8560145031993947045938) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1269899) (lf 900814493138354220) (lf 1269899) (lf 1269899)) (node (lf 35738356244535) (lf 139646433460270) (lf 35738356244535) (lf 35738356244535)) (node (lf 1153045214564942032) (lf 1153029265336860684) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3178789)) (node (node (lf 31338833174565) (lf 9371720692151699734552) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111747322053) (lf 122604673794056) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258185) (lf 1044925280483213348) (lf 7047258185) (lf 7047258185)) (lf 3195235))) (node (node (node (lf 84122371432581) (lf 1008913529518686238) (lf 84122371432581) (lf 84122371432581)) (node (lf 1062946280693907620) (lf 918844285750149150) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8781650092566125265038) (lf 6567833598545164107784) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1675407238955302996) (lf 1044928579018129450) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 46730922074131) (lf 139651668533374) (lf 46730922074131) (lf 46730922074131)) (node (lf 31339772796967) (lf 9371783753541599313964) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101272217) (lf 91263223513100) (lf 15101272217) (lf 15101272217)) (node (lf 70927023841345) (lf 1098982770468175928) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 105014032031887) (lf 1008908580776837178) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638307647519) (lf 9371954895824997842998) (lf 34638307647519) (lf 34638307647519)) (node (lf 1925351) (lf 792711603769704462) (lf 1925351) (lf 1925351)) (lf 3457325)) (node (node (lf 57728186064937) (lf 7822257240352062128152) (lf 57728186064937) (lf 57728186064937)) (node (lf 8486430125394151096454) (lf 116009483075620) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726059) (lf 9445777891021384646692) (lf 15906726059) (lf 15906726059)) (lf 3228021))))))
set_option maxRecDepth 524288 in
private def p28683 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x67414b81bb03b6084c1768cc1192603bc17f88030132029461b8c2b009a00c421a876b0e3e1c743c6800b0ae20b72401cc3d192603bc2e1819717c62f9c120823d0b12182430283270676331416c878d0e3e1dac0e284350552011c61b802501f6137c0c0847901b10a5e661819d001e01141208c2b08ae1814137829719891c966538009198e16ec3f787251f7a31dc12b8c2a8fd70c843c588090f291c963f78009198e16ec39287e79f7a31da392c009198e318422e87ef19321c947ab814d05da324c17f832d139a0e1c4e7472588ba1fbc392410585da324a004cc6108ba30f43f78c99033a04141808cb30012330410985b11f3a06ec65e8027096a3eec1df82cc8f4702b411787519f7e1cda004c7ef19320c046598ca708ba002436986cf198633242db83bf0c3217fc63b8725993230ac7ab814d04ae0ecc4e840099932166422e8c3d03da170c00485e308020d6433f88030e4a1d443d147e3879e01142de83e88f47117461e8c2b00621e6e7ab810686b312cc25a8cbd06470f3c02285bd07d500263f785991f72324c22e8c3d033a1f9438f87390e9a1e8c3f587fd0cf615bc3368ca70012330c308826f1855002665382fb185600241ac835b064e095c1748c77003a17fc12140098062326418c8101001202ba082cc6108ba30f43cd81db042633042cc85c3020a12cc25a8cbd079e01142de83eb0802178c3f387230f320c8a082cc610f36084c66085c30b32076c33c845d187a2f8c63a8cbd079e01142de81050bc610041f583e90a7213dc2604105832e1f8c3f2871b0e3e1da43a684350002001c0824c7588ba30f401b83d5079a1e6c1098cc10b8616640ed81971f861c6c3b481c506461e5c38f87b10ffa0f6c63a867e86470c8c64c4c758fde31d466186d3194d31d62db86190bf217fc63a4fc3879a16647e2479b88ba30f43f78f9d197a0f342d28037096a3f0c660879b0ed21c6c7e2c7af07b91e6e64c81ed032e10d4003879a82073d5c081479b987a326416683a706423d5c3cd81030e4a1d427d2cc2b0b6e32f42d287ef1f493f0e22e8c3d0fde3e7465e84b50b4a3ee464986790b6230ac6538b171f4b3ef463b809d04ae3e9258bcc2b17c6330c22b826f162e3f0629d84c29f7f20243ba4fbd8bfe18627ddcca70b4a0f3466486cf0cfe200439187b507b93ee60cb845d187a1fbc64c80ef0cde0bfc16e878b0e361fec7dc8f9d197a169425a867c9f73326417f81970cde117461e80ef05ba1e2c38d879503b60c8e7ab832288bb1fbc64c819d0082117466185b70376076c102821305d60bc46308cc1194e324c66381970b860bfc33786190bf217fc6628c77053e0cb40e282db1f6f1dac7d9c80b0f191176615845d18ee01043f78c9905d60bc46538c93198e09bc369819b0cde167c7d98f9d03b608141098c6119820bfc33d87fb0e361da43c584351f6b001c16e4fb3992618343f78c99033a115c7d981bb040a084c63082ff15e21a5418884d50d653ece3f78c99033a15d42bb85b1036a330454f81ed18c23ec60ea8fa9802a090222ec09d04b63ea4653445788ba144c22b4fa79eea05d23f7c27b1986329c615827518ee02742f982471f5230f47d38c9305da331c2cf8cc70da630f4018809d0be6091c30880b50fde3ebe3e8873e9f5b13d47d5c53b09813e9e018809d03323e9a7d4c5f303320bac1788c93198e0cb42cf86d30cde08c43ba871b0ff619ea7d3c32d04623e5e7cb87749f4b00d41e682eb05da30f466384b5016a0f747d1c73b1f4320143d94f978e363e5a7cfc09d04b602d27cec19d008a16f40dd4f9b813a30aa451c7690e361e54190429795c6228c14f82a918ee30dc14b80a504790a5e3028cc50c12181c5f18be715c60a5c63082a719660ce419d8c930a523e747cd8af09f3b0bfc64c4763900a1d8a7cdc38707262c0c52381910a6e2c6214bc6050c122b8c7cd8cc50bfe330c2bf88a300b207640ea8f9d19660a5c642820d0c7a33027cec387194e32641d98b029f3733145f38c3708fa0aac58a8cb30c5602ec58e8397148d3e6630480a904853e5e39b80b48fc31c843f085729f2b30dc66280a50c0a0902310c53309e6156a30ec61d0aee18823aac199009a0a740e340d790321d5206ac0d5002a035a7c9c04b0b86071a7c8c1a31eea009407a816e9f1f02a42944f8d814a17fc1224f8b98c232141438c769f13151c27d849d0ab53e1e00d800d0b720faa65fc0c71ed131d663a829f198a101465f4c7598ee101463a4f8583d207746274f6982b6060a20fc5491ed1104620f841109c53e0e30286349f030ce4174858704893dfe30382409efb0d2c363c6c70d8a164a7b0cf6103163dee0b28024886b170c0e4442f886a13442174f79879e12f42dc83ec9eef180c30085289eeb05740af80249ee7140c0a94f7190221f027b7c16501553db60ce819f043d3dae2a483f30876123423d4f6987e611fa379c6c30de53d9e62b8c8103da321a31cc605048918de31c857f0c6d3d9634e83a09ec714140a943458eb61f744104155847a09040b086070c1214a20a6c15509aa05321a1c3450a4e0d0a7b0c12f02c6062a7afc16703093d761e6848b07b13d6e32386411e553d660ad81849eaf30f40a08c9899df33146618643190931360ca81aa98533134019802d1851313667780291899) (ReplayFast.packedGroup 6 0x32140ce829519661b2c6308723002a02940738c3712ae257414c8cc50c0a174c11f838703b11c8e365872318c11b2e14a8cb30cfe32640ce86cb05fe324c19c823d052a32cc64c86cb05fe324c19c82fb0cfe067400e82e90b0e08fa365c67f03ae002464286cb014a039c61b829112ad1b2e14a8cb30cfe075c0048c85033a08f41208605198a0a4c570838715bd0a5633f8c99020a076c0048c85033a1b2c38d8769052a31840cb828f060207140e185c5009a3e5214ac723014a0a52391c1050412330433f8009190a067432a829719851c7602c82410afe076214ac67f03ae00246428c3701ce0a544ab46d58e3e1ce405646cb8f0a1b2c0eb810503b6002464280a5186e0a5416146cb80121b2c36a860519dd1b563d0867f03ae0674121832706aa329a365c105036a3ef433fc1b1020918462e486108cdb065c17f82da8bef1da440487850585167e38e800a896b16dc30c4357830203420ebc009190a0d5c0048c85096a075a2b4c6070a5112d62b48c2a87bb0f342d284b507b915a61238009190a09343f3435988a211242944105801232140828c2b04c6329a1abc5b703af330c1338c2a820b041464c41b790121e2a082cca7020a331c0ce8be317ce30ac2cf81b70aca159c2b485990b4a330465e8f9d04f231dc401809d045e1dd43bc871b0e421cdc3c7822b187a0bac6498357065a1b3c16d8cc905f60bfc0eb8c60845730ac04e8031015906de5f18009190a0414663822b008230f40228cbd096a0d646608ca7079a009c009867f0d9e33242cf85b7076206745f381b703ca31840eb85cf0bde10041ed87b30f6a1db4390872319261e94400830706aa19f4659866d0656164c2ff8c76836f010402281b71546187429c84c286b3010402281ff036e3dfa115cca70b3e002464283b11f4a09e463b880303320d641758c93065a08ac3ba871b0f420d520ebc5cf03ae017402f86ab0d46138a1accc2b0b3e3e9413c8c77013a06644018ca7001232141d88c3d00621c9419787a3185630f40188ca7013a0414663867f0d9e1b54365859f0c1a2f945f0856b0bea17dc28687cd0e521fcc05a87390e761c7c39087e50e9e1e6c0048c8506b2100433281ff0bc519fe2cf8c2b0012321465383b106ae19fc7d2827905d631dc61e809d00620d6c3d387230e7a02d21f6c3cf07d919fe0048c85194e0ec40828cc7008a010465e8c3d096a0d6c3d287210ffe19fa1abc10519260d5c7d2804105ed0d5e0cd859f0012321465383b104f231dc40183568cf7017c27146118dd618ca2cfc009190a329c1d88105198e330c369859f06b61e943d387210e461ffc3f686110ade19ea2b8c5c90bdd0d5e196822b0ae20d5a7d2c009190a06740dd85b10b6e330432a8cc29eff3f04551476d8cde1ed439188010cf904166538f7f0012041413c876c9f3701640ea47fb83a2074c00a857f048904167bf85bb001232140ce81bb05e20bb40078c3d1932324c1d8819b1f360d543d0871b0ff61e2c63082ff02093e6e0ce832704793dfe0048c8518ee066440182ed1932324c6538c2b07620cb4392480398ee00246428f8b0516200c02c8c36900731dc0048c85033a3e2c14681d50ba633123f7c8090ed11db66618c850caa196466086a5199111de390876c88bb0f4402d84770ba20ffa21ac5fb0bfa14a2115c009045632121d4c593004a073c2c980250d3e0bf609b8312845730ac04e824d04550b663b5810390161dda004c7ef033a00241028b1718ee040c65982d9037600340e8830719260bf41968ca685fb1fbc0048b1718ee08140818cb3033a0b640dd800d03aa174c66285f503a20c1c6498c2b013a0bec401845d187a04143c78ca70e42095c3bc823082070024401843502050b6622e8c3d0b76331c3f78009040a3e742d8842f06b216542ba8b1718ee200c65e8037079a06740e981d5008e016461b809f05fa0ea46598307192603bc337800b0cfa0b6438c42fd85f6117461e85bb198e1fbc00482051f3a16c421783590b2a200c0818cb3060e0bf258bc205033a1fec0dd85750aee3ec2401c2050fde06740cc819b18ee324c3fd81bb0aea15dc0e982df047d1fee006800f03aa15fc1204435840a1fbc0ce8327075231dc11f823d0aee003c0dd43a98656329a17ecc930cde041433e878b05b320243fd410388ba30f43f78009040a3e7465e82d9198e12d40ce810305f6329c58b85b7037600340e8410388ba30f43f78009040a3e7465e82d9198e12d40818ca71f4a2c5a081cc3d198e12d401b8c9301de04143c5871b0e96040a16cc009040a117461e87ef193206742dd81bb001e0bb46158c93194e03bc19482fd07520b643c5871b0f420d541378257198631dc14bc5ff048100260048ca6820b03bc16c4009852e32cc0048cc7086a0ca408244358fde0a5c7cd8c770012331c7bf8c610fde326414b8cb30602002466385bb032e117461e819d001e02940dd8c3703b6084c176804d1982324c21a80ef10053dfe0ce823d1efe0bb40b083469f37326414b8cb3075231840cb829b065631d63928c2a90073edc16c4725813a095c1aa822b0ae33efc3d042978012331c3928ca719860a5c63b82590be631840cb845d187a32641768c9301de0bfc19682d90f1e1c843bc8f9b04610a5e0048cc70e4a329c2dd8c61032e117461e87ef1932)) (q (ReplayFast.packedGroup 6 0x22246158aa5012e1c0455448898f822a94443c54709fa30f23e0ca9b110e22240c8819314561f044de4fc38d2a1ac254ac5430d1a2a543704fc1812e2aa42a186890d2a136c54b8a990d7a0ddc37047ad8a9a1eb226dc4db09c21eb61c48f5e8ebb1eb43ae4fbd8a6a126c2ad4fbb9986154a54ac38115291e4640387909f73201c3a94fb78d261a3c2c9410f821e0092677ca9b19de28ac0c68191137a2a944a585050a8e14dc7dc855a99df2a6c2a68cef1f6e2a9429b855b12963ee624d8a9e8fff1ffc40b4fb795363ec40c989bc9f63221c44487c19296056c2a68129030632643e0409780fe1a4404b8a9b0e221ac426a850509fa26f45528fb11f6b152c1c886f10a4e06127d8c18f14553ea636086bf0b253e961518eb69f2b152c36183970ded3e2e065847a9eff12ac2604097812e1c3c552894b074e152c44388890322064c51589bd193204a42828f591ed21bac06180cb152a0b340848aa1057a053c244862901ba3b227bcc53d092210ec22a4f778b5618627abc43708b51f6e3ee87da812f025c677c50509fa26f40c98aa4812f1a4403f86b0812b0254006809699931724663c5ab0bdd131e34186850b2501fe2638aa90a9601fc55284fd0e1e30f25f1c2df068501fe03f8a2b198e2f8c54d4cc7898e2aa463bc71117cf0e441e14be3898e2aa42a588871112064c4de894b025232640ad8f690f83030c084816c898f131c55346d98c4e1b8a263c67917c62a643438aa3098e2a6c6158aa50dfa1af4298854300fe28ac0ad880f152e1a3436c83770f821b8236cc4e7095212ec07e86d8901f15341c68135030901fe4438889031e26f44a58113029a05b4039c07300fe3dd23dac50510011b660ad8c7702e1131e29884a906ca0d3c36c8be7102a131c3ee87c5097603f4298880f152e1ed455281911456064c09a89bd198b14140a84cbf82b605ca64cc133197d31860b280c303052f8e64c8a2b17c62a6c66289bd02c2044c630853702e133165f18a9b1932063451547938f5a1e4a5f1cc2b154a058464c8a2b031e26f4089816c8f832f8c3e04c2b8a8e13f46154cc38fa6330640c8816997b0b7c1874cb38a861a341b586e0993331dc0b381729927044c0b84c8581fa05b263bc53d153d31d62a1868d07061b82630c1911549203e346836b17cd0426088810900491ed663085470a6e13f42ad855d0e1e2a9c55487b506ba0dac1b88a97145604d47ac47b58e1e2aa436c880f1022206c2a187b51542123c54f4c618a622a9a61ec5370ab930de408880e985714dc38a855c95d314145744393872604d47af4be78a861ae437f86d90dc22f964078be39022206a5f0c6c30d22152c388838b0de12ba60948150900717243774801825a05423adc7dd0eb51ffe40c87aa8db31bfc35c86d88fdb04a47af46218a8e18823f3c6870fcb13dc35841ab807206aa3dac6f90e1e2a9c55486250d721b8a3d9c06b0ed31da4404872a8baf175c2ea84e28f4f181431947a38d861a7437847a18b1615fc02981d48f3709dc7de4795848e18620d6c19503591ade18085c50d6d1dd62e787748f1b029c294478b8a02138a3bcc5d30c0a3ea40ec47778bfe08fa3bac05903b11db634886b28e7f068c18385cf041a074a39ec5f905051ce62fa82a3013e08ba394c5cf041a3e6a393c05709c51c962e486328e43027c14e822e8e3f068c18381d28e371a54365c5010bda1aca35bc19503be0a9c0e246af814a090233fc5ab0c2d18463e8873f0159171e3f7875e835f06540d7456f81560ec6289817286b70fdc0124331813a02d2197c1a30afe161c0ec801705d10b9e0d18015003a07642c082e8852b026c056422d8b5a17ba115c1950b3a06ba082c0431ef1002608281b10011028635784d30d6d002608281b50012321405082091982192432a8cc51986075e2fc861882d305ac0b4802481430a540048f8b18c231dc0cc81d7020a076c64c80a10456324c17f81c50ed61c7c3bb878d194e0cb4336856f045908ae0048c99190a1b2c050829500123e2c6308c7703ae04140ed8ca705da331c1158cc30be61b4c1ad82e68457041400482210b6208ac2fc867f0c3108ae6628009052a3e2c08281d703b631dc63080a10bea08ac173c1990ed21dd40e38005045d03e64058738814304140d88ca7014204140048c610ad6326414a8f8b18ee06640eb81db190a0ec407c822f000a17dc0e140f98012321464c83b10142041463082951f1631dc0cc81db0eea1ddc38d871f0f2a1dac18f81c3000a1c8464982eb1ead02860ce8105001208842d88c610b8a33142e385bf0ad6326414a8f8b18ee06640eb8c8517c62f9c17f830119260bb46538cc707621c94198832f0c22008c17380f90b2617e47bb8cc30a561b4c32c80a1045e1dd41adc71b0f420d6a050ccb3198a3324375829518ee075c5f28be1014214343e7872715d2206c3724611852a00247c58c99020a088463085c5198a067417f8c93194e1c941938c8507620c0465982fb03ae0ba42c3861107922b82392c009190a0ec414a8c77033231d2391c5870c3108ae38d873705d608ac61e4721852a00247c58c6118ee06640eb810503b615ac2b6822f0eee1de438f872119321dac3c782ff1f6a070a38cc77908ee1d52005c71900150a560048c8519320a54365c3b1194d0a5633f81d70012) (ReplayFast.packedGroup 6 0x202e2238528901317b421746d98d721b62403c43f004920163b28faf016d1ff602a84e28ff716cc2da86ad09ba10aa3fcc131004915062a08f568fe317e430d47e98a9a3d820aac1a102a90c0e34683028fbf068c7c041ab8b5206aa3bbc19f0eed1f760d087fa8e3b068438e47d183421dda390c1970e411de60d087788f9f079c7c242dd83de3e4a0e1c1970385066e0cd82dc85b7066c16d41c7832e071a0e2c197038908be0cc822e846306641184233833208ca1ecc3cd07b10f6e1e683da87af0f341eb41a9832a06a2234c54108d112ee25484ba896f12a425b45538a7e154a370c5430dc105f62a2817c8dc7150c37146df8a861b7a373c5430dcd11b62a0846c88cf1504233446b8a8211aa0d3c195034d1f2e3ee87ca8e9f20143a7472f900a1cba2b9c80b0ae5167e405859e8f9b202c3fe47b190161ec23a6c80b0e991d8640587608eff1fe43bf44cf900e133a3e4c8110f911df6408877c8a1b2064286478190321e023d4c7a90fd11ede3d487b68e931f443a447338fa21cca3ccc7f10f31002e404800a8e8720243a145738fbe15ca286c7cd0a191f263e7850c899f1f2426747cb8f96133a804c5c30393065c0e44aa18a7e2a82803c15b1fbf04a40c246e58a861b9234dc54b0d353ef62a38fbc9fb714147ed43dd8a063f7a01bc03707b91dd60cf87748e73066439c46af83421aba7cdc19f1f3532662a68c989ed315347b44f8d83423e32802c5d31f051bce2a586f28c73068431c43e5879e0f921f5c3cf07d519de257867681f712c407d41bb833a06ea0ecc19f03b108f60d0823c8abf151c2af455b8a8e156a2acc5470ab107560cf81d483a7067c0e941d1833e0742261c4ab098512fe25584be87cf0f3c1f343e9879e0fa223dc54908f515862a3856087ff0f441ff42458342091211fc1a1047d090e0d0824284830684120447d8a9211f223cc54908f111fe2a4847e8903152424046f78a961bda377c54b0ddd0ba60d182e8a00704b47b141898a9a06220c1c54d030506162a681848de3152c37846f58a961bd27f0c4fb1fc11ca60cf87289f3306847cc4b1784ea2c5a576c0250212049c0a7475395da1d4a2aec5370a8e13ec2ae4ffd8df2221a576c4fd12ba151c7de8b028ea72c247fd89d11612063c521854d12ba01fc3a9831b15da200c09a87171ed2032c57082cd0c6e2c1415d86291da51d4e58489d112ba063c521807f20062bb47fe8b0100ca1d4a7fecb09031e290c4ae900315da3ff43a950038a9a01fc40181351ed2032c57082cd0c6e2c1415d86291d4d1d4e584818f148625740918b0b16123f3c0ad84ef0a7e14bc2a987d7100e1d4c0a4900181fa3ffe7ec8b029ffb25740318b0309320b34075418b8a9a062a7fdc70716153d662a68f58898313dc29d84ab023613027fcc51502e13fde09081231486200c57643f587ea138a7ecc53d02dd3f3e2448fd91f9d130634384c09feb056c0b74ff3831e290a7f8cc610049061e2a681869007152c4014fef960e063c521815b1fd9200e09a83991eb11a6e34d88029fdb14ec0b94feb8a920fcc2714c618a9a31827f4c41709c53f862a38fe08f8b1f1440a4fe78b6217ba7f2c1bf1c893f8e06180c700493f8629a84970ab51ffe3ff83bc8f73201c3dc4fdf825202240a748179032150c40b86e08f1f20143c74fdd8d7a150c1bb868d0dc13f6e34a86b49eaf1994233860d1ead3e2e2a683f309263e2a7ecc0cb16093f5e21d8458897312a425c4fd58a8e15723c1c7f90f060aba7e9c19d05e93f4634886b09f9f122c2448b0316023dac5824fc985ea3f2417b43958a960e527e6c20318a53f2e25480fd09753f2602081ba8f8b1f743e24fc78a8e13fc2ae47bb90321eea7e2c06519753f063138ae2852f068414b430387020c0a7ddccc10fe53eb62808b128fef1fe43fb4fab89aa138435847ed8a9a1fb27afc54d1ebd3d9e71082031ecd0c0e0df8302952b1fe43c1411d821a045c012410f823a043a186c4ab0a76046c54a430b8616138418647a38a2a145c1a343938a9a0e4a1cac3950f4530f60968c3c99df11d406a4aa98a9a056c0c18c9901860374084814e954f12ac7d6479d90221e72552c53702e52a7e35c8c748f8f20643e384ce8d2f1a5c34d8592953b14dc65f4a9789563eaa54ac4f9098128ae07e8170937b207c3dec7f90f79252e2a683971ebd01fe03f8aa5185633ba36cc543070a1b623e0c387078101fe3e0807f152e025c515818f137a203e08987b4812f056c407407f80fe2a9c297809715521ae437c8543129628ac54a8a9f102e140440c8a9d0fa62a824a5c07f154e14bc04b8aa90d721be42a1818f18ea26f44a5881710321f4c5508a9d1f630224551c11302992a86276848b0aa52a7e03f8aa70a5e025c55486b90df2150c54a881710321f4c7e289bd09de154c4a5848909162a8454e8a9f01963daa54cc5cf0bdd22267ba817280ff2a64515888918562a9403f818f137a2a6e28286b109c230f254cc94b111230ac5528fb1137a13bc04b8aa902b6203c54b868d0a9a2a6c2a1807f1f821ac426a84f70a021eb47b48f5915462a7454c80cb06ba14b435e8aa10dc212147dd4fc1911230ac5528fb1137a13bc2a68a9b012e2aa42a184e11f823da440b80cb10322a843e98aa70a5e12242a94fc5825230f608981509537))) (q (q (ReplayFast.packedGroup 6 0x13b42458816a18f34a46e9826d1d694316142823ea18717ac359466d8cde19b2860c03f0b5e108c1f450bf8bfe16dc85ec2790c3512fe08a84be989f42f46ef8db703d6313a85ed0bd03be07dc63150bd9936078471750a18fee1f62622cc4503ea07a41008c40988b31140fd81e318ad31168508c44a17737641348d309cc339846f58d4904be3aca730ce611a5609746794e6184d2098c6ea4dbf8076024a689c47b0c69339e6738dbf1cc209a46894dbf84a2094c6994ce79b7e376c12b8ce69b8f371c6f482531a8d371e12b825119e1347673e8d1d04d2371a85cc2f9214f03d41744255a172429c68b825519d5429e12d90a6a173352c6f682531d0142de85b825704d2372a85bcd2104a233d285ac1e303d2374a859d0b3216a3a3412b8d58a16b09641378d18a1673c4c73c825b1a8542c600c801b0d2d42be73c82531a8542b6856848b11d942b64788487120542ae6a882531d0d42a64bf891f031e24e2853c26d1b854296302823ea14706fc71b50a183de36ba84fc3911fc5427606780cd0049426e2c185890c6942662bb8634a12f05840b950958a16119a849c5150a2e0d220bbc4430049046629d811902ed3f8e83f8fe2a1233dd47f64fe39fc63dee83f8189030e04cc7bd508f8d2e1bd2846c08100ea00920b6c16d0a2e05da845c49901d5422606580e8a10f122440b50858d7a205a841c167030d420626a84df086103261fd80c908f541fe0b1812f030940de81b83d89e07058c78144db8d86136c3784bd388ea128a586c13316190f1616283c48abf12542af4b5997a618a45ac507d89a613547da507b850a3e3413e500f8a2e14541c8900f20f30e443784ff79fee05f283bc16102e141d636086f6a0e71d8c39d506da0da41d48398e5904d2344283ac24904be097468b507384a2094c694506da0da374c67282571b7941b68368ce304c6370a838c24904c20974740506f84a2095475a506d849a092c675506b81e204e2834d069070a0dec530506994a60df45955067a0ce0ddc1c18a54a0cf0dfc1b9838114e1419602183ec99871b946618552884b109420984e2a0c717342e584e2a0c314b425d4817902e154a82fc54d0a960e9282ec4a907e240a282dc53d02e5416616282848f271e4c4114ff98a4e3fe282bc38705be1e8a40bc8170fa54156007808ea0a70294012471d814a1c72828c5ff09693fde7fb846ca09f0f4c294504d87aa1152825c5eb0141412635a86f10dea1a14823c5c91f5141161bd8ff2a08717e42c950418e223f4281cc69d0c5e40e2207c00f081d40fe3618346a07b3e8c1ec503b8bda1ad281cc38f1f521bc281bc7b70ecd40d627f902ca06718bc3168592a06316d41f4502f82ca03340c143ff87fe138a816c5371fa940ae35d850ca053049454f90278d1a133c40e5025822a14ec0bb501987e611e27fac68f0ced2c0e292845892bb032401247978a7a3de421d874d87d616d422c410182021d343cb48a18252318464c8108913f1a4437741498a7a3fd2039cb0312ba052444f88a120323f64039814c900f1a3440350238bd6164a810c5bd07d9407e0948f6895db04ac576501d87e6128a80dccc10f761ae431286df099611b2554c12915511f5e06480c502121f5a80cc1130291405e029821aa02b0e640c25013823612fa3e2c7c50dad40462a181230d1a1f2c41086de829305244ae49bd88ce26f436f500f89c20612806c6910e2d402e291845aa003013c0474fff872e3fee36186f09fef1ef43ac4fcb8cf23f2a7f9c6270dc53fbe35c86de9f9f137435a4fa7887a164a34cc69905c619da642c50b0dbd2c2e01d808e82631b0c29440fb826203ea584c60d0ccd2c1e1f9847a960b140426f84e108561acc2dc83ec960310fc22a4ae18b661862521c43d0a5105260a48b0293a314dc7c447f9826e1fe20a4c149101313f47de414993a22c240a48fcf1fe51f5e29e8f7902de0f8c7ba440f8a7a3e9a0a4c149081e126c58147c788da26f4371440f990a2744584818f148605242078b028ea73fbc25c440f961614bc0ad8c9909de14fc44f88a1093212447ec8b01160a0fc438385530fa61f543eb8cc11ee21ee43a984c1160e12a440484bb15c21f1c33c840f0d12176c08b86b3004a13546304ae189de2c2c29787070aa61f643fb87d51ee21f4c3dd83f10a7a12e41ea84090a8218a45704c8593a22c240c78a4302b632127f7cf710faa154a586c12f0049201e35c86e08ea7047c26681211fee290c5868f590c4a1c041ae86e482933e4c4e88b0902923fba234c5db0d6503ee17080fa8293052458489d109de1d4c0c78a4308d214f4581446982b611a40408fff1616326429688071ee21f543838552900f227c45084b907aa2c0c086880708a911a629684691ff6154a0a4c149028227420a4cf9302913ee6314846c9f2713f47c2c5370ab53c0e09780fa9013056c0868fd882932c2440489d1031e290c0ad9001161614bc27787070aa61f5c7dc81491fee1c5c781480980c6274458484ef0ea604fc0c78809148520662e981d89013056c5848b0b0a5e3fec2a984691fda2c1a234c7d30faa1eec7b884b907aa20245818b010a7a3de422a881901ca2c1421b80b908d10bf60e582fc9f030bac10483109ec30b7c1854f5789ba1aca40cc3ef07e22c14065843b08f5204631383810dc9) (ReplayFast.packedGroup 6 0xed477443ab875e0eac74f442d86c629a2038c433085a16bc1f6406f928606444cf400180de0004038502b82b240aa441c2f905e619c4174486f90da21bc01248819102220c0124c9382c2324a890c0fd02d943c62498b06826712542ad84d109aa11ec292818281e304cc078802494d30d7c1b28a68a1bf245486cc1911255406e37d901a8ff716ac3fd50958bfe461a1b5c36b224141be1c29138a0d3093486f506789124362408c68d10214176097818289b70e5c26d4249849241ba80ad0690dba419a36cc6fb0db123ce2a588f28abf14dc2af45b98a5a45ea25ec5b9097932ce35c8cb286130174184501380a243c2580c53d160106ae09a9014832b06540d5477784ee1dda63ac1290f59311631290950dc505de23f847d07f605da489c48507e2119a485c167030523ce25683d10a0a1a4427148f185920a02477c0e901c6022c24f48699092063c43448a59d263b1c1258f24904b13bc27589088d171a2c47e47e18b1215ec30c86888f0f120c22a468b8c1e2292344c53d1e99177e29e845a897f14ec25f453387a616241e88583092a4652279c4f30a66404a2eec2c90791150638a84fd0a6a3f5221cc6910e2243d21e5c6c90a51055e61583cf0b1215ec30b853d07a6186422a848302e605842938157048e18341d383cb0b1a16442c185450d1204ec090818f1b8e209446d890f1ef2126447586bb120623c427883f111de24441be86250dc63fdc40e881f01761ef43fb854108ce199c2f085dd0bbe142421c82c3099e1e1c34587e08d130f3c2c4857b0c2e14f40b985270d121b847bc88ef8d221c4462246e18dc205b2468c50520811a260b686890dc3044c6e34689879e16242bd86170a7a0f4c30c8455090605b47bc82c90932244c2c4858d0b22160c2bd88eb02e60584477851b02ae05b425683d111a21f4c06b8cc118ea1b8434484cd11e60df4371817d0172038c48585050296138a485c62510b123ce4289189118d23be35e86b911b91b86370835d078123461e78545233612fc8c488ef121e240c478890911a213a482e48ef91de2414479890b0a5a4342477c52f219e45ec477519b90c2217c8678854a3331fdc3325197848a09f27a6c3cf07a6116a7a5cf4b1d8a190c7a651958c6611e28c9c49908a946463198480a30308440dd4dc7907e063c4144c45a1361bba3e7cc4523021f3c6db81f318c534766e38d1ca31f069412a826b216d463619d852889f3431413f44bf89f212fa8c0cc45190e37540f08e2091d71be42c991810e0e1c3438088eaa317084c7e44fb58a4e05ca489c11310c523ae47589130d22462c26a850510c2063c7da8882a317152c34884ad00460f4400d84e317ce0f0c1c791010271462628284ad07a21a5409684e2a30f09dc30d518583620b1411151818b2646044738709121d460e5f0838f05d146062c9918317c246028c1d1730b26236c01088c5048a460c45782c9107d460e1138247121e18641a8860f1d01460648886fb121d45fe0d882f4a2fb435c30b85fb0ddd45ee27385528f8b14c43e284ba897b12f41f54cb38dfe32ca811c5e7204545e63078666a2ef02948bac605048145ce37c83c8a2e3063c48c516f87060df4575516d889a1f8a8b5c351215145a6006800f01b1459e2e782050b6206ec00681d4868f0bac1a35159976629ec0c78a10980b08f411f800f22b12fe65198acd031e270a5f5cc0517ea2fac1358bf8a2cb068c0d0834aa2c719dc2c942dd8c16164a0cbc19705b9171e2e381aca2c3014c046515f831a271a8aec193134d456e2dd81baa2b315dc0dd5157a28e06b28aac19113e9454e0c6819113b545462148092a29f173c0e94bfd97fa2fc45fa825d17d52ff68a78bfd04c630028a7c25f04d230328a6c5b1042a452e01e81ba980b30141368269182545263b2873300cd451e3998764a28b15fc30d4c05980209bc60247a58a96151c38b478f8ea21ce216dc7a50f1e0b6a8a1d125035d447688e8a7ca2830df45b045678ace066a89fc5f3045d2d563128b54a27b174c0e9513b80b207425c3c385170d44e61b88383165944de01d8090a26b014c0ea513380a60742898c053225f173c0ea4ab18c4e18945584abf8092019a517ca2f14760dfc55f4a2f870a0e04517512d85920f02895c76321f544a62e39112a24f0dc41b5836514c1449683980aca247073c188512187060ddc535511f8096442a88ec375170d446e2e981d4a2331c34381870917b5445e02581c8a22b17d41175113809a0aa4885511180a60092556caad156e0df4516510f897a434a886c14500cd442e2e281c6a213184c2c95107809a170c0e35105814a18e23b9c7a90ee5245e4988953031e245a881ca31031e2702880c11302d943fe1788170a1fb174c7cd50fb8066069a87cc51b0a1e05ca87bc05901b143d628286b4a1e714042828092a1e3052c83550ef806a0f64876cfa3015d43ae0168c4ca1d3017c02c847aa1cf17fc13b86aea1cb17e42e984750c69438e0198c4ca1c31edc39a50df813a0a1c11750dd8c561b8a86dc18f03222832184c4e10dde1bc42e9830903b143662438bbc977312242458bb8a1af17e430b50d580a2052c6df50d3884616bc01f83ea8d5b16ac2d986aca1a313b4242855281e703cc0518024a19f13b4866c52f0aa5411635e9044a19704d41c68188a193)) (q (ReplayFast.packedGroup 6 0x42dc137825919c5066e337819aa51700bc945806aa53f027c39c80c10e921dea94ec59d035915b617f856ca537077c0d65299838e001411752498dfe4922079c0eb01d205cc0b6808300ee03ca622ccc10f761894235817b188904ce24a8132a52f24640c68932a52b07840f98e26a52701cc0c98964a03b4a3c80e84a6a1bf437c490529199621024790528f8a0213f4253528d88821202945d14703294a263139266a50f029412252858446086c02981d88de70e5c0b38ffb0de613848bb818a8adb1fbc0db91170ada066a941c59b08120004940d0e107b149fe052823ca4fb0564092837502f949ee0249279805201aa67ac59b032e0f643d8876a99cb33d4672527782ce1b0c7ca9177069149d63038242a09f15340ad904ea4e704440b6446b8f763304235456189fa15821fdc47908fa0fec068527183ea438a937c04d0522071a927c053040e024a6e8cdd11bbe07a46d850c782b6061a67accf5218e097412f8d4aa18f33d46968269218d33d6135826d04c234a2672ccf5249e339413790c6a49f09949274cf59bae33d41318deca4db175c1ff526b8c0e08fa265c69d0ded11ae236846b09963212934c3950d3a091430386ee8267032c09985130a2e11ec26f8182a4cf0e040df8e48a4cb1b0c377526388120f62930c3390c711ed6282812d20061ed434a8fdb1f860bbc10b91310621497e27e89571f7a2b8a7eac4fd0e1e3f52304c60904814976880818f1395496e0658ae4a4b313f4387902ca4af04dc1874b418e0e2d025b8c70716e1473609686951d4141ae2f485e51f51418602b906a96cf14bc3839218885b2d9c21647fb8a021fea82ec4e720c1058e0b1905c865f18248e642e7860e0ce4173832f0489432638090c8a123046484850298a8640a2914d22908a949563698c8a9f9f13447e747838ba61e9a3acc7830eb1494e10682d2a4a305847ec4bb18e1a2ec2927c26719d549368118222a497179435a52498d721b6a622c6e509963112923c6b90dc52ede3808707176d49161fc847a94531c043838a2886070c6c18151ad887646b25cec48b1739490e24880e69f031a5417a80a10d6216c426a850106223e0454c4175822e05d25b0c37916c1413e256904ea483116c22b843b094948fe21d847ca47b12c425782e8a4331aec3079218a09b413425c40fb821a03ea584c43b091a48e422c8623161148ee29e8615050a16f422d52398876123480c52378d3a0e3c37a4b9d89122e721a2c34502f9045608a814ca46b0b5c182523387aa03f425c523189162e6a7c7c5b507d9281e0c78a0696573e3c0538240897b010c25e436986d22caa3cbc4910f2d48be0d1819f06292d9e1b88b66a45b4284334522b83ce447a50ac1a303420d0a0b5c18d142904c621f816b02613fde24383f101763fda914c5b50c31489e0d882c7050948961bc8b42a447063c50452218afe18625c4c48b09122e2290fc485178548762928172a4371f6c8684ff786f218a47fb4fb987e23ee290cc3510db51c9e02d8726a42f2c0c82d521582fa10dc05c80bb21e22f12909c2c11389484601681ac8e9b1d3422a4c938a7a324a595c36d1655483e21d849108b148362d481aea41701640685209891e156a903c16120b5469615f9178a2830e0c8a0469f8d3e0fd24aec0d7024a05641ba895d02fa10dc8d252058b6a0f92038c3f3092601c2901c4370f91480623b873aa2ff0b7c8bf51ff8aea18d28fec1b904fd0d6e1e8835aa3f703e439651f9a0661bba8fbc69d0ddd47d624a80c8a3e7010c8184f8f9f1e05528f8c19700961eca8f7c2bd057e2b9a8f6c2bd05822aca8f5c37106da2d728f4c385167d479e1b68369166147168e2872aa3cb18e48e691e382be14a28f0c2c704f91f0e3de87c29403063450051df81d611d407151dd83b20fe42e98480a37b15d48de43cb8b1a16241e983ca8eeb08643ba8222a323160c1e8858907a646428edcb7f06fe2d728ecc2770c39475e02780d0a043011481051d582ba0ba285cd0b905e9474e15d8e18a3a307440e9805d0bad473e3fc84e2a39b02a412251cb8bfe090a6d3c19d034209f261fcc3f1b4d472626984d506210cde0ac86bb066d41660d89058a38f14dc84b51c58fde070a8e1ce632151470616283c8a37f17fc30b51bd8afe185a8ddc5ff048946e61fb807d086146de027808ca36b1aec35c8ac2987f05040a28c3ea36709ec30e51b18d3a1bd28d7c5790b0e185a6d3cda7027e3272815c351140125762a2902a818b03144ae4aa7954e0df41c28b36954f2e5c1bc8b5c898714ec55384c2a35b0fec24051ab8a7614a27f5c7f91fd5405e8c281b1202e023a07dc15d01f53a567948e9504b23d428d4c0b921e10f7645083dca34f032c7b4501d8862407421751a58172120261ec5031879468e2da9064a343082c8cfc0530121467623e848107e6129a261c7e30985466e24180ea866b089c19a519586fa42128c3c2cb0f81449e77083e696cf0da41b18b66885b449c2168a70a2f7003400780d0a273375c1248e5c9dc3045c0b64e8d82be05ca731ce631d1a3b841968f129cc744e474083291cc544e6199832b1db13aae1e884ad09c522460c8889095db1354576444382be110c0554ea18346067c1884a6994d20ecc1dc8eb894d33aac1da8ef687570eac1d983ad07723ab21d5c3ab1d42) (ReplayFast.packedGroup 6 0x1bba7e3c5351f8d45c62fc91ff0fe11d667fe8758a09319ec9364b298d2a138a0a9c531261904ae09581528eb31d6482487070e022ca283ec123060541263ac8b250df62c9a70bd18b05e9325e0c789d891670e1c1e148b1a2e224ca3accc970eb2385c45888b30df21a449318a4f072241f48248fd0a4c7063c88089dc992f1d645924b13805e498a3acc7070eb12b8600d802302723aaa3acc6f912ca1d6497b8ae100e51d6637c87591fa2140458986911f56028488089db0f6a01fc03292f700e62f8483e8afd149a0de464b831b15ea38d61c783c2992f01fc71a85cf03a607541c78053192d38d63da8e35037e2bd41c783129c6b38d43678e2a8eb31d644b24c9f8d22140483586b48eb31d6470b4c33993e31bc1518c328eb31be41e186f90eb201fc570c2cb07911d661c78af50eb215fc88089db0f6a1be418d81bf15c24c3c44f85272627416c58c530f8b92174c71786511c611d663da88af115a1a4437c930f00fe1a143418fa925ee227c37880730576188c819835d07220e3c5f08b1f149a2bd457e80bb037e1d6493e53119c5e07d470c530f9c2e0b2c8b9530d89d212ea985cf0b18b94c2624c8458a08f1a4495790470de14c1e70d8d7f053a3962982c54b227a4744981c51f113d385e97b80729c0b381470d832d1c2d4c060c78a4890cf211c0c78866a5ff063c5255079831e27320c4c189030e13842939078a5fb074c89d81d10b0600347bd52fb939a04944d452f9831a01ca97bc7090e1a2c9297ac0bd0e921dc2979c5f915c10fee1fd80d499eb10240178cf48adb03bc2b652f18096170c0f781c8861b434c10b8423061a0252977c20d15314bb6940806c8cfb12cc33e5181807a46027b1c02924c5130e08d84c2810f021c7b152eb8a021a5481d52e9961a138a973c6950a0a3f6c11686b08f8f18ac3e3446b88d616e2642cc8512253fee3488ffa9fff1a447ff52d58bda4b52972c6910d953dfe0878f7ea5c7418c2f752e184ce32aa54bc11b152d47e6280869120821ad4342868320d647e296fc5010d694b767708fe295db2bb40a952db8a7a056c450816ea5b3149428b849907c6115296bc37b0c561af437352d58a0210ca561c4750c6d28ee29e921d08b528c6518837906f628ea518ca31070a2b0a849d093212d4b4e0d1819f06154b4638086fb15b1498e2cd92628693059c361839706914a662e285f5053e4a6226bc7ef1f7e1d542b58720882f136426884df09ae418c10b84170bdd4b3673f8e3f053a363a614c02f18514b1679b8e87053e3912961c2bb0c520aba75fcf990bfe1e341214a618ea208ba529c12903050da62c382e886bf0da41af8a6106c2294a1afc35f06ce295275ecebb1d7e18f475e4fa39f4602d292fc40921dd21ce0ad887510e63dd21b4c36306d1488604d914384da168c8a152118aea488277ac5a724212b9e5998a5706ea2cb23dad25f15cd172e1ca926b214a1bba208c5cb20c6104427b83ea8f1717bc34a878a8ce319c439fcf5b1e4618f479246719e4e3cb43298f30849319c483882491cb119c66e98ded049e370a0a3c73f028e2cdc1c58b5d077e091c5ad8671240e187437d860f1e1119c60a38b37070e4b0c5598b3106364b420a3cef516620e3c5ae92c10ce24b3457392c51dea2cc41c78b5d0d7a0efc3da89eb0cf23bdc0a081470d0e2d6c5ab860f0f894b2677b8df103be391277ad2d125922d6c77a83510e7d3bd633883bf1dee4b345ad8ae70c1e3bc42d98ef4a5a344044f552cf84ae09446794671877e19c405046cd80220ba2338c6710426230c4b782c90d994b2e1c4838d05d11b362d88fc90ce70bac0b646718ce619c4366873fa59a2b9a338c3bf014219cc17a82f9077e1cfc3388df11c8a077c55982171962051408989ea8ce30bd433882f901ea4b2a785c1f703d636ca73bc5c90bf223aa54dce3d03be37a2339d2cd15360efc77b86731cee3bbc2d58ef596b6186437d85fb0bf2227c5ae46738ce63bd254dcf0b05ea0efc9668ae715361b3c5ad4e778bb6028254dcde304a209ac73b8a9b1e114b36164896e9e170bd433882f901ea0efc78592cba3062d74960c6fb16b52a6e19c87d08d9b2d6c1df8351166e0e1c5988a9b259227aa339cef10d9a2d6a338c6710ce616042bc83bf0d62140496052c986364b0c55952c7989231c41298c24a58b0d445ad52c1a5824b0e165896ea5830efc2f780a0a57f084c2f748d1a1ea16b446852b78b4609b487152098252242a0c2c535241103c60b38185218e045c0788173014a424a4cfc2350049261e58b83c092530e241e1406f9252267c0378c2b130d265640d879d066924a64948995128714f465f49299286063c8808928866b1aec1a883349fe71ae47f9406fa56e01ba95ec1b12046086a521ca430b2532f634a8cbca577059c55252b980be075295bd1011252063454e894280df267c0378193256a24a27c2c4ff1f094ad60948113198911ae23587d2a56704d47ac407b825601ec7b952b18d0a16ac05046df8d721bec36f47198e321c82957c6910de94ab63758636a557173c7cd42dd895a12bc28e851f05b92ede5db8bb50df62eca954c5af07d54a9e20383d8a54b091c30d52a38afe17ba34fc12d0a061a7a118c5f3046144a689481aca54300540078090a16f09e48a64ce3802a003c046425584aa)))) (q (q (q (ReplayFast.packedGroup 6 0xf1c09790c7017223ac244862508d6130446043c78b1216342c885830af60f1c2978876878f23ac8434303823e1504462415782ae1a22158c13d023e15040c788c4827b047c880884a823f1b74880854109e616242c1837b0c5618ec370811f10be04f42a6830301720ac409a8b21078e2cd428086f910b62154242846a856318ac1bd83270b1a008c2c1801b05d2213c0ec868d25ae207c54a82b1044e212416484c91c520cb472144c9850e3a7417f8ea6856316241938021048a0ac42648e64860716241938021048a163401185830036432c174884f03b223641818e651c26132617f8e748607089c14e828b10920b24712413d8b06162431d83270042091488084f30036211406c80bb027a365c6be822710920b246c182871aee0c1c6c2832d1b25047e36e85830b1218ec01084f30a82006c18180d9023d04f62c48021048a160c00d81d9074a365c724829d1d1d047e3158589064e0084122811f0282362473a829d051638cc5928ea6823f047c18184c1104a0dec35e83cf00260f4c0118021003604f40c788810a5e1bf486e882110f21f6c29e87870aa504f6315837b0d7a21fc487890902b202ec298817d1b261d5c3ae8f71104612ec36790dc823f0c0c315837b0d7a004c01180210036047c26484cd0242048c43f886f0d2a203459a813d181d203643e852d21f221642808eaa8607025c181812310750c0e41d868d25ae20743c88303101a163436e83270b121b2434692d710421f6c1bd86bd09de16242c685910b0615ec0ad904f20b614ac47583cf07a2434440b88ed111e120c28085ed085520ee4a188ca8dc31b8441d882c8dc31504370483b8dba1624193858d0d9220ec29e904e91b336146c482ff1aed09568c78254919b1c4495748778026008c010801b1101216600980230042006c43b8881090a2162430c1fd03d6389a42cc6fd102d15062ef8541185623822a0c4fd0a823ef441c45df8bbe216488084fd10ae3ef441445df8bbe216436dd10110bd177e88085df10b2064442245df90b213cc46688f311b22184297834f0d762364260885b11ea1f5461b86db0c1a0f3c1e985df10ad23d624485b891e7216419385890b1a1b2495a904f0a7a215a471c48909e523363858859119a218446cc12911e52336382854d10b20e9c193886323120e74803485990b206340c9882d10fe13f47de887890b321642c683270b121b2482785370a7a064c47d487b8246409c7ee4859831a21640c9925910fd216692c8193101b056c82d88fa89e713cc4839259120513ce48289032202216457188e309e620346608cb3119a1a5427e887a89e72b8c471890309e60d3c8e388d889e713cc480853115c6238c92489030a6e18347a688f489e70f3c279890290f72bfc43d4903a2022164571890311c52cd627b86951d55240e0c9890290f7063443d439f82c20e7a592c58300362c92571cae311b2481c47a4ae3895a0c9c571887b0a9a056c63b83cb0a7a23d2571cc2b15c50f1e2c1801b0d2a04d41c68313078e2c9616581d496431a5457fc54d026a3aaa571c903031e440442c49e98bfe1aba45ecb5d06c22e5a45bcbad0c522d0a2acc5350ab122d621a8f76913b102c000489584ea4602423c5f320d1136e30e85f90c3215d42da8f790c6904be097894312d9052601a80b4819b052406680cf023904be0978a9d02b6416c5a5412f89b644040ad8847112a04bc1e486f9112a04bc0ad905b072222743468b4e825f0b2c164812e913b056c82d8389072222d459c86b9113922d61c886bb169e2276297835d102e120c8448489168d226e7e98fc8912b0e340ad905b165d211e27784e71fda27a2097c15b108e04bc82d88bc908f056c82d88be825f04bc26dc15b20b62d32097cee1072204bc38386fb18562d72097c15b20b60e24156812f06a22cd2097cc99025e030c012810d02d90abe1578da5028a30ea157c141027e3252097c2fb193207440ad8389055a3da40978b0d02e6144c7b7823f180a1f442c38ce525960efc7228edb05fe3bda156c2ad02b6416c57142ad908e440403f82fb037e0ab497e82af1c5a136c156884707021c4445b92dc89b701fc15682fb108e4bf40df87591c960dcc1c084db15fe420c0658b210c5218dc72a44db89b6227496e42af86360f0c38a871113b6259c4ef852f0c4e1ae434683812192499c4e9863701963e2c2928186855b01fc0df91010eb20d741c883891136225418d89df0d1a3f7440e881f0f222a541568305023e132445a83c90566189c15780b91ed122d63ac839113be3f7441087db0e2a0efc4ed89670a5e154c24184892112275a156c75900fe44041ae83910712226c44a831b13be3f7440f8a95037e0bec16b88b5077e0aec31382ad044a0cb4702913d1d6d22d61c889df07920d743ac82b30c4e0ab41968e45227a3cda44dc759139e2bfc09183030f2220744038966912b01fc0df875905f6225471b83bf23a5225664c81d0908f01fc880889b108e0c6c59281bf1129226e2c5819f0b0a1c4445a889b0712225431992889137211c091875911363f7440e879106062252592c19f0eb238da043c129010d2c6e219842f07c60d6a527c1df1d4527761c7869d0e22327c3784967a202277458d8a4f031e259c5924b1b82b6416c58d496792ce13f47de8b1aa3ff10a4359518b89a6) (ReplayFast.packedGroup 6 0x2d845314dd5a04602826e8d0df1ba2064c0c689449ba326240c7893a91730e5c45c4db7809e11d406e8da49b5f168401a83d89b4b02940694d9b8b6e09ec8c0844d1b351da60338769223d23ce479872c9b3709ec1918f9d042610ca6c4c59d03f63132058c0b123f649e26c2c04b03c201aa6c1c5f5053e08ba6bec575228935de04e81e104a60b626bac54b0a9218da697c02923e126ae0c989aa96b72d0459f870916b534b60d0926122c514e629c8fd69a230bc40b64cdb8b624afa1abc05706ad2d063868b4099ab082487e402b8096065c205802b0f65334e13f82490eb1326e1b98a5c86673c5c76d83331d0d2d365a68c5c862b412418a401180220242643c27d190b41b43ac4b4d969a38fa631c29d0546390a614ce1b05523ada607d2290c392eb635f86c10a3e152c09685051fb6327c811906325cd2d3e64181ef1d652d360fd8db2968f123c7eb4ab7956e0e0c5164ae785262b9a57fc29315fd293e0f48a4e968707a49008a4e966b1e643b74b2588ea4ab2590c20722692bfe0f282ff15cf17140e24ae3851a4452570c28d0bea3e5c1174abf8f6e1d0405b4a958a42144487f4a4f8b8649ba4a5c03f1f1d244e7e1914e922301ac00280ac921f0a4c91544ad8b9212b2484c761253912b625784ad0b56410a483c5f90c6924160a2887492070124035474d8a4214440b944ab8a3a12ac288874c9203012c88648fd809623f23a6c74d07cd23fe025806a91fb0784016814322924a6a47ac53d08b123ce07c80ae91e3118c476d11311cf1dc43a480c091c7092c6a548df91be238c68882591a51238e137825b1cb1237e6968e5d04ae3ad246ec2f104a9236e2ba85770c6523660dc828291af12ac8d548d58036008406848d38a7a1d32468c407131d232e05280d0918f0e6c8fb83a08e7b18cc3d3873c918b3d941cd42d98bea0a7c88f82d9045d230619e918c917f082c41a48bb9a9a37bc1368f309173059c81f48339066008c1e78f79117d223e151929e910b0d7c57348818066450a43fc033244121f61cb927690ef00bc9414837807220da43ac029157d06261c881888b971a742e548738b424a9a438c69111a121be12f9270881f0084207486b84f24142431c1f71de9217e2fc8f7690b7018c6144859807a493a42ad191004514ce29980228c1302a430448539f3615fc3574851858a405a1d4d2d30751213e30291e4909740e491b48458e1246921e5c4ad0795103e00f840e90870dc48a048418cd242842dc467ba0be076402e867a90771a4c2e790f487db14f429d83ec906f16a481b8194906b014c88d48258b463132411cddf03de36c2406c29f054e39aa3f0c7e1101a3d9c0ff81fd18c520363f08c5b1c32080471747e18fc220340f381e9193520363f08c8103de3a8a3f0c1e503da07ac64347878fc21e1c6e881e503da37523f0c7e1262207c40fc8e208fc336c46d781ff1b6d1e1e0ee81e3149d1d760d0800f004202947bd4757a4fe08f40b281868dcb168c87546e18dc2394414c8d748dc30a4c1488d9a8db7099c36d82930522336a36dcd0d0532334a344ccfd1a5e0aa466a463b9c463b3c1548d808c5703a48a880e28ac731342b1926e8bbf1d0c39b44f38712032c84144c58e120dbc7f944bf804a0d6c03041579f2a13844a5402382ae008c25f84fd106e3ef446b44bfa38e055e0ab84c511ce12fc2ef887e898b055c25f887f031a1b6a25fc157097e20fc25f8023257620da25fc02302ae12fc46d920711f512fe27e8fbd238e235a0abc157097e008c27988d711c60e4c4658689117e23fc31583810d1a1b8431d86e5103e20843de87db0aa61314277846d10ae02e490446e18dfa23f231dc52f11f912fe0ab8879031e11ae8808856878f1404218415782ae21040ab863b078e11ac41c43c782ae18ec41683c70a9e13cc5f08843097e20d46e386cf870e04b465e44bf8dfa0f3c54f88210fb6063c41484bf091216e4037463b878e055c4208021003618ec29784f30a8220a441c84ef17c20e2442190830dfa02e4244855320361f4a285c68d0d9d0f1e0ab8023106d055e903802302ae04f446a415789e6008c90384890b1a16442bd854f0b12160c47586e1220221441e388df02ae1eec3e990cf11b9055e1f88757091216342c8857b0a9e16242c188eb09de11b448980b90a16142480888c72196055c43847578c5222ea370d20700464404428819311a51b3e3128c848d131a4484d8f948c77034c90445df82ae23ea2a0c193105113260c6882c88d7064441642b182b23fda08fc5012075008e158811f0046210c2a091011052008400d846b105a0e4406990c688d7063c41f40238562047c88085410046218c48884c90bbe250c23545df864e1624010857b0c2e091447844c98fc223fa235c18f1109008e38885dd0b120c9c0108245078e16242bd861f0d221c442a591010a8216340118c7707860e3c8c1868b15c21404856849f1d263c941968ee6878f426c3888303913e149c82d42b1a20215042ef80130036239c42982b1031e21cc82d42b18bbe238209ec3cf07a614f48c9411f8bbe0c9c08f813d10ea1b74009801b10e623842a684ad0a7a0f2a09ed1010bbe047c4298541031e239a08fc11f056204f44358097117104f608f82b1027a0c0c1bb868d09de1af42a084f30b1216342c885830af6)) (q (ReplayFast.packedGroup 6 0xdce5cb8b7f06e62d727dec1e11c893ee648d80bb124d3ed628a8fb49f4f094c6a84fa5917e39127cbc5ff065e1e34122473da2021cf27bdc5050d591cf639e8c2b0bbb265c2ee8ba98c3a3dfc79a45098d224a3c284473d8e7a2ea492c8a8697532ea40c6888714392ea64438ba497233dec5d4836317211cf6443873c9ef70dc41be8b828e7b3dec7cb873d0bba187239ec9a3079246f430e91b302821cf478b8f370c4e051a7cbcf7b1e6a3dfc2ee89968ad30cbc2b44f959dee37c496481f7117e32c27bfcf7f17993e1630e8247217e16dc74390d7013a2b8479b4f7f8c1e2c627bdc3a102823c5a391c5790e453db669a8ddd04a639a27b3cd351bba09b47784f6583ce36ea5a9c62516a53b9e1c088069d57183c50f4ea38c1e2e9a74ecdef1a9a094c7414e77818a03a259ec6270c4a2cf2735c37b07022d9227cc61709f126f624384f10d1a18941f889bc978f47ac5e38a909ccb0af45a54e5d99063ac42038eae9cab008c0658854844704d463082229ca30dbc1b28a549c9316dc86b417797da05da719c6852185362606f8bd2976f44645db46c5805a362233bc6c50ced21ce017887290e31c44438486f8b3a21ba207c015081d285606f8cee882315d420840f1942a03c25c6cb8d2499142e380850a9c5f1c448fc4bbb8b5639da45ecbbb117915b60f5856c88e700a4056446d88e6138a1e8c3d107a611b2716cef31cd20a8c6c34c29858e038a0e5c13703960c424e3cc29138d290e3528f6c8d0f13dc3438f7e8d8f1b1c5214e2981164b52713c6950d65387e3868709179937f612a87589aff2d2c5bb81bf15a930a618c831d15792f963848b948fcf1a543f34bcb8c26465a5e4c4350c312e4e5c982f4978f0dbc1b88a5c97873c8c6f481e31c792eee1b78365166d2ec62eb83109747115c22c83e11f4d2e4e7e582f28baf138c2eb92b888d311a4335422d8d6208b435a4b8d833e067410c4b478b564bba242c61522110c3e243848485c314d45a34223a45e0c3c17082229717036c8414b898482003c0dd4b7597e23ae25accd7f1f4a39624facc291afd271e4e389f48a83150441f49c7862e271a542c58115090b0615e82c114592d467d4889e969338fc3288e4095a7038422b4aa997122e2c5c4848717252a162c386348cd3178433445598936156250dc70d0e122df2067d02f019e009247cc503011201c247bcbe520891fb65ac86250c4e2d42371c5850b1618d2356c6910a131ab48be44ffa33a128a276c1bd24690b86170908c868b056435e837d0689121605d8fb888db120401143dd8b2618548fe414f812a3282099c6910ded04a63838bb0810f04cc0a78a85010e2f2c3718bc7090a286c04b8b750d1a2f2429786fd00de401c1ae8129010e2f2c2368b8d0d7a1b8c5e388f911ee13b41ee91a70a12205a242c087179611b45c6814f150a025c5ba83770d1a1b8c5e384ef0d7a2f2429786fd100e205c40e806f09061e445a4907d15a612241659089178511b609988f911ee053c542806f07124b72099cba300de13fc542808717962d240998bc8810f021c542814f8dc62f1c0c7846c810f021c63b8ba2810f1b8c5e3880316ea23e447b8193143601bc094901f0a0a021c1ee88a11552469c569913b16922eec0a78bc3037e0ae424280db1c3d1b8e3718a9d15091b8e27f8c2b174513b647c88f709da13bc5dd83dd1435142690f8bba89ff0634236d101143504ce31381330a122f1a099c8f911ee04cc50d84ff15523e12099c133178627445dd83f10dc6207c3de86ff0d7213c423684831f251b8e37f86b919661b8c5ba835d2565142637f86b911f223dc2978193143604a43f683dd234e1b8c5dd8bc324362082236c46708da142405c90111ed204d45ba47ed86ba0d943f68b8c99e737f47138deb04de33ca713c26b04da35226fecd651bfa09a47954bd783c6316a3e3c38501761f1a4dec9bd0a1240425aacb5517ae18a45af4b558c4e2d52712c58b0afa1862710c1e31c5538566588df103f63cba6ebcd511e6a096c7434dcb95a21bf4566434b8a2e0d2a6ded13b2266038a690c4d109a61762604ce83053235ea603c5130a2e02aa5facee103752fc65f88e8704c634925f8c24d04963542144cbf11c960a2470a4bf1850e0a3c7484bed87a20f4c23c8022849309245f68bf1049609946e54bf19bae09646de4bed849241c41359138954f2a9c5f68d2704ca34fa5f6c26f04c63a92553ce9f1a6a099c77848e391c642ec12e826319f1238e6a88df104be3ae20a0c141154e29741bd8a9091bf237c6068bf104ae301a46fc8df1812098c5f648df849a092c5fa424f91be093c690824d11c534861278e8104c63482127c26504ce093c68b4da1852238220a0caa714dd04fe6d0813f028231ba6d0cc39028a3682392c23d24fe029c0c143ff8bf21c9207bc01701ee0ffa709c9170781381634892de9bbf462c8e8415182a2049c4414165809e035406981651fbe338a5b0c5d72269245e48b894305920b144a7491798560b241629101122d2ade0e981d50d3a495a556c6910de128c65188aac95571c1c56e4a2f945e2adc55546e78a461bb4240467785ca19da0b7c15b1932318408e816e8dbf13f42ad434588f211ec31180b9068a1b9a332c6df1f761992442c14513c10d7e1af888516c20dcc1bf8a6a96c3) (ReplayFast.packedGroup 6 0x2b8e85f8b7487b735440058401017e3ae46588bd51e6a184401a8c2907b63cbc571873b052a02b46ca809d1d0e09e48bb86491e6d2b8e100872f0c9201ac4818f37009636548728e4487b7354400580bf1d72100465886111852120c5ea8f35006a06ac2ed90bf1d0e0274056873b0e6e3e847df8c0715c615941ed85b923321f62614c40117aa3cd401a83d5085e02dc39d87371f423efc1ec8565180e42fc7434c07813a41a41178e450516173c1048f9b1b292f5601a8267157e36ba308cd511d7200d46f888e303e606549458765000a184205fc0bf236602fc6588d51006a002c2008f351b5e1edc3a08735016e091c12d8e87162e39145ea8f2f03de49ec6ca863d22ee3cda5eac5b1178f084c5fa48c3808205b205fccb11aa200d400584011be216a405f8f3508de230a5dfd1250d89230e08c80ad0e761d8c875883783ee3bda05fcdf1196200d46d7826d106e1edc70a81e10e82391414a87291b29002e6a8800b1d7202fc4618f210fc643046f888e31e5e21be019880510dd239e04d8a4f009a239a5dac0dd01212ea6743809d15c506be6f885a9006a06ba461c8c31aa200d40058eb91f0a354401a8eb91be2238c402819510de076c0ee8f2f1c8a16ac54c48c39aa23cd42d0800b1d72099c01a80bf016e1cec3b186431e6e230c07f89c78caa3cba07fc5c901fd230e6a88eb91e6a099c0d78df081ff08547f340bf817e3c8407f8cb100163ae405f8f210fc637c40f988e31aa200a460b8c191e6a0a1437287651f5e02b404c809d1d0e449c29d8154817f35440058eb91962230c05f8f351e5200a40d5854f093e117c4e390bf1d0e2fc404e80ad0e6e3efc3a18ae31e6e11d46ca8049051603024e3c3d51aa232c40148eb91be2238c0f985a9189a1d947d78733015a001404e806b1d0e4a442ff867f1e5d02fe79480290356153c13380b70e761cdc39787430c863cdc24f845f08ea3654024809b017e3bdc0fe818f10e9230e461800b2335230e46181aa8b2f144c90e447f880a0f5a005c00b1aa206ac2a789b91e522ee42cb8f350f56046406d816d236600ec6f890311e4216a487784051e5e085c2d58cc9082e11fa4dcc0e1094d165e0058d51131e06ac3d580db1b2a026c8608f210b42122c87743d78b3643ba118c59724bd002e6588d510356153c118800b1e5e0f5c79484a701be05b46ca8049137247cc79049b9a36632c42048cb11be21cf4945846f848e18721ebcd51046204640058f2f196200a405786470e763cdc3b18fa11ec63c843f185b51be21fc412386c48233027404d846f1d0d002e65880290356153c2d5909525de3a1c722809d0096002c79484a7093e037c22f8d95053a03043a280f9052a091c1298d7d19b637c2005ccb10b564bbc722804b212a3a1c04e8199005202bc39d87371f421cbc0058f2101ff481408c9030801732c41e6840707ae002c1ec806b00d203fc2d2873d1b560bc479c4231996235440d5854f118608c4794849f01be117c6ca89b91e5e026c6588049005206ac057873b0e6e3e843978743162602fc790818f0fc6385443a49b98356230c06f8d950a9e127c22f809b1962012401481ab015e1cec39b872f0e86030405f8191031e21d44dc82c91dee07dc0f58df122ce39124dcc1db182e30645048505200647447f28b6884633cd4118898f8ca63cba118c1ab1772120c79a8231131e091c136825b1be23a1c66d927f1f3249124c7c029016e1cec3b18fa110e63c843f185af1be24bbc2d18fbd21c508c679a81ab064e08c42458b0f0c1e2efa118cf350052091c11880b704ea1cec6f887631f42168c871887303c23c8472285af25dd230e2a784a71e521eae245898e8e7b32c46f88e1503c216ac9778e4484633a1c79a8247013a0a0c11887e30ef63c847d781488dcf3cdc6db8d94820f050c08345df860240222eece8704b635420e0c5cf1fcd06ae0d591c703810d9e0618c0683830d9c0d5839303562ea4123836702f2265c64c8fff212e35445ea85130a76117c0658f8b224e36548ee8f21013639145a58b77006a07042ef446fa1ce36521b3c36708dd0ef623a8f82874747b456682bb167d0d9e0d5899717520b241b383a3220228740c68ba487470d7416382c90566297453c8a3707460e54548910113720c741de87ab1982131454743a3946e297460b8c190746299c0df8e45227a4744269926486cf3c5c1b385dd072a2f1c8f48bb48bbb479c8378ffb17690d9e52e8a79178e0d9c1ca8a66876325bc15d895285ab091c16a41ab8e7a056c55281aa8613181c94341ab8e7a17741d88309132e230c794815b035632640118ba5117a1b9c06188d7823a05b2461c585033e06842c588c30c6a4b12373cf69203e135427086e6917b419c5e246e7938e3bda184c73d02b60ec418481ab83562f52184c3b117aa265c18480df08df3ae4732846e86130ec44cb873d093e056c7b4846f06123ae48f691ef011630a2184c1730a2a2ea418482c71afe3912237c5dd17490ec639e815b132e469c06584df076211ec39e89970196056c0c391a7026a17740bc88bd0926365427084df08be306437383090dde3914237804d11ae449c5d48f21048e354401a809b0bbf02b42ef80be938f40ec4e348bd873a3c5c45e83731cd62cfa5eac6371e6e2d4e5ea862716a52f565ea862916b9))) (q (q (ReplayFast.packedGroup 6 0x91c6648d510802108c6148f208ac7238c6f88eb90ac615b479745639be2238c75c84f50b36211c72281dd0ac63a1c6a88033016e1cec39b87631f7e31342b290688ac7166c13084f51d72002c6a88033016e1cec3b184770e9e36544238e4503ba158a423c5c9041e44d23a7c1a1182e306402791050c860ffc72286c303ba065479083cf007e05a41ac459b835e3ca475c864f1e6d06be13084f51d72002c2268f211aa200d40d7803d0b6e166c1238bf1229a06ec79782071c8a1d3c79b91771b2a026c4128a4e8e9f13d40d782610b6e00f42cd82470376081c72281db001635442268f21006a1d3c6ca809b106b444c412d201015d1d3e130859b048e3ae44f48bf08b3709840d784f5007a002c6a8844d1e4200d475c874f1e6e1844797859b104a3a1c04e80b5157e1cec2008477106a39145278d9501ba11d48008fc70949209627a81af0e9e3cdc3088f2f04c216dc01e800b1aa2113479080351d7209e46db81bb1b2a081c14a8b431c891d3e13081af09ea002c6a8844d1e4200d475c874f1d0e42dc3248f2e8e9f027457041af84c2002c4718d51089a3c8401a8805035d190e10792aa84c33ae479a89c704c2067427a800b0b62453414086430b9218443028457079e434c2c9868109ee3edc35846439e6e3cd43218eb88e97013c5da46e788522a62308c42901fd15b64378d5084c33cd475c874f1e6a3ae46f88d5104c2391430889c684c300cc75c826109ea0774412875f0eca3efc7d788470ad9184627a80530b9e083c0ea456d852a190c3738e8689eb3ae465884f50c2215b4123874b1e5235445f885ff12063cbc100840b121e1abc6ca490f8052026c479927a920732c475c84f50c2215b4123874b1e5235440148bf11206391402581e70c9e3cdc8bb8d9501360a44057873b0e6e1cbc3a19279090e0302481c5ff0b6e08245c4488985da3b6a3a5c247001611347908d5117e200bc2ff874b1e6e45dc6ca8049013602bc39d87371f421d0c5898f2f1112172472282910182117c31a474b8bfe19247bb8f2e8adb184427a8cb11d7215b4794874b0f131984797474b801613d43088eb9196215b46a88029016e1cec23b87371f7e1d2c3c48e87180e15ac4448e450096079c14381c6911317242fc8cd50412332441bcf6b0c691e26308886b09e91d2e6a88eb91e6e2ea479b8f2904f227a46ca80e7247e118c4b1456d801611347908d51005e02dc39d87371f5e11dc7d0872f1f7e1e245898f2f0e96391402581e7121e3cdc2b68e87180e0a1c2b581c68e9735442268f21033a173c1048cc7080212341ec80230aca16946038f391d0e17fc263461189ea32c475c800b1e6a35440148267016e1cec39b8faf0e5e3efc3c4874b1d0e18443a7c65b1e511d2e13385f3180e271a308c2670c863cdc4e3856d8e8600a42e483bd1b2a012404d856d1c8a079c14880670586063405e456d8b9216c480282091ed617ba27accb11d7237c401681f31aa2238c05b912b0e75130e0168bbe835716848774107a2ae01aa05fc72f00d102b621489b88017002c05f8f21035616d4083841d21823ca479780ad1f0a130a056c0bf1e42041c8608f2f0016107479481ab0b6a37c405682470fe2191c79b40ad817e3c8408390c11e5e002c20e8f290356252c29d803f079e02b4261c6611d7102b62ce8d5100660464056873b0ec631340f18e45033e014c4444107817e3c840d585b509ea041c75c856d17e2130a2b6c5ff2179130e6588d51017e3c842b684f4820f02fc79084f5204201146a88cb1005206ac2da827b0376130c102810689eb35446588029017e3c840d5800b080237c427a8eb911c607cc3088df121f635421edc02907b51b96014829523f6240a27acd51196216d420084f51be2094c84a8e8689eb354408c8df1005202b439d87630e5e1b1479784f51b2a1ca46c28e4489eb37c46a8883724f506ae05f8f2100163cd40d5841d2182263c79441ab9962354400580bf1e423cd40d584f51d72099c2b6c6e5204113d600580bf1e4235440d5902109ea16f40228cb100521d3c12381bb040a2a5c083c11b020e391477b82ed1b561d2c2b68eda922309d405281548e9f02fc7908d51001606ac8108cb10dcb00a405b873b0e9e041e259811b1dee041c6d541ab996200a42008df104da06ac75c81f30dca18463b283db9f5e1ccc48841ab9be209b465880290356153c3088f2908363cbc36287651f5e0a546ca8d8907b518466f8826d0b4632c40148641016e3cdc39d87631f2a313205fc00b017e10043088e651aa23ae45ea8ae31e6920d6103883495c73ae46a88ae3185300d461480b70aca166c39b8f2f1f7e42dc6038e8697ab10045ea4e658c2202fc7328f351f7b16dc7c2c27b2301399630880bf001610046a88e651e5210a47978f85048e46047d1c5bb01413e162d081ab0a9e2afc31e809b1e6e36246ca4e659cca091c12d9181229a3a1c2bb8f2f0d5e3654735c09b08fd39962d08abf0c82027404d8f371d0e36546bec27522ed18466a8800b080237c42d4861111c630a601a903d016d18466a8800b0c223cd46f88c2904a647647434c299aa2002c3088f35023237c42d48401157d2dd60fc8ef6957f00d47d183d88c2337c401a84011b5e09b455f43db8c7a3cda05fc00b0802354465880bf1d7218445ea8f3507b6) (ReplayFast.packedGroup 6 0xa2c6d043418436174c94242e9868219d4174459f807a458205ac0b51d6a002c31f8eb6816f1fe418840b3808a116a001c0b3000602da2cdd309097915b636186c11f52423c0e6839a8acb01142b1c4c107d5157644f8ff905e2028225acfb5113d11fe052835688e30a041278758816b02d400543d98a9211c44609286866340d42ae8094851b08040f38e3e84c33efc94c422b845632a40fe8eee845708040ff8c94835f05847be419598120a341458d9282cb059462482011bd505960fa81f3195105562e085c51c7d046629e815481df10041f440bf99ca0a143ac40b58cb202be3268f30813f065478e400b835e02fc04f85f9001600e613d84b4801702fc0d7809f001637c405781db01de32c445f8e4503c63cbc66484010852108c7948f21016a00e42d483d91d0e1edc3a08d5104a60cc2077cdf10bf2018c0f08e150e7a39142e48729106d02be6f8809f017e06bc0578cb101de3ca405a8e871aa200cc12983310e761d8c62681950b3a3c8479782170846332205ac09f017e06bc0058c17183209dc14b80b51aa20264228885f1e4211fc79740ef813e02fc0d7800b182e3064226844f1e42354405a8e8704a60cc48398194816b17e413b87d116561b0c46d8618815f37c4031802d015e391405a8e871aa2094c198873b0e5e240477b40b5813e02fc0d7827721ce36546a8885f0bb902be6f88063017e027c2fc81af0016174c4838633087602bc87481d503b208341ca8f2f0eee3a1c7d38562815f06bc04f80bf0ba6241c00590e5091a35446ca8b470bb9027e79a80b51e5e02bc05f81af045632c445f8e4501de027c0ed8f351aa2038408c81651b2a3a1c04d829d04b6166c89f422b813e02d479782031ded027e07781af017e3cd405a8f2f1aa2027c65888bf1c8a170c05788bf1c8a084407081191b2a0594743817f8be6096c38c416584ea0b3a08cc0e108ea285456182d30722059204fcf35016a3cbc04f80af8ca63ca204fc0b51e5e027c72285c3001606bc05f8f351aa200a40778c17183204646ca809b046202bc790873b088a112c23b81970eaa0a947438f1704ea23048524119835e02fc0058f35016a3cbc6a8802901de305c60c8a15158635f47438f9f0e7611dc7d0819716260a6c7908f17088a112c0bf86ed0a51027e0d780bf1e6a02d47978d5101de081487e913d162e3654743809f0462243c79084010fce0c8a077c0b51e5e02fc0d78df1045638540f18fa4816b02fc0d7800b0b9203bc7228261016a336c2b2859e816b09840ed81af01de39146a88f351be209b40f08cb1016a3a1c14185f306621cdc7df87211b2a036c16740b581de39141308df103c232c400581af017e35440198f3504da076c2e48f830ada36547b5809b0bde02d42d7873b02323c822b6cf8308761e9c06d804f077a029416980d1201e1162130c00b035e02fc0778e451aa2172479a822b1be216c41098cdb0ada3a1c130859f99621844211845684c3012c01482610e763e7a2b6c2750c0a2e22130c4010e5e49e2115cd511e6a09b40198805256d046601c86e681df02fc2e481af0016305c60c820d227a075400a805f00ba1e2c2bb85b111b618d41ca843b21d218e42488283059d02fe0d78f3704c208ac7de8cb1017e3cbc0778e4503de354408c802907ae365487392c5104a447a1ebc029106903be05f8f2f035e09841158fbd04f608147ce8d511e424a4408c83d6817f06bc130822b1f7a32c42db827b1e6e084c6a881bb1f3a046401480411e4236ac2b68e87017e3914962804b01de1dac2b2911e81df06641e687b10b3e00dc07788891e7102fe1158261035e09ec2db8213037601046d58fbd1962354401481190e524bbc6ca840100923bdc0578143017e1cea2b6c22b10d60982115cdf1045642ac6f8856d04c2002c14b85f5814e416a2eecf2f001632c470a890f08164a442268f28845737c42ee8f2f0b3a08ac74385f51c8a078c6a8833120e6438a2fac563196215b40d7820b16ea01fa2b1c6c50ac61d92115cdf10bba15b41308df11e5e0a5c6a88099006602d439d8763045517766f882611e6e06bc2ee8e870bea1d3c9628d5102322984198474f835e3cdc3948d950e721dec2b1cfaf0ac51b9e3b1920c8bbb09846f8856d0bfe3dda2b6c2611e6e06bc12382771aa23a1c08c85f506621cec39b87631f7e08bc39c92c51b2a1ca4797859d16ea438a130cf3704c217741238f350dce45342b645dd84c2091c79b8f350e9e17746588f350ada06bc58b8e450016084c6a88f9d0052115c3c48d95013602bc39d84770aca444a3c4c0df059d1d3e13086e79e6a37c42d1c26d1aa1098679b8f3504c215b631e8f2e8ac73544198c0330661098679a8f37035e09842d882131aa2158c65888951d0e02742b68e451b06166e3bd8faf016515b679b86e70c823ca22b1c1af1aa23cdc014856304262c5c13a8e4500fe15960f58ef684c33cd479b81af1be2354401982610ac73a1c04e80b50e6e3efc39c913f1b2a1ca496242619be2002c0d78f3504c232c46a8803309ea158c6ca809b016a1cec3b192c9256d158e10b80db009e02948eb8da5247244dc574809489eb085c89842619be2168c6a884f504c2391227ac02d03c2201487542619be206bc394887f1b2906be75c81af1e521e242b1859b04c213d475c914d042a)) (q (ReplayFast.packedGroup 6 0x2fe0478651035e30240d7808f0ca202d446d830d016a023c0d7863700161b041678247019e195c5a48ae10e3e08b424681ed08021c647958d491b1e3c6c2d080be819f194404781af11b618dc2e485710c661624067871f0c22110c0b6819d00820bc47d5810d097d033e2e486330b1218dc46d85710a02180c1e1819d02da01041788fab1f86033a0d7c08f0ca2002c05a8ae9131e0cbc11681af0a0205b41788fd0865f16c4186c2c917e906be0058ae9131e023c116841b0bca14042d8819d1a221ac47d58fc30d1e23ac0d786f512e21bec4b941af8b1206740b68a3b0082128c220919d019f043417580cf035e0e92116c73d094d023e328800b016a201411682c505961d6423c830d0c0a42948ba8015001e023c5f08632811f1a4c2e4811f21ea023c10f430d8eb22fac0ed880515d2263c45d82170bda18fc2538c111a9632ac08c8099014a0f5c427422d8016201432880b5061a1e245f08639214a0b24116843919c62432116cbe1214a0b2431c9105065e1a442e48f83045a24344e3c429254108b623d84d107e608b23c4c30d001620143d386c10b921c2a186c00b100a194405a830d0d82245c5a1430d8016263c5748651016a271c05680e1061a0b3a360d2d115562b6a328c00b016a1b043c4821316922b840508bb70d221ad426a82ed0622286c17f8ed90ca23b5a3c4c6c1001602d416982cd04ea2d6c57180b50d820b4c0058bb7096a1f9429e8f4d17451b0600580b5100a068466a8bb70d8218143c482c70eb2429412085cb08f23fec19c8021176a286c17f8ae10342002c5db86c1095e1f9250dca1b16e22dba3c4c00b100a068466a8bb70d82181434887890cae1ad4947853d1752103a3c4c00b100a068466a8bb70d821a442a585c90bd61e22360c00b15d2227c2f385eb0d821afc4754cd5801602d41698cd319aa1eb4070865699ab002c40280b505a62edc25a85c91f0630a43f24b4da12e2d32669ccd30e121c3456c4cd3959a1c1c5674c298a7a483a5e9cc1718512b8e32b80df15c51c7e5e9894319dd1bc67da889f0de2174c89e871f02da0bc47c04c6380162edc25a8c178ba644f460b81d49227244c0504c298a964c0c7da8abe98331ad42808094982f00541ca8638982b05b402082f1037630362d880a0981305b4178904101421404603c5b10ae12fc66388cab17ab096c6124889842622225d1d20f033a16c42e485710c6a12642c38ba2977f1e8c84b4bb59db234cc1368dda9753087c05090f50d6a00ec27b8501011e3e1c92044af8d2235d430281a10b9217ac257863496eb14f49038b4d9d1a18e2186c2c9142a27a40b68a3b221e0c325a1c691106d2d061578a2695c72b8c5a44a279452289437d8a2695d32b745744b2b982618fc60a4ae99e5618fc7964ae3a59a1944740829d1b212b8677886511ddd2b7632286511e612afe91b8dde8d3b263c32b8729041a180c300c5d321fa44f40ea838f0d3a017c37885230c02344a55ac94b122d2a6e0ef8ef095332a6c7764a9795661c1c55a46038b9218dc31988db0c062c1c2b84a618ba211ea50ac70b122d24364f4891691d338f473e829f1e4d239647287090e1a2432472c8e50e0e23a24f4c9e9261638aa4f4c9e903c23c2c6ee49e99892077c64a49c7937218fc6f68e4103c232aa4dcce431bde078465646578cae3c943288f228caf195c32e8f2a931f263c793863f1e49263e32586571e61240e29e9216904b10ec874470b904a240c77781df1bd510162028f1b08163292202c405080e32a2382c7051b961c2c37f8ada9207240c412494b929637ac62482031bb9252e4a581f703f232a24a5ceef03f63252487cf2d1cfe0a8c6c7490383da078c6ee490183a607442ba800d0375222668880a090ff046c810486f8fba07440e9823724ca15d485847ad8f5a2d32427cd9119ae09b46b6484784da350a41bc6ef24ca49aa23cc4791c811eb63d681e303de3122382cad915ba1c14567483598e232b41518c348f5b37ac65481e11c7d1bd637a87ad1c860a6c74146f59cf23c5414f8e3889a74c0c2a591b10dea134c8e848259c7e36cc0fc8e2a8f5b0a9c1508e0888f334041368db281a3182493f80a501a2015c02d84790f5a0352402c2831bf91d3e7928de904da351a068cda501a211e426f87ac87770eec7218e09054635ca1ddc3bb18c611c614f8d9287773a0c1548d7a817f026c55f40b58792002c1dd8eb50e9e002c05a83bb017e2edc34884708fcf18b4475473d8a7a1594920447188e2303439e85c90b621e267c187890fcb387c5d3870717491e2629e8f4d095d1d3e3288eb28e7b06740d08cd28e431aa42714681802a003c04945398fc614e419146598d021f920fac1f503ba07a46f541f59b6607d471f44af8a7a10ec31790331f5212bc39043bb8e9e49643a780b500160f241dd83a316821c3438382bb159d0eee92c83c908e202fc32c86630e7a3c942e48209077a3bc47208d9107760a445a08b3e850f39f41438e3c8e431c843784777848e08fa3a7c0b50e9e002a3b1c98d0df6262a3a7c4710e7a1d062e487a68e7b196439dc65f1e5515962de8564881f103c92882448e5f24bc49686fd12551c86460884e8e331304810454d8a9a4ba2373cb0d1ed119d6052818101b117ce00a82408bbb172c3bc428b851635ec1438d728517) (ReplayFast.packedGroup 6 0x334c33f894a8517174c2fc8633120e0b2430084910c3905be01c80e7011e17e40b785d30c6a44d4921416f82de3924643416f8ba6180a073c0e7058e1d6401c820d040a023c0b7855103eb1bc474e416f81ce0b1c3ac8039041a081404785f90ba618d431985dd0c9605bc248865d1a3905be07382c70c3a023a073c0e707a202c401c819f011e0f24348889f256207a428a856d0b9e1ad426a816e83d34ac45a840e78072023c2e985f92562435c31a84910876039c23d820f1f9d02c61e48bb6815b0f1c24f4039895e0a1c0568039016212bc669808f16b60b3413b827b0f5a038406d8659178500e601c84af0d2202c4669808f03ea07a44358511009e0a2c5ad40ad895e02c4669808f015a17e42e4867f1992217c22e827b120e3dac06d89e888bb02b404780b1199217e433f85c90c6a422c2118f7885bb026c26140b1895e02b40588287011e0b1c26d428785ba1a7a058c5090e5e023c0568039095612bc34888e50a9617e42d585c9095a17b431a845d0fce163435f9047050e02c4643847f014a1c8469640b1815a023c42f8247095e17b45ad850911ca076c435821501610a1e01c808f0b5612bc47280ad0b9217e431a87e70b1a19fc143821523bd142625584af11ca023c05685f908ea008c31a85750b024af430c44ab811e02b42fc84ab095e02b42848b5b16ea0a2a284c4af11ca023c05685f90c2e46bc2bd92bc896b1b5439644af811e0f242578663059e09ec01c80ad0bf2142425a8a15015a023c66485c9120e00e413d83c31ed60e4448691d708462c0225ac27b0c2e3dec33f87fb012a12d2284c08f079212bc167827b007202b42848a150b92332424689068cc7023c1e482c5015a17e430c87230af64bcc2be8dd48cb3197496644af811e02b41e482c909b50a1e2578c86816300e434880ad011e2eec14386591c3639646418d2906460274014804b1cba02c2143c663050d1bd62db861680732edc1e48039176e023c05688db0bf20b1430c40398dea00e4056808f07fe2b0c397473d9e46329c2048f188e5f1cbc331865d1d651cbe758865f1e451c7e5dc88bc8deb023c37a803910d60a2c20946f58dea00e40fa86c08deb023c05685f90b56172466486311ed6185a25ac7ad122d00e604780ad096a17e401c870b0d8112d604783ff01590e7e0ad839e815b12d4056428d8bfe068434b92651f1902b614683bb015a023c13b85518bfe12ae95886188823005482a43d7884600fc2f784ab21aa1042146cbb7051a0f2211fc387047d097e5ff8c0b04be2fca146c08f0b561e6c056c0ad011e0f5c7de83c905190f5e1eb808f015a0a342a883c887af1bd41eb81e904421b021ebc28d011e02b42db827b0e3e0b2c0dd804107ad1c7e05686f501420bc4157814d0e5d1bd614683c9011e02b42db827b178d105e20b87010e3d19362ec84c68a2300f4288428d811e02b42db8bb7113e149c348905b22f907a60f4828d1c35154613d85b70a964c0c44f85150a4e2f221ddc3bb1d6e191475943bb8c9a197c796428d83d20a3462e40ad990e02b404783bb05960b1c37a8bb6877702b4047855107760b1437a43bb8aa2023c5ad83bb0606142237ac89f256217ec30c4551815a2edc16287591d3a104c3138417934a1c1c38f441388261c04960441396ba1c1c5af43bb91d20b742a840ad990e02b437a841305921d6454b83bb01be105a209c6f5015a104a378c6450c9737ac6a482531cfd111e8578de4815b321c37a80ad05921d6422387ad015a1bd41648759088e26e43258d1d011e16ac37840ad815a1c2a1abc7070e022692056c73d13d21bd404783c3015a192c54c40ad815a10a44e3804f012a44dc1ab8cc48e7b390c6f781df1de51c7e4d186fb134107d60fa8e1b216a3aca37ac6f504fa321437ac6f505a62d6c06f80db11d2334c32589b88aa315444c446f587762d6a223c0e1082f34743258e9c815b16ac20b80ac85bb1c2438689a0815b02b4214844705b91bc630e8619093215fc663469f93121c1c4c5469d9af635b41298cd68d1f16c4186c30d229d06560ca8b58845708ac7598e9f0406320a0b2c1651ba6320c0fd8eb28caf1de41c390a48ca30824214803d233d0c362e7912f00be0c3231fd12f229e00549348bb68c07305c3d345f38aea15dc2f981d48a9b00f4029859f0d3e0242288d0f30d6907667ed883b03b112fe8898771094b1ccc48244798b920ef2221c0510ff90a2e145930683d32d3c0f481e71951110602a854c8873012c93c4413922e0b3a207d181229a3e8a1ebc14d16810cbe0f58ef085bb1204252422d8c1218dc3d3917714c1033e28a900a817f145c58140b5967606fc5b4408f816a002c04780bf041a081432b8ae9014220142e986050f4e1a442ee86b5058e1404947853d081e12f492040bf811e002c05a80bf100a033c16e85d3227a1a740ea8d750d2a003402f805d065e140466d822d01420b248ad432f92262a5427142dd801602fc402808f033e02d4574898f165616c42e78cdb05ba104c897914f061b01743c540cf801602fc402808f176e1a4437840bf811e02fc5e98783016a002c04780bf0d3a2ba45958729225e453c00a805d0d2a033c16488b30479033e067841b084a144428e81af88b613fa067c4a5235a129a05fcc63011f02d40478889011e02d405f82751829))))) (q (q (q (q (ReplayFast.packedGroup 6 0x130403784e70a5a12a4092853f029e12b43c192072202247c4978fdd0d7605643469029103610148ca83ef091210dc2418345124d12b637e84ac8f07440449244ada20224ba0a7c14f12f2053c3888be7128a15a45f0871117ce44044b784ad13221c140ed831b00ca06fc04a8c5b0fba44f489d8c32895b25bc41e883f0e221a44280811f1c5e4c144a980d5133a0c6c0df80bb1ae1053e0a7871117ce17aa0a7c71117ce44043d687070f061c4488084c117ce01bc4208935095a24f438291c1063601940a744ad905a20ac3888691023e381471789310bb612b44a04841831e1e0e383852f0e2244045f3891b07921c148e082b3037e1e0c491848b0c460c0c4924783904e20a448a87110a0238bc98280d51f7235e2382c917079119ee71b8c6903ee36ea2f5c783220224722b4d101125508de2b4824482574a142f5823680f301e40954441a30a1c6c3828850843317b42f386ab0d4a1a8c36a82f905ea42e491e858d0cf608642088b0b0e0a110241dc2f901ea0bd21fac50107e920d6349850124952096412892a86e70dcc1bb837b166120964bc877912dd0dfe3d08a6f0f422cdc1bf8b64900f077c62948059bfe3c1c0fb8ccc8f270dcc3c98377166d0e06402838107062972402d1db1521200637d8b968ffb1bec5bf47fb8e22403a3f3c18f13911f264968789134103ce29e849901e51eb63c4892c8f431e84533837916611e861ba8c9a8f373b941968e908f270e041b943f988f611f41fc87a68107020c07180eb092645a20eec1dd0f264a547b241dd8f26314c0ee8c688f27323494a8dd88f1713ac25d40f1871203c40b64789831e251a3c1c18f126d1de683e83810f26201a3bac8d510a91cf69708c82846f09f414282370c2d004600b80108e031c045c0472f8e0e1c04549472185be0e1c7b08be3130e2e4a382c03d00760be2379c5830b1218cc5f646f1864612f417a46d583463f4a34fc6a31fd1122e550848b0bc248b2347c63d1d9119d66188d410406359a1fac69307e919962448a188cc7120c7144157872e055a107cafb15f248e457b415782ae083c1a443d18de60f4232ec2090d1d03de28d80f6852b00a414a459f80ae19d2258c2070b3d0546400815081ef12c407b46598df6199231fc1ef1a5d18a66cd9020805707bc01546038cee408c3594601a0da472c67245f785920b2c15645d58e022e6200dc01b1d71173e37c801a8adb0754185455d831a2a1a257c191095d15463cc873085170d9414541d99ed207648634509925a064c4c544d3832627da261c685209512be0c989ae895b0aec255c4890c52210222ec31b21450cd60ac8334885b1a0c34c4413832626ea202c4a90a621f221e8d0a50e4a138441b43c78a7a056c515433586f20cd21cac3950ec50eee0f18c68825b1a540968310872b1c0c38489a483eb10b40fa436b8a62021a184cea1222202da179c3711ca10b9e2a1887a851b2c347ac428b86fa0dec52b4287967a22da115c0a521ed07d60fa911d16e507d642181f4841f45dc84141f586d6298a0f4c18d1291076609a839c832b3eec8bc4165923a063449b40e7831a29b2058c7332219002e00d800a811f2cd418f40398bee071a00dc039003602c404780db04160762047c16501ce00e400d80b10e52023c4a58cd2811f05945db8691011e4ac48be8303011e059401c80b100361ca405092f3058e0a1a0b2c0e70072006c058872902ca43f489d9237032905960738039003602c404782c50eb2439c39480a125e607d2073c0390162023c2db827b040a2fd2058c0390036023c05881651f361e842ba8583079207a487e80e683d33e6c2ea8059225e14420b2c039003602c402c83c9225e07a40b28cd283d300e400d80b121fa0164897855d0072006c0588059225e0f24115870482df101439e40b18072006c04780b1040e07a41e48bb702de1a4444f92650612321a0f4c0390162083c00d80dd0e5d039e5db8619051a09f2058c2f3011e006c073877501620e547c68c8681cf00e4104808f0072006c1dd90e501d5006e00d8039078e082c07381d9a26a1754029912f03b230620b7c207041e17e42e983410c660e541a08fdb25d610441228c8680370f1c00d83d103d2039c01c808f05a60b3c13d8417113e05bc55a401b83d200e42e981d5003644f404785f9033e18d4319828b2562212a0f4c039078e023c95884ab07a2039c0cf82e703d215fc22e42e7895600e41e38205041a023c2098bb7058a1d642a882e7121d12ae04785f9078e039c958845d8c320b1414343c781ce0bce1e4828685cf191474e428b81ce0a1a0cac94b0d8105be0cf85cf0b5641ac2f740e782de039c01c808f032a0a2c17382cd16b609dc13d82a319a6227c1e8819f1c5a327c95881f925de243a173d3030a960b2491b8abf03a61454293857517910a2e1458bb6854737bc6b682a31b850a2e0ca82c902de039c01c808f2562154414584130d821864716857f0f42075441a800d00be01740fb820303762ffc600878b1bd50a2e0ca82c90eb205bc0738039229e24040fa419582de039c1e48b5b032a02c401c863f09a60b9c047828b07a2067c5a1889f03d238144378cd3175a073c4a58dbf05e50a2e2ff82790b6e2e220b7c0390ba6023c073816f120e075414583c7092220921e3c08f00720b3413d88bf0bf2) (ReplayFast.packedGroup 6 0x4a4c0ad8073115a22bc3ac83c51dc2114c82d808712ce3f8c26a84e1026a2c340c0836b15ea05b42cb8f6f01fa1ed42208b27073a32cc3bc823b103601fc3018f710cf21e2a220c44100e5114e64c8c6111ad05463ac871102a2276c4b28e3507920b2c57a87b500fe0c6c0df83051c6e01947d6930482a32f8438881131546141443883c923020542220d2b513b6056c1d388ad115e0b444018ee120b62bd47f18f7f0c3a0c641cb8ef1069e2bf21ffc9db25f2130404389db0242150c3ac83ff15fa056435e837d0f6a411440d88210eb605f405c80bb12ca2c7c4b38405086e3b84216d0f10f2e2c621ffc4c113b6021c27589670a621ed436c881b07eb3dc439043dd8cf21b4c23443c5993242421d8c4c1010f01bc1d88b231012021a1d8c3b100de0f1452588ab11524b6c04343c5a202325a1d8c9d925fe056c82d8086871f136c61442d785660b5c19b438d999a0784727438187023b1476586411d990e061c086530c8e3b3a1c0c68f1d8d0cde7a5864f0cb63d4a16bc6490cc23d3a164c2c919a209bc6b742c984d609a466c42af887a116211cc2b713d908661378ed082a704fc61f8259055d048e7a8826f1e51047617781ca81e303c41648123225a0e4472a816d0712250c0a988a10b2e32641c68ee1023a31840618f6f09aa137c27082390432489c71986168433038c72a8dbd1b7e18ac7c586b30c6e19320dec4ef2199054e2be819d0b1613e2091c21905ae30ac2608bcd024603c416483c90e220f0410c910105ae0d7437c816d18562f3c50e8ee1010e0dac08680fd150e0cdc5c781211b4e23ec0de8b4b177a206c40f862705621e747b887f7178a1e2c062867901d2120c1c08ad50362054a1c0c2bb0cd10cde5438121171e056435c8543037a2d2c40d8821080a1d6c90a42198432048e16b8c2b240e2f34078910105921f0490382d707921c4437c8c2b143a0cdc0918b7716961de456a4123a44e06c40914337a40e30ac5e742d78702440416b833687030e0410cc0f105920f040b68da707921c4429e80f320b605d474685210a4a149c77084c1043204721c0c2d7240e440419bca1f031e2a2216bc0f1059205b46d383c90e221be419b91011dc21304086838105ae13bc0c78a8b10f229b452c904510421f6c8668483091203a40628a8285af28844d98857010e279c27386d910421f6c16b90cc870303c40b6810d09823b8419b82c90782369c1e487110a7a03cc82d81751d1a14842928527004a086691d83eb1476184c7db861321f2369c1d282191f2e10b43fc82eb22460f7219bc0f105920f041ae8da707921c4437c9097240e1f0429d9101066e26cc54586b909de14bc52c8a65010e189c3468779095240448648817146a0fbc3318a7e866f14bc078816d0592063c770810d14421ae44f98857010e1a34273881705af120c73b866484332f2c14241bd96961b64543413d8d564b8a079c13d01e505d61e78f790045054e17a82d704fa089419b414f8f56265a095c3cf004611d422940f1985603c404b814f128e053c0788097128a1c1c0a780f1012e25140a7812b01e2025c49f412b8256053c29e80f1012e1dd42978695105624d44a490f901f605d449c904510421f6c550893d20b63a34770850106b614848e7414f829e105c078814f0df238d20a7c14f02a626820bacbe102e9054e0a78997029e25bc0de821913460e044bf837d02b2048409d883f107a03c436c881b103e20847b887f70eb605f405c80bb20b605b44ce852501fa3dac313899109e21304770806f11a63dd429881530972120c8d6867907aa28ec30683ff0cce11041d84381837a05d410cc13b029e20fc41e80f1071e2f8438889dd12fe25bc1e2899106f2254c04a8fc4837b15a40a7c14f01e2025c3c4878282eb03c41c392d302e9053e095852f031e053a0bac0f101f6025c1c38161197a415c5f1877502e9053e260806f01e21a5404b814f037a3b844078775123624bc48f904510421f6c55085b9124a248c244853d20b614044938e8d0a423faa0dec0f1029e03ec1c386cf02c232f482b8be3105205d609b8175133d053e8e68826825703c41c78711078503c6615812b01e2250c4bb412b81e225e407885ea824746f409540f187ea26840de83f5095a1bf40a780f10f260e04097868d128613041b581230276105c0378779102213ac4a989170e0a206c40e81b11ee21e4410c8b9309da086a1c0c13b1c260f0c37c882481e324a437c80f0860b38dc8998ca0858b057444141bd87ea25141fa8997029e0fd425689a307021dd435c868d0982048c41e896f082e01bc36c87790a6213ac40d881d12a61e747b88c370f220b140d89059172609f430686150c260b5c11286d71f6e0c1419b8679037a25fc33b92bc8dfb0fd40a789a2895b15a41fac4ad12860fd44cc44ad87ea12b44a343f58fba1bf4256884109824ad442180f109de3b844a1868d0a5e01bc4be83771fba421440d8f7107ea1de44b643f58f56120c87c8e130e0a245c4a781b104322e4c5829285247a0fd2078c38901e2384c3bc88329087250c492484189822104277868d0dfa14bc037884312720ddc7ee90851036120c2448f71127e250429e816d087603f48264843a40e24fa420d10112291f763ee8943029e266a3eec4ad029e2522256c18f095a1e0e880892c895b)) (q (ReplayFast.packedGroup 6 0x101637588da87ff07b471143d381e20f4a1facb6b09562cb21e9cce500c90f3e135826f19d10f2e8ba8086876f10042f7428b8516489453e42c183220b021d8cb9d173e121c5d5428d80260a321b6c36d0e0e17521cec67b073a07ac403439d994207846f1438f86a21eb21c1c013242218642c585f916a10df68158a2486df37341348d2286db20045ca436b86d609447d3436b9be2095c67c436386c637c467c826f1c050d8e1b185a31e690d8e13582691ad50d866fd82691ac10d163078a88860b102431f42e380ce154418f42bb8ffa2df2156c20d06190a0e397818f14510a064c98489132d09fe72d8d1f04c639fa12ac2bd06de1ffc262424f834206746d3906d00c9092613f824900c9083e2ba90988313004c0d0905282eb004c281808915d905461348dc88223004c552816d02223dd2095d0b911361b340dd40238a6a123c36f40219cbe3b4c1508ec08027004c0108175004623ea009c021002605d40c9846a802700840ba801311c1047e08f83b507723bc208fceb507663a92009c02102ea16242bd80f10c36004c10782cb03760542011c02100461254299870f0ac1008601091011051008608f85371faa047c29b80230a9200840ad90970795008601084c91071047e01091010a8220e2010c0f10042083c61585890b1a095408f86c90de60b3c3ba85ed209e14f4253411f81e200841078c2b07a616242c685910b0615ec34887110c320b3c08f828103120e443fd88cd049e04ac345814f11d63d4212acc2b22020954010820f185603c40118549079e16242bd815b18ee0f2c29e861f02a2460480e86f280432f8401042819856440412acdc710590086078858900421dd412083892125083e07885890042083c12080d6849f008c2a4815b079606241c884751199083e07885890af618620a8c5890042090404340d7849e0a0403240cd876e173a043c28304aa019203fc07f14aa2ce41b88b3280ff01fc1b68b8680ff29c41b78a6a80e70d8c1b08a5e80cb44040a880cd00ca277c0c78a5102b6416c58e406582a2019403981930322083a032c15118ee0e7403f886900c901fe433815080cb1c441e482b31c6a31dc5f0896702a21304043852d09521d64165807f00ca453c06b818f147e117451e40d78e2238d41e482cb0982021c25481510a5a259c5f08c77056601942ed8ee10eb2272c25589d71c5e1e5c4ea406580fe05443ac8fcf1c0a01940c789cf25f627344e589d31542122c15887d30c4625744eb406580fe1d644d48a3f147a291418d81bf00ca0c12066c3b12202054406680730326035c107c9a902b6416c4ea40d7819a01cc0c88150819b0fd410780cd02a2063c06b40cd855a30f406642ada242259c1078151055a19e482e87bf031e330436c89ca855b033434a85010e361b54359807f0bb617a42f2889b05c6083c0a8875906d621242c989191dc2272c15d89d50956126482d843d13ae03247ba420f819a025c49980cd012e083c40d88211ee21f6c3ac81510b72139c2968489148e0ffc524420f819a083c04b8759208a29049038a46841f033404b8a3c819b1d64066820f0d1a0ab43e98cc1068a259c54f8ee71fde0df43128ae486fb13cc51e434592ce083c3ac82ad0fa633047738956855b033490389610eb20544156818f0b7203342448a4709e62c52156c0cd07ea0ab43ac81510b7212241a29207161d0d162598c9312c22c5493988f8855b033490389d4841f1014066417d8d7a1a3410741598eb604940ac817d08c21f2a107c12502b2480c1a240d7a202274a066c0cd12b203341fa8aef01ae28fc0ad905b15e1035e57586bd02a2139c29684a90a7e1d641be916f02b2083c2a991950fa6133406b850d188a05f421b91a915e5083e0448899112e0544241848901ca2bc43eb8af2819b0fd40a884e70a5a1d6434680cd12ce1ae44ad82ad14820e0c40b848915f2083c1c78afa855b0fd40668af70bee0ab4045908b15f1033634683f502a2139c29687591fba0ddc40d8821210a3dc43ad8483091210b4417883112c2258c4af8f6b017249f40668932885b0544770842d1622229c58a8fb101e6275c2fb9300885b0544273852d096610b46148b0f11f227540c78a470bee4222216c61d07ff05b49198f7887eb0fd41ff81510a5a1d6455087d31982255c3ac881112b10fd6216815109ce14b43ac8aa107ea1f52216c1510a5a1d6455087d307fe255c6608759208a256a1ffc1510a5a1d6455087d31982259c1ff8097085a110436c90451481110604b815124ba28f2216c1510eb2481c3e09187056601fc7e0848a87ff259c0a8852d0eb22a843e98cc10f760ffc2168441153e28f2220ca3f22020df2216c7590db2204451f43ff8eb20ffc822881115d610169038af087ff054456f812f0a16496c863439d916205421bed07902a10dae0c7815182a20dac615807286d70dac0a8837d101244040c689d486fb0df4880891886fb06341b5c1510a6e440465f92971012291a173cee1193204d407d8ff082a344040a8807322a629340ad905b12ce276c1b5839d15fa0d3c7bf861d23de3ad20a8c151149a056c989415192ca3b8488089db073a2bf44b386bb0982021c27584a90eb21514090815902a22c9c1be83ff15ea0b9c7ee881b104210143ad843702fa02e4232842d163d0e769038b1886d7) (ReplayFast.packedGroup 6 0xf2e73982571a7d0e160a28ccb18ca0c042e187c086e705b41bf8205077e20c41c783bf08d61c441df838f01e20f2c1c290b3153a0dcc3c98b64870b0bac38a837f059603c41c783bf04220e121e5c54f06fe0b2c1c7819d077e03c4461858320fe431c803855307963aac2518d6110023c922c1c0f102da0efc1c7909306fe084416582eb0a9e0e165518eab23850dfe1c7819d077e03c416785e5220230ac3fe88c3104a13c42ba8a3b2166424c0b682eb06fe160c7558e6313c226bc1c2871114090dfe1bf8141156e0c2a2c1c18f068a398c536438f877e03c41c782cb0f4618521c7c75d217e2c5c1df80f1059e084c108816d106220bc551816d05d62efc41486090c26187c854858309fe1e841c78670905314dc4148aa490630bac185482f833a1a5c0d985248ebb20b407845259ebe1d74292482d8a7a416c414d09702be08f2413c4830502107c0a7407ba4e601ea3cac5ff0f29209646181ba88bb17fc36644538e4a331a220c44108a609a412b87f103da36b2229c46108a61172410c44301191e8e0b0817302da0bac3d148119de207b4720480b88d641da2c3c2430aee161c095407b80f61532403cf2b195620161018ef09003095c74947ff82da416c01d84b28ffb1fec0b6454d8a7a15323fdc5b7008206ea3fccc7904ae30b2325c64b1a3e09bc74b464b84b2095c6b243cf879e3d9a0a8c64b259e05423f8cdc11a2a09a4734478d8a6e151c84b878d010d1fa66b48f3104d238023eec14519551e360b9852107a51bfe6088bf704d2300a33bc46f01e118ae30488c107a511a61378c208497092c69543cf879e34fc1348de088cb096469f44619a2a094467443d38c1218ac3c6823c86eb0dd44f4415182a2347a164c2c9109d0866078861b07a5006e00d82191a610dd6230846508d105661ba853f0d1a3f748ca81591041163e05282968ad3163c33b44d989b215a2189d2d30625164636a859084ab1bfc12a4373864e0dca3c9c2fb0f251bee86282488bbf07b42ef42e78df60b9a3ebc29111cd0dee0d0837a847f08fc07846578cae03c2120c24101e11f46836827c8a9b12cc0b940d181a203c20e6c1cd0a99198e36a8662850b3394142434b8a2a0d2a3e5c1e318bd1f0645181c48f7f327412c8c6e82ef013c0c44011883e00440bb4677898e19da3ddc117021a00923dac10d022e06223d6c21701b60b4a1bdc5c906f50f5e309872081f303e414a42898b5e0f5a010c2890041133626686f68f57064c909479da24a31323cbc0f11ba11e463838b848f13113c405478381c613fa3bcd22317491dd64db819315191d6e5338193135905f62578a6e824b1a34092881b02fa20723acc5b70f291d5e0ce84f08ccb16dc0eb438189e6028219bc2cb0c290b5e1c082d70caa0cda267c2f105da3c0a1f7c1eb1c350f2e49280cb0cc905f626783ef02f901968f08064848f091c1e5412b848e04aa0abc24702ad075e12381d68707091c1c1474f848e3892300c2470c011cbe83d806481e303c403243d1848e0f42392c247242108b6123822c8be7091c2f9440f848e103a391c247106d1c861238b42847f091c11f471d848e452a32bc2470cad034612380d08bbb091c2ee471b848e3dfa382c2470e4504661238118890b121403246fda2fe0192379c24717910a5e12382968dcf091c5c446d7848e1c92367c2471d7d1b361238f768d93236403246c7848e303a357c24710a51a5e12387568d1f091c8e5468b848e22d226dc24709b51a1e12391708cf7091c42f4669848e1fc2331c2471c2d196e91380648b97091c2e5464d848e21f2320c24724e918ae123926a8c3f091c93f4609848e182230ed23b00c9186e12387d08c33091c8a64615848e3012309c2472149180e12391748bef091c8bb45eb848e1c722f4c2470d5d17961238f9c8bab091c7cc45a38c26019213dc27b00c909e613c806484eb09d4032427784ee01920d8c1b100c906ee12381ba859b091c16642cf848e0b3a11ec24704790b4612382d08487091c1214241848e0902142c28500c9164e30a8064837306e4032427d84fa0192163c2c700c908d611a80648b2314d4359458d9c72328c7868cf51e211626053817285bf0b7c17a4583a33a13fc1408d551e1e09bc79d457b9e7a3a2c12c8f108ad3134426f84dd176109863f782608a0f173c79a437b8c0a122a189c69509f20c4a173c2e706f64114283899485cf23dc90c401380260b9a1e2c0130789154e009909c8aa3004c301430980260c2205bc013016d151600986e68447004c111454380261b1a242c0130909150600986868a6b004c7db453380264232062c013018914960098b0c8a1b004c84f450b80262e32087c013021d13e600987f889e7004c8114169802605a2278c0131fc513be0099032898f004c263410980260422276c0130d2d13360098fa88993004c7c843a980260ea2259c0131ee912b600987e88917004c2c94025802600921b5c36b1d0e34941348dce88d70bac1a1446984de37846dc81eb18a111961358465193a077c632446583ee0784718446188c209ac61781f71a7d118660d8ce103d633a222ec1ed19c1114e0fc81e319fd110622081f91c4111066d981ed1bb90d863a7836104d609bc678443d900a10f40fc81fb194110f67e68de287ff3a941ff8eca885b3b2c759826f1a55))) (q (q (ReplayFast.packedGroup 6 0xc34189412ba0b6146c290816d037a0d440e29103027e16ac352812a838b165c06d80e10ffe11f468e8077155106f60e98447145e1c2c4f48cc70d56404c34f4109821203c20a7c13f226a1102087c0f1010e250c2374007877e03c40d080070d2e3b84292400781e2043c388802b18560b2c8808005077e03c441680d10dfe01b40a781bd01be0b240bd8a3517d6001a0dec82d01a201b40a780e50c3e1abc1ba8f61145d053e30480db01c20fe4164822d06c205ec3f484630556296a003c00706ea17cc186413f82a2252c09f81f904a21fc209fc13f04ae02141018c1a827f1fc41018c42821f186c084d20708dd03461a28eab031e1c6a03dc4f3043d00ae38a802a80633a3c6ad82531bed00ae0688031005603c41678005077e20b4849905b02be14f465f8527021e1d3c392807b021242a40e184470f42132c483848d027d043e0788031105a14f465f83bf2126034401582cf0e9e01ec3e490a903862d9c40a88130fb61fdc078874f0a7a416c0af816d105a001415986f90bda1c442808151021e120c323813f1d39043e29e860d1a3a2c242dc8667089a1fb48dc810e81a300c4015860d01e20b3c1df82b30df203440a7874f212605b482d815f1286071438880790f9242a42978b67102a204c3ed87f7037a2a843338a170c4e27920e2c3bf005603c43a780311286416c0af80d1000a0b3c388810982da424c0a08447038601e6084850500f1070e8b587c8829f120c018802b02da165c29e84550b6a010c2b1413f8e4a17e4483843b0d8d04062688f5681a303c44168030810b118469a40318cee00ae07882cf000a0efc0438609005600c43c6882d02da128c25384ff07e6187c2f490970aee14ec2809065010a17b42184085814a0684042852523ad01b66fa8d5904d23c4a018c0f1000a021c309860500560b3c1df878d105a05b45df84a70e2218cc34982ef0d9500ae0788005010e18241b0802b0bee08b4389882d029e2c1c140402b800a03c41b080870f1a20b40688826800f0f3c67981f90406306c4a5826f18a10016078838f06fe0844002802b000e1efc64a400781e20e3c1bf8211077e0014015800718f631c41378c1e800f001c0788211040a00c42e181db038a03c412c8257185d00c66328c5d04b23152015c3bf071e0dfc002820503b603c4015806d04b2095c0808d0b01e242cc1d380308203095c232406d80560014078806d011f3bc412d8d3480db0014078838f00560efc1bf8007040a076c0368e4104b63402036c14500da03c2015c3bf071e0dfc0028007040a076c1d3802b1cd2382473c8145011d00ae0788005071e00ac739826f1a2900ae0788005071e0efc1bf800703b60514015806d846642ca015c0f1000a0e3c1bf82051c2209bc67d4007840a084410981db01e215ec003802b0c9639fa015c3a700563bbc0188e3e805703c41d382591e0a00c47264007999632a412c8c78800b0dfc1088213071e03c400280070ff232a2003c007000a0dfc10981db071e0efc078804b005600a403682571dde3c440a2830105364714033406d8052012c1d38e8b1ce2051418082e2805700141bf8213071e00ac68f4031853600c2015c00506fe084c1df8d5706fe001c00283730422084c1c783bf053600aa018c04b028a0c0418f8b35038500ae551853d101634f46a4832b1109001e002837f040a084c1c780f11c7e383c12b8d08800b0dfc1028211071e03c4002800718ba315412b8c1c800f00ac002837f0422076c1c783bf054231cc60f830118e20e9c00382f105d631f463683290fd619b2003c301027e30e4036831f0062001c08042a18b8600ac002837f0422076c1df80f10542095c0e2cca306020a6c0e2876f0f320e9c19042a1805600141bf821103b60efc2e183a7184e0c0414d87c0805700141bf8211071e03c41c28c94800b0dcc1bf81db071e0efc0788005054200ac19283cb1cda11ae2048b1321c210e21e5c0f1089a39bc205863f101a199473a432584ae3ba414d8cf50c7e3bac205844d1dd900ae150800506e60dfc165838f077e0c940158d34864b00141c78d14805734dc195829b19ea34e42268d3b005625a42358cdc854300141bf8205071e03c47158e0704ae33fa002c37306fe08140ed838f028a00140148877064a0a8471d8e09089a027471e88f311390a860a2887701e20e9c12b8e0b089a3834150889c864b0dfc0ed8145000a00a41d3804b00ce0a863988799064900160788665000908ce02583a700d900160a2837306fe08140ed838f077e001468c8d2319f60a9c0cb8cf50ede1dc468d87990e66113444e8552800b05141bf820503b60efc1d38233000a34040478d42800b0dcc1bf820503b60efc0024233874e34346ad808f809601b62ef8301011d001607887590be205141e58d0306560a840028d05089a191c683400588122c4c01787af0f6e3efc39a8233000a01b21e5c145074e0a7c0cb8cf50ede1dc43cc8733113a154c22683cb1aa5154e1d38d5507970c0418f4373a3660dca1c2cc6f04ae308a1b9c37f040a084410981db071e0efc078837302a60e141e5825904de34540a28c1e87970f2c774814519450f2e1e58e2b1dde3254734829b19ea21fc77543cb828a2f54638438587960e143ee8ef087973bec0a28cb6870b03c41d383cb028a0e1463d829b18c9) (ReplayFast.packedGroup 6 0xa1210fc1450431086e062849e83db104c547418b8a9211b20bec2450c7241d20b3c48308ae209a09ac78f0529032e62781f903d9031e289853d09fd020602587b325e101ee0be8a6a80cb1dd453b401fa4b2007c0ce81b3036214340328613062a031c06180cb004a1d5c37584cf12864b94050846f093e1c7c2f38cdb1d2a22940668ea280cb06c40ce8691072e059c32688b90692062c176860509aa154200fc01f058e09c403281a100f60e4c45c834105ca13ca03dd2870445007e10d801f0c0a18b4188401f843601ec00f8247010204d40658310810300340408819043e19ec04342478026007e00f874f048d04d6189807b843606842f486030c260054007839711722e2c09a82e500f5086e13882850e0a1c94366874f0a16241c10d80750102032c09a4223862a1a44163829b128609c486b867f237a4ac4202822325090c560d8819d0366184c189413590320e6409a84ac8627056c2b7854486230b1c10781d7010d0c0634a831085cf0b9c13382631e690b9e6b582651aa102d605a8ac685c71b0c38b427d8ef229d2125c435254905fe29b8547212e05cc290852700ba017c4618537212e2a740b9852100ba165c12784b323ea05fc071805b00b2015c29b8f892202151c92c84fd110e0e847fe84e30d2a1a8c11087e107562b3c56889c3158a2b2455c91b5137905fe02e824f0a6e05cc2598547212e1484293805f02fe165c8fa816d10123e2454e8e8d220221641759259074218dc18983ab03ea0a1c7478f1504963b8a0bfc5371d1a425c122857f0aee151c0b985210a4e017402f82791f1205fc32d85ee82ff14dc84b816d0a8e05cc290852700ba017c74682eb169a09e42cb824f096647d454e8f8924b213f41d0817f03ea13e434a831484d70d74265835e82ff3af40bf83b5050e3d0c32a8f3e82ff3c4c32a8f1080bf09f47cb828480bb2024770805d0afa06740d0858b0c2e021a02ec537058e3a3484b816d00be09ec13a82f103720bac92c86df01c2037c29b81730a4e165c25991f50c6e182c36f8521153a202444383a10a8e155c29a8ff500ba02dc24581f50b7e09ac7748f131a8639e46518d8b1c7207ac0bf426b83ea18dc1d0826b05c60b9c1d9828685cf3d0c3698f4485c70ecc5d3426b8c6e3bfc77e8efb0da62d5202fc5371f120b1c746909700be15d42bb8579048a021c66385b32172221c36f85571c4d017e443805f01c23e4a02fc5371f12425c7468a9d02e60574163805f0d4a17bc92c857f0b020e841d490b880bf14dc2cb8173096647d41638521153a3a3484b88090a8e0b8c92c84fd0742017418981f504d62ac456b405d80be017459491d085c7165c29b8173096647d42908a9d1d1a425c1738087169a0b8a173c5970a6e05cc25991f50a422a7474690971012435c171cf890a8e496427e86df0742037c17181f509f21a54824831285c737dc79f8d5b19720b746cb41418282111a167ce8918e6102474542a1833a0684124426b854209aa0c2c5a90096041a0acc16d02260b3c6e84125824a06140ac893a830b2a74092c2cf1ba20b8c0c2898909ce14b42548dd1127625d4092897b1926260a0c2c2cf127606140acc15913050b8e812806e830b203c6e841598ec614dc27e855b090606144c2898d13161ae47f0898107e21f1c4b54125931a1af43b183770d1a205c2418fdd0a7e05640928984859f056c82d8982819f148c28a859b019d090e2bb824285573c241378d408503064c14042a18542391c0f08cb4854307ec3e5426b9be636d40f78c4a80db01b4150826f04d633b2150c8471bc902160428f6c84b737fc6dd81ef18a507b60f682031881023e150808f04b609bc734408f9a2a096404742a19ce634fc12b8ef084d3320c1f78e9e827f04fc12f826304d22fea14dc6fb04e318142fc8248843324b410c892f04e22484140892b1236131440f87bd0a6e249436f905b1fc2123c0ad8923124e0c3c48a4271925a03c410c892f123609c4173891e84e3481c4924219908649643cb891b056e08641388921185609c4490892d05360d445f0891e853709c4064892084e30e9c1684219922a152c48d892d0536247c1bc822706a20cd43cf877f043224840c88ead1cb2302c49585370c550866496891f06a2246c113860f04e2069410c87d085370a6c5f08920853724544968709125a0d4c75c870f21b10a060c891011086245213fc521088612ca12ecc2b0dba105a128c5211549092e1968b82838b16c43314085810a095c3f84141838a37141348140827f04fc12f423384fe095c1268eb2838b111c12b8140837b06f412982571b3d06f66d182691b39053e68f824b1a9105062238d1904a233b209fcbef04ba2fa2095ce9d021f0dbc12b825119ed0326002800a80632b641a88ac080570f0400283c2800f1f44002c005000e021c1df800500561c44003810f18560b2c88080f108de1d3c084859702da136c82d815d019205040188b53092211f47bc804301890326237905b02be146c29084db02da165c39287050e9e04ac0a780c9038a04fc3f38a38819311bc29e84db0e4a1c143a790a7037a339c119803116aa124406490191ef215043784233a02a0ca45cc414f82da165c07087ff007601dc26088d28257416c0af812b038a05440a78a3122060d4422341c58a36148466385ab25b2)) (q (ReplayFast.packedGroup 6 0x1a41424201a25239020e0c14522ae019a079c9090e5901a675a80f31c8201a4057c1e51de101a601c8d911d6a02bc798829922261fbc3c281cb00d2186408f82c281e703cc6a580391b223ad40578f310c9e072c79282090b62070420084291956209437240f3815e3cc475a81db0c9e072c79281c108523bc40fe8caa815f0a140578e4101ae174c8028b2123bd02be142803901c602bc01c861101d102be7958eb50072364452787710e920a440268d4b01361f5c05e845f02f63c4c31b86eb0cbe3cd2034c0e3007301a475a80f301ba32ac06b80af04460ef423c8b250bee11d480285bf1e563c4c7208201075e012c1478038844703cc06e8cab1a9600a403482851d6a30446098f3103961974720825903ce012c1498768815f03cc03480d71d6a3cd40578f3508f21cea079c069044603cc3108271050903ce0348247000e3c94079811f076230a413140f3844601a47928eb5054203cc13286611e55099686080ea844701a412380071e4a3ad432782231e623cac1328a3b0bda43f4778811f1c82079456342659f263c940348247000e28ec08f8263a4622e92034c0df00d2091e2b0850680d3091c0348ded1a96037c79280db1956098c0028f2b059a102c0fd86c507b61d92131c24700d237b406d8cab1a9600a49558e41009607843528ef11e6644348a38862848f01a46f6824701b632ac6a5802901be076c16385f70c3e3cc433887291c823bc402585c5221a1cac3f786b7222e3c4c17f83391db101a61238d4b01be3c9406d8cab162e09d46be8e410bd2012c2bb80691e3a1794109867080d30964014840700d21cb43d88f631e56084c41242479a963a0404e808701be3c9406d8cab1822304c1238401080e102c78e8f2b008a16f432e8213180e06ec7208f31065e0b62123cd4b1d02027404380db195600a406f8c111826091c131842f0cba390412c804b11e601a2131c0df010e01142de859707da116438c4259828a3bc2123c087048e3c7448187e2848f352c740809d010e43bc0b685a505e23cca120c40108120fa478e423f83ce080472092ab1e5508c600383c8825304a45d7400f801e08fa00ec5cf069a0072007cbb70012239412082850462227c12386070d7e003c1c08257981a06ea118cbb711ca002412082850d221bb430285dd16b6180c1eb85cb002a026419c8a1b1fea095c3738cd30bca16c415a81bf0a2210b462b8cfd1c4608c470e425791ca0e02120c691059a1c8c1eb86ed0c0a0ce47fa8380847f035c0438083059908f65038a7284770ce41b48776847314244d042338a2e14840b083d28443010c954418b8316065674c826f1a49062e12b82591ad5032e0658c4f03162f5c623418b83f6208a0a0c4d70e6e0a5209ccccf1e923d546b5846b1ca504061018f5481a7026c019879c81530b1c0788aaf00ba431c55981911459029e30d81408117062c069401b85ce006a041c213014100260048bb6803b1c345f240098df23ed45564007800e0014142800901e2020c38e8577003a0a6c120910119c5007604180090536001400382a101e230ac88082850c3200f438e85750aee165408083c1048217cc11f8015003a02a405280a70d021ffc09c80e902e610043a690f1084e105428780d109c61ba4318808b085a0ffc7118d811d9e170c2f187732225040607884f107121852045c10104ce099432a8d488107020c688808a8203040413181ca820335a43248d64811700240418207000a0f0414d800701e20654309861f011604bc08086db13ea09bc34441018dc218ea045c0f10536065411e80a702e6020c7f6882d2042001c414861f0c26440400486190202022c0e180d102ce031c792410181e20a6c11e8829105a187c3098777000a002420880e9093e04049464195853600141e08083001200f419c82f7021a0e2407886090c32001c150882d105206543018533004a475c03e80550902128416b41958012020c01e829b000a0f04880833b036a425c1f6852b01e220a441683391fda001c1c3838b067a0e24103861906ba0a8437c823b01a23fd42c8848b09ca14046908623045a120c1108195219a1f4c3ec8cc10fee491c8bc8239056e063c52f4195846606542548bcf16ee2a1c5a5868d20520adc32c84031d8506565468bd9032a2d5a119ca81168a2f040cac6d9056e0652110cbcd17a2330c3468b788107001400382848013001c0028285000a002411983c101e20a6c071861f07120294120857704420b9404185ed03750886078822110490b96172823318560014075849f078203c414d80e30c3e0e1c1c491010d461aac0b6874d20c2062a172c00507820a6c11980e301e2187c19d905a84670014078800705da2a9c0a2823305c90bb6551821884670514176823304c630ba176c26508d10b9639e8c2480130a6c078882d053603c4414800505360f0417280e301e2001c553865705da209c0048311a202087a176c00505360f0417280f10c12195c3c142e581e2187c1c385ea8537001400380d6846732240a28ea483973ad479586491e61001e002867720b60584078815f0c020f04461824f0a9a1ff40ad80070e220e9434a81ca829f08cc0a74271a0423f8419140078ce6001a111c6530cc23ad2003c00701e2088c138905b0ced09c6293851b0a42145c19f86ce848f1b0c3204223800a) (ReplayFast.packedGroup 6 0x3a04789847f011644846d4408b814a013c01c8c110076062407680f51db20bfc0cd8f330d4e1a84045409f80720b4a016c03f1bda3bc401681f103f2077c046ceb500673cac3948e40805b05b4778803f005a32ac0278ded0c4600e401d80b11e5602a43af8033049201a410b809105aa108c04f4033805a32ac01d803f009e190c0c48e4101da03d476c82ff011a3ad4573876b00663ecc2b3408d809e00ec0c48039042e042c04640a981623cac0168cab007600fc02787ef01f2190c0c48e4100763bc401f803901520bbc76c810b15fe46dc10b8eb481f33efc3f7803f0c4600e4740824900d21ca410b8e4105aa4a62054c04f107602a2058c6471e4900ce6f681ad0066352a054c189010d00b601f8ded00c600b40548eb501f21cfc3948e411de227a40d3804b1bda00b4058876481f302a475a803f0c4600e404380a50c3e18241fd8ef10072087c01c8c7505a103ce14f911f0ee21ccc025806681530acc1424069800a034c79a821715ba3caa01fcd911bda352c1428069007e02a465580f3000a30ac28340f380720b44169925303b6390488980f90ed502a6142803f0072085c079403f850a37b401c8f2b007e076c0fd80f3195500fe01f8f1d1e5637b42ce8d4b006602a465580490812041a054c285007202a410580f385a6034e01c80050662141a054cded1e5616746a58033040100fe6f68f2b0b3a352c01982851de207e401f8cab0092034c6d480f300d6100405484bd1e6503ce6f68ef103f2352c01980f281a707e40198143028102a67958ef103f2218c2528764807f37b401c803f083a468410040698c4601a4338401180222542034c069195636446a58f25013613d41048e4080d3364479284631a96026c31186471e5601a479280391e3a115c468841f132501a67928c11182616bc03481db03c20c3472040699b2230446098267055a390202ec005015100e601c80691956040c0698f2b1a9601746f680331b223bc40a2814181e621d2096c049054a05ec97a8196815320a428340698206017404380391b22352c04d806901c23c94054820b05960b1c7208ef104ce3cc4309822d02ae04b478986eb048d04b6152817b075a295a054c06901c23c94081805d010e00e46c88d4b013604b472082671e6205047c187a70152157c283414180d200e46c88d4b0136040c0708f25025a39041338f31028218dc12380a980d2040c01c8d91000a1bac1668f13054a02a20a0c5d10b2e11ea096c06901c2034c131410381a63cac02e8ded00d207ec0f18cab1c82038413140d380ba37b40e48cab01a607dc77840d3825a01a40818e41041a00e402e80870be616546a58ded01a63642081c1c9195604b42d68f3300ba37b40f08103007236446a5805d1bda072465581e10e5a0502117c407250249ea0e4c05d1bda00e46c88d4b013601a407084f51e4a39040e48f3104132a6c13341c98072364403484f51c8201340708f25025a16bc5698f1d0b2a352c02e8ded0066021c107874108be07241528f13080a091a0e4c09b01821d1c7d08f5d24b22d2a096c05d010e06840348c1118260ab4720812d03b60b1c10b8cab1de2072479886050e8217241bd861309da15a20e4c0391b2212fc6a5412d9826304403482ad1c8201746f68a9b00d204b465580e11e4a304c60882ad1c82017404380391b22352c04d82671e6217242b88f830b2e43c2096c0391b22304c6088069055a390402e8ded1a9607840968f3122261dc4399814184b221d2096c05d1bda304c6088069055a39040f080871a9600e46c887410ae24964200850724f61a943968f3302071d8477a4081809a0aa4476405d9822304c02e85b10cba0204720405d8282040c6a5805d195600a401c8d91009244846d48041025a01a479581c90102390410281bb04123c74117806b0802090429c844b241d08be04d84b4841300a404d8409096a49ea0e4c0391b220174655812d1a9616f478e840924f61cb43d88f6282833cc402e8cab1a9600e46c881411c82020415485bd0b623c741828f2a82833cc402e8cab1a9601a401c8d91040a2c5c1048e811e562b7479a8005059a04d2081d1211b520104034820f0c6e020472082050ba606ec07882eb156e1bac0bf850681030174655812d1a9601a401c8d91010209d40a08e808103352c02e8cab005200e46c88049224236a4020812d00d206ec17882131e660bac7788f2b1db211ac2e1859905fe19bc78e81c901021dac20087cd0cfa0c8a02ec22f0206117c01c8d911a96026c096806901c23c941328e4104ce3cc4108820f09121c7455980f100b908be01c8d911a96026c096806901c23c941328e4104ce3cc4108829d054a3a0478982750c2608b41c582cc820700e46c882651c8201340968d4b013601a406087470e8a11dc08181c70ad6170c79585b10c3222541178e8084cf013415488f084cb01a407082110412098e45f8670825b05b4034826501e2099c7408263195603840ed80391b22304c138820905120bac7208ad31de20a7459d831d062e279c0968b2e84e301a41318cab01c23c9479586471e6222fc408426580d2098c65580e11e4a076c6a5803904ca3642133c06904c632ac0708f2503b6352c01c8d9104ea099630c85e51e5639ac78e4263900a3cac0ed820904470cbc72042098b623044609830c80d3)))) (q (q (q (ReplayFast.packedGroup 6 0xa14280903b05a5024651d803080d3000c5db86910df21ac2018c0030fc900ae0018dd0800f000c8ac400581861eea001c0691856001411882cb0122001c00192070cee00ac01886c12202289c1c3892901e20f3c141831b057502460028091059630ac00192070cee001c078816d06c601041788256812330ac00192070cee001c00d80f0811b12040564005800e0012045d097007d00164438004810715dc9514005800a04240014005846203c4002800317c201a420b836280d301a40788007118620942dd825680d3001c4448230806349641c58002805b0d2c84b4003806200b42db8231000603c477082cb0375000e0168031046200147de800b15461d3487c85b70cee14f400180f080bb1d6443585fb0bfa237c3a68528806300c43e8802d0cee03c401fc5f50d1d00c601686770a7a03c401885890d1d00c6002803106d603c2018c00500620b2c01680f10b9e43e433b853d2202130c3a6800380061bca018c02d0cee00c401f91010a7a32fc141403fa2020014016867701e200fc82d84db0a4e227a01fc00517ce173c0e180f08063173c0788031007e0d441b685cf000a03c471a805d00d100fe07885cf0062001401f8e3516fa03c402ed10106fa0c6c042403fa20200b42e78bdb005600fc078814709b6189c087403f81e20df45ca8031038603c404b812f16fa089c18d87f0805b440404180f1005a1be42e7805d01160b2c0b6803f011a28a41b686c106360d443808097050500fe07883cf007e023a046c3d7010e2374048408b805600b40418357005a173c88080f10722070a02ed173005b03c404580f1000a43e402e8363044a1d3401f808d036a084410981b3001600b41e9408d80ba184c30f85d506c617940b3808d0246358a046c0c7035d00b61f6802c8117001c00d40838462022c041808c8123028433981c481070014078816d0c2a0bc4041408d811603c4309800500560d8c41680c9028e1c841b6871b06a21fa43138bda8117021c0788231000a103c0058aa306fa054c040c2f105d60714050406996fa0d445b2405d8316375a01fc33701e100f621f91e280730d741a1835e80670b6c1aa402d81e200b458b8194805b03c4155802d0cea09bc0808cce805b03c4016803304de04e2019cd5f1ad6359c6188d0f0b421024017804b25d900b6078813904de0514618400382b6070a000c0390002496461580031e2600b409240038006000461592590742471c0004003953a0006283800700023cc42838003005a3c4c3758716805b0eb4778400380720562000c0011e4a01a40018039005a017416a402d80023c9401682131eb500460a180f28007004401680391822304c01f8cab007a000c72082070962467c7cd8503039a4742001c02d1a9600cc04082751d02098439b8002810300040348f24807f000479280811c8201a40168275007e3a02040c01101023ad439480011eb63c92040c0010c9e3c92008cd4b00023c94019802d0c4600e46c8809b08c602047208011195601244478e8104ea01a63278eb48023067401e8207002100060008cab00720c447784047a2020862000c001005a188c034804701e101a604580691c81022e01680010c4600e432881ca80d3000475a82930072047c4b540478c32072a000c02d0072000413a80471956084406982d4808f00b40008b17033a30446098063008e00144618507205a14dc26884d5122201842598aa4808f00b4000804704e90006740800100720b4c02ec033007200142838f3504ba49644aa403f80660b6404e8d4a800300b401f8cab006600e410982051de20554720814500960a7c0e387710e6608640338001022a00bc20083231e3900fe01682111a9600e406982d5007a06746088c1302da01a46c8874b009e46dc28184150222052c271900d0a0d00ce016803903b600cc6c8803f00ba034c16a8d4b04ea3a04034c7390ef63ebc001405d807e00b402e806904ea3a02034c02d0066364402e8cab026a352a02ec1db104a16c4403403f9d6a076c01f8cab1de207fc0f28f2b2262390201fceb503fa3bc2019c1db006632ac01f823f1d6900fe0198cab007e1ca4111403f900e00ce0ed802d0072304460980331a9600b401f81db0072034c16a82751d02027401e804f012239046c1877b1f5e2044795842302923c7201fc03903b600f48db804f0122140c6088c131d6a035c0c4812716c202bc72040339f36073489d402d9bda00fc01681db006632ac14280d3013d00ce0fd81f303c20232016c285007e021c019802d00ba011e01c82d0806717142e08032805b352c01f8ded005a3cac3948e41008e1dac3b090fa808f3bc401f8087014a01a46558ded0072445c35b82fb05fe3c4c76c87df01ea05140a68218805b03c401f8087014a01a4655802d1bda00e46088c130b3a1b143af87670fde1ea42f186450802102479a8f1d0116129c2258445008e056c29482e3046d011e05280391822304c465920b008e39048859009054e0bec78988c10735022e3228f3500d232ac6f686c50ebe1fbc01f8087014a00b401c8c110aaa022c1708a9d22f6232c9058241008e39042bb910b054e0f64789408b953a0352034c62300d200fc04587ad1e55022e311806900722b7479a82d11bda167401f8ef10c4601a4016803903521d7c3f781b705a6082c72082610d6e) (ReplayFast.packedGroup 6 0x36880800d075605b43a680e300b2005c1758f61050a3e343e84017815e00240718059002e05b487c82eb0fa20ba402b810f03ba076202bc7d101c6015c02d80590d2204cc55684e316ea1aac3e78168801b011c5df80e300b20c2c0d383ab02da1d3402b80af0b2e0024006905b2116146c0d7861d022607643f0813d19762184780400d81c6093c0068017018a03ac1d58015015e127c0ba81ca8377109409986a3036f06dc7a340e381c6011a057caa5035e02bc02341af82c2057c0b6860111861fec0dd824301ad05562ae815482f3153c0c981ca82df1024757412983da06340948a2482cb146c119415398ba38ec2048e3e829b10bc0b78030825306440f64125936604760c8812e81f704a41a8811480df3f640d882c4808f05340a9812500de011c09d818d02ca0c6408e893901f60d3c0f48255126904760a980470276471c01540fb808e04940a9819324b2251204ac285237e1f4203ec07d006101be0a9880f0056203c10c812502a601bc0ef8ee109fa3e4c29b880f0d2a047404a91ff19c603ec87c882109f2148418482ef02e1047644384fd1f26203c87c8695023a1a9410a842905f22c2c1288442823b13f429b8695023901be0929259035e221c27e8f930a6e0534260806f0a62203c10c869502a605e40f881f3023b389c0b9816d02be04743dd41f383e2120c34a85db0d4a07cc1a982bf0c1e19ac3fa8c37249207a20f9c0fb1dc21bf4746810b05fa00920f8ca430da9077e0c6882a82f3054c0929259238e05e40acc10b07550496092925902b1054e0ef894302a5077e140815b153a416c4cb414d808e053409d818d03be033a0f1c3f30061077e54e8946807313ec0184003800600e203dc00300f502d600180b483b3000c5fc4065800601920e6c00304d5072e001827c824b000c0924159800605620e4c003051501fe001807e838b000c0ec41c3800607d20dbc003050d06d6001839e8367000c1d141af80060e520d6c003172106a60018ea2834f000c1af419b8006231a0cbc0031189065600187a48317000c86d418980062b320bfc003111905e600182d282d7000c168416980062b1a0b3c0031741055e0018a7482ab000c5d241538006260a0a6c0031315052e0018a0a8293000c5644147800628320a0c003175d04e60018a32826b000c565412f80062822094c0031421049e0018a0e8247000c4e1411f80062e0a08ac00313f104460018b84821f000c38b410b80060e82084c0031675040e0018aae8203000c59f40f98006278a07ac00314d503c60018a5681db000c1cd40d58e9a43e41ac40d3833e474427c85d6819f000c11c40ab804a05a411a80aa8113022401840cd89ce1d4a064cfe10061031e21d9019006102c606b86f50fa102b60018717001500c605880c7015a00c48808a12815b44044048219006300c40c680ac818f2a74058d101006202c40c881931362250c5094031800600c4539815b02e6000c29e8b9a8063031c0bc91010061031e0018b9b000620244c040b180062e7c06380b11501031e4a18bbc816344040b540ad927a02b4540880914fd02b60c99101136102a692a8c8280d305848ea4031800608f45cf401d800601a401891010152298c00e8b6e8153440401880690eb64404034818d22a901a6404806900062da2034c16d00d2005429b8547154a425c3a68527015e02a405680850d9e0f3a057c00302fd02b617887fb0b0e023a054c809220202b2034d101006201a45528ee1096501a600188c9109a063443640318006440401888c9109a064c54e88ce806300c40b6803b09e2165c64c91011b7e3e2c54e894300d202a40e8800f015a173c7158ef713e6064c59882b91d3e036c9568d8705523bca056c00f063a27ca054c00312862da2034c00312862da40b691010152064c54e8068815332fc64c89f7069e0d4c3dd89ef046a0d9a034c94316ed00c6001816d01fa0f1464c9101001e2a7465f85970a5600c48638f6901ca038c26a84df09c2120c15980690012074406589e9073a176c38b86eb072e120405480af015a2df41a78b64815f2dec1a78b62815b139c2dc87d50fb23dc43fb84bb07ba134a054c00316de0fd45b6409180060b32034c0030062038c4618313059a09d2018c16d000b3264002401d831e27c2007c94d001e2af44048aba801f000c55c8193220226fa004c0030df20024034801d0d0a16ac007401d800601a40048bb711ca00c42e786f90706003c34180ad003a02441a880a8815b14f42a581610d861a6c3a685428153000c3c840918062250c04f4069800600245db869100621be40348685070628ec0b692df097901a637c80a08013000c0048091176e1be40348ff90a02028444f82f90362301a004c00301221be45db80a100d2140427b822100122394018853d20b6250c84b8a3b0a4e168c2c9869b0916025e0018699073502460018bb700621be418180cd00062edc01880910b46239404b862f098d025e00180310122168c31a8b5b01522eac04b8a790b9e2ecc36886f9098204a40b680030cf203f40898835141e2e7c3c587c3061d02a600180310e0e1c34054894314f502a6386870702f2027e8808006812f250c018409180062edc01886f90122025c614816d05e2033c25e8087113e20d47c14097800602445db86f902da000c34882f1097a)) (q (ReplayFast.packedGroup 6 0x13e2da803b08a2013c28f85190a4e1bca027c03b002603541f1815f02ba1d3c1ad92d5012100ee8d1816c805700ac016c1790249005e73d84071cf9004e0098017000228ec0d49101005a004c0008017147600ce38d81931d5500b6009882901ad005e0098285008e005c02d84990e31005e00985650509004e00b87d100b6013c8b6804f0062005c01d814f002600b42048032809f016c01f80468077016c023803b007f1264237403b80b6005c3e8874d11be011c127846f0d9a1c94227849b092210d400586a30d5603dc07180a30e4e230c0124033984a0934638402d9a8a093473d401788ba005c0a685b50f29005e4358047002e0084237825f17fa043c01f86c302c21e22010c49b08dd005e22e85ff008e002c24e849b00624a9485f85b511c6398432f8013990605bc759400f9cfe102473d40059b1e10246c64003800a05b4001803b015e093c87c810d0226003c0278177236e1eec04987d1005a031406182f10e9a005c534850101423f4432e8637021600840094017800605b401d810d001e05dc3e8811b049e013c3ff9021022646dc06e80930a02005c26e86a30855005e001816d022600ec007804f01261404127810d02ee1f4417891b70f76030c3ff80af0d66176c00b802b031e0472015c1551439005e057816d0226000c01d800f236e093c02787bb01861ffc543816d0226000c01d800f236e093c02787bb018602bc08d8065021a03143ff8005002e072c15e8193095626d200bc9ab0027004c080400f82da044c05780170056000c0b6803b001e05840748017022600147da80af0b2e0144534805305e20bac0508f8100661844248889f036a070c0db4053835e0584290851721f23ed402f4051800605b401d824f001e12cc029801721f202bc087869104fe1aac028878702da044c05781d900aa457451b40558322457a028c24f21f205b4001803b001e02bc087869104fe1a9c35584b300ee00c402a805100a606bc0b080e9002e044c08d8fb50b2e0bac19181b91fea0c0402b849f147612142ec86eb0756069c0ec85e11c8e3be40f28eba80af13bc240400fa0b603a40b68113000600ec7da80af0b2e003c01980a1021e1a4435984d121e6140400a8053093e120431686eb0756015c3c3816880af1bd41a3817d01ad00ce21480830126127c33f8055090203fc142401782da044c001803b049e056c2a2818320b6338c34084d509c203a421486b3001f1a141788094800b02bc00440038006038c127816d000a011a001c00301c602bc127816d021a044c08b80c50055000e00780e3015e05b4001811300ae00b49038033002e0a1417880591d3e3aa475286d3000f04a4003405982da044c02c83b51c5632543d581e715a901660b681130395015e0b6824f022e038c00780eb0006015c3e882eb1f6a035c0cb874d00e246f47cd80b7013216dc86b80af00b2395c6408d271c323a9c6c1875108e5016608981b30582072a009c0f9031e03c2007c0e3015e093c0b68003021a044c08b8013001e00ac05480c500af093c0528f8d045602dc1758284801f004c007816d0006038c057824f005a1ed402c8017050a0bc408983b90246001c0fe81e518ce31743698c64802f038c2c78279002d004e0b680e3019e015c0ad905b01c6018c0b6400f82da038c007815b20b6004c031c0591f361ed42bf80b08027003c0b680e30026033c0314013801e05b40718013019f00b43da8c99008d003e057816d021a044c08b80e3049e00ac06280a90456003c0098c83240e0ecc0e5400f800602a4057816d021a044c08b824f01c600ac062822b00c60ce40a2859f0236002400783b3024603e40a3814b024e080c25540a982da1d3400180e31f6a093c06b87d1005a0bac0cb8071237a3e6c02bc063002500b60b687d105d600b2019c16d00b207443da83070059004e0b681130006038c075872f05d60bc446180af049e004c6418c57191631fc1d982ff0cde00cc1968c6b014a1ed413c80b71912326405480ce802705b41dc812303ca3164633866f008e004c17d805701d9004e62e8c59003a00cc009832d016e029462a4123822606240918047031e04e402bc18100ad018e0b681450226018c0fe83b9024502de0768197016d03ae30f80d70ff61f42031c06301c603ac0d7861f20b611bc06b40eb82da018c08b800301c6093c39782eb026603b40cb80eb016e029406b413382da018c08981450006038c4a18181001e0ecc097400f9c3609a474d830105fe003a075c06301c63e34306872f037205b41758113028a02bc00481170e9a043408d800306ba02e47da824f01da065c01591c909b202dc03880eb018a02647c790d70266120c21885db0cd61fcc3c0813d0766386c1348eb705b2396209ec12301f2052c0f592c2826705b408b810d01c6093c02d821b094d01c608b90f90a7a15344a1803d00b202dc076405b81d6011a02bcc9918c21eea00bc00301c61f447c68339240e0bd42d98094801b04cc0874003801a035c00187d0801b05b408b80e3049e02943da828d0019000e0b68117049e000c2a689430019000e2db886b02da0bac17883ab002e045c3a68113023643e405780090dea435c2fd8133021e02847d580831eb200ac2808071000606ec075401782da045c071824f256600343da854d01ae1f448de82eb0ad9) (ReplayFast.packedGroup 6 0xc6402481931afd012667f8db1110238c201fc4ab029100de00f803b0036056c0c38f6909c213544a186eb041e2a1401f90d7010e0dec35a401f8036056c0c38f6909be13542cb894309021bac317862d003e00fc01b86ad010e0684263403f803605b40ce804106260f4413a403782b6006c0c385971ed2137c24086eb1f55007e00d85971ed2137c240801f0005006e4a180370036030c0b68c99007e005e00b8086807f05b464c87b4806f006c061816d1932008200dc15b154a043c004816d1f6a165c64c894302c607148b28037008202ac2378081003500de0ad8fb5038a45940b18aa5021e05b400485971932250c01b403b82b62a944a188ef000500de01a8117015500d62378362805f05fc445834f112500a6003835106a600a407a818f022100a6003835301f5004600881c900fd00860ce87ba802f1eec2be858b0c2d004e03d84af14010046179807300fd003e0d88002800b165c22a4001802e011c0728005005e003c0098021002e00a46b68dc301360124000809103b6004410680851b66051414e88750e561fbc3a18755222603042df8def08be241a008c0130122076c002802f001e008400b80291ada011c04d80490022379c0008151081200c493d8499093a124c840872b010a3dcc3438743028a0a8c05e89eb032203e2017c001006a00042ff80110d9a0532014c047000200a4017803588de113c045402f802e0392014c00f04a6008401481f71cd100a60078021002e001434e8253002239ec2d4885b010a05148ab8874804f037c02340178002004c873800f00420044002885b012205ac0ed80df029a083433d812b010a0514013825300a239ec00b8184804f370c0798db2801f0044009800f19ae009c3948028804f004c0078cd70022009c014c14d01be05aa013c021000a33ac68081e100960004009800f19ae439c68b80111a8a16a442d867b1a9a171414f85c7038d003e0108049002235140028ceb10b6003c0ed80490b52070469a400f802235140008021001e100420484531a91003e0088d45000a33ac2d4802110b6041c0fb8d3480030084008800510b6004c000800f005205341b08873080e1edc39a802f006a0b24024802700d500d639480911a02076c47f402f800221cc3db8735080e09b401782c90e5202446d981db087100be2d08027045d00a600880050042216c0098029008e037c1648049013602440ed8057079d00a60238021000a33ac01480130076002c1e781f70022216c06f82c900920514033872d0ec2218c3528d4e805300440028001001e0084679840900620134008800519e60084000800f081200c48408087002605ac06f84991ee6034448586d6804f076c048400f9a8a09b46f34005806a0044009800f000a00a40a6400f82d6004a002c48300260acc0d280350c1a0014139877d0fea00840138d01009600446a2802f01be335c0078d49081207bc018806b093a1cac2e787ef2226199a007c0290025001601a80130042009c00780050053084c3fe40058022004c0a68029008e037c00240298b6e00c402380df093236346c78d73212a19a418284711af5003e010801100a600dc0248029006a16dc013803f0062003c0a9829d00b23bbc0a281eb00ce1cac3f7911303ae3cb202cc049081207bc88387710e66019c0a28eea807f011c0088053029a00fc01a4053808e02e401a80e50026084c01f80830eb100de43580358026024401b8013002200840138001029a00ec0058053006a10246a4804701be363c04d802f02a6012c0ed8eef00af05144798066806b00840138011006e004c0008035029a00ec005805302a6012c6a28f1b005207bc02380df1b1a026c0968f0d1dd60514033872b0fde4bc488982ff1e3e3b5419c861280a7014c6a28e3b1e36011c01880df092618fc31e8d8d054a3c7c9568f0c80a700c402380df0926014c6d787b70e6a015c6c78d7303de10e202bc09b0355014e66b8d491a0233d431e82a51a9a4ab46a1404f8062013624e8046807720a401a40378076004a01ac00100420044047816d147605140898eaa804f004c10280908043004c0108bf1258e009c62e82050ff9009e023802118e206645f892c70b6e004465283cd184a004c01a8c8f006e32bc2d2866f004e30ec3fd866303b632540a68ca901be170c61a87550ed63ecc2b982290cd900de0108d11258d00d60108673258d009e0088ca5195e027401a90ed006d0086013845d004e00440a68bdf17ba011c14b861b004211bc056844f0261009e0238013184a00041368c4900a6076c0138011009e05346548b1718ba037c61a809b0c7a32b402682a519464ab43758495015901360268011220e1dc43a480bd018205ec22f92ad0b19014e0488012809f004c1368c490077084c04840279962221c2e74011808e0044021816c80231304008802706460f9c019c82d010d009e0088001002627440569101004e140424c853d08b202fc21f8171021a00cc0ce85e504262c6a019c53d08b210fc28e854b0232021a013c0330351004626085b500760c8c1f583e5004e010c226845108921e5401880131a3a4b1c20586c703ae0544041812b168e02140ed801100a2013c0a181bd19bd014670482531a01013e0798da3008e23f42d38e850d4a1aa42ac800a8023367c6e180111b6500ee027844d0075))) (q (q (ReplayFast.packedGroup 6 0x204013905b02be14f484b91bb00263ed40b68017000e015c03b8ee1003616041fe801f0ba6018427c8069034e03b400582cf065a007200fc3fd0dee17640e780ec803700140458085000e005c29e909702da3ed482d85210a36057c00a8a3b0b46020403f800d0b2613b48808ee10982006c4838485012e013a00dc60d01fa002400d86790026019c00f401b887a032c35380d2801702347884007800e002c007800d800a005413d8a3a8017005c0028007002a022c00480570016020403f920720b605b47da8a3b0a42146c2d58277055a01bc1db801b0b0a1734010800d0d5603b401e80768043028c026400b8a7a001c82d85210a36149c0b0805e800f0014045800700161f4401a810f0a9614f40b2813f0d160a12005c619000216c400380050116015c29e8017001601740b0801300330d441a6809e801714f406b860902ca116c0598042800f001c04882130065001e00280810002022c0048057089e16ac392874f0f2a0edc109874d06d60654379816102b6057c0b680790051001629e92170b2e0014003853d01521152002c53d0b6a0012003c53d000e014c00240078a7a485c29e80050a7a425c224806300b2002c01780170a7a3ed482d816d000e006c290851b02ba1d3c0488025007e01f402080470c521c9c0cb806c801700bc29e804b20b6165c84b8037017e11542fc85b500b21b1c01f800b008e008c02486e30ffd002e022807f0012057c2908d75002e01ec87e8019096603640f180310daa1a94010800a809714f4025843b1fae11542da80a88097012c10780a8809714f400240439fda01c2017c24f0006016c04e87fe80430e740174007802a23d42da801700ca015429e8e8d20b6481c290851b014e031c003804701b200fc00cc0190a6a1c9a003c0631f6a14f447a8f970026010c07e860d002e0024028804b009202243ff84c9007600340768e270cf2001c01080670d761f14273885c80cf00240038095004100ee01d801280cb14f40b68597011d015629e85a3055d013e27684cc809b35747a38cbb1c9637e46bb8e90807b04dc594401580d6013c01e806b00ae05b40828045098241948d185750aee1b24142807f03aa074c00a82df048900f6880806b00ce01140048065009a00f402b807300fe005c02a81d8809b01ac033805702da0414026876d021d0156039807f002e015451a4073843a000a008c10b00220292035c04502da010c039808700d63a3484b82450aee02a2035c44b0a7601aa054c16d014f010c260807080e716d403940a59bf235746cc8f4105ba32ea051c52702c2056c0cd409d80ea016a022c719036201142de80030982416c13d807100ae02fa01dc19b0075023665184091e1900ee199808d007502660ce874f010d025627586bb0f89024e36a86a5019502363cd832b0652399a039c44d01dd01be2e483b680770d0c009c099002500e629b803a8027024c04a809d002500de01c80370ab5008e21d808c802744044fd8115012a008c00980c90145004e08a80130126064400b89ae802727f41f8848700de004c5028625022a1c0c29e80a51406491c40f87bd08ce10dc045845480df27f41ea84c113fe028c0648013140a189408a8703090e13a41f88a030a6201cc04980a509fa491c40d881d103e3dc43dc87f7096e12e420688450cf203f42ed85e11c4e01bc4e04073890e004c50281150e06064403983c7135d004e00b811524b2004a052c11506e22a744d740a3812a045204cc0990a6e13f42ad808b002e440407389fa814314dc27e855b24b2005c0138158813b005c0c780f48133005c07a9101022a026429b84fd0ab6022c08f409b8a6e13f4041855a8133063c0494095a202005c0094093802e04448808012811f022c310855b08b2115401c8593008601c2046c1e308f5011e072804680af015c02340498092011a044c089008d022e24d8046810b12440234083892a011a040c0e1008d01fe163804680eb01d4023407b81b6011a00bc017008d01be928806e80db029c0364077822e1532039c52d019901c620083ea80d710041f34031886600c2033c41b0061019620e803080c70f7c018405987c600c202bc4990061014e1f0803080a3108c018404d883200c2025c4210061012603b803080830fdc018403f8a0200c201ec25b071a07ec1dd403b80623e240234037892e00c2012c025007a12cc12540358012238a010c0650316288c0c68140803f269c02a81d8803b3b7464884091dbd006e0e68010802f05b464c801b0186008400d816d19321ed464c89430036030c00b816c8037006c401815b02e614ec552800902da165c4a18f6902c6061c26a84df09c2007c01d801d08de024401b8035010e4ab411d8e3305ea4194352803f08561c7c1b04037803e00ec00e80911ed2138426a816d05e2084c359401d803e00ec0b6801d033a010413a8312803b007c01d82c7006e056c0b9816d1932250c00e8367002d00de0ad8aa51f6a006c7b484e1006e1bbc00f803b09be1354529816d0b2e32644a186a5020a00fc072842b1b7d00fe070808c803b05b47b484e1003e00ec64c8277034213543dd80990d66006c00f803b058e200c00e8c9903a20acc0ad8a5302e614ec55280091286176c025812f00920c6c09a8103007e0622024c0b50091012e02589c5062e01240df89e68097) (ReplayFast.packedGroup 3 0x40164027800200aa003c001000d00960008a8a8047000450e40218002059a00fc00102ad00760008a18803700045414019800204ba00ac0011441004e0008a1e802300044d9400f8002279a006c0010211002e0008a8880130c9c0504007864e06b2002d0970025000e193810a80030014045853d20b6425c00381650132000404087ff00ea000a000c013002e00640004007a0b6146c2908fb50a7a425c003800f00bd001e82d815f000a005451d853d212e46ec7da8017000e022c0048085004e020403f800d0036002c0878010803700240d1819f0dc600ec0498865112205fa005c005002a28ec2c985a309da)) (q (ReplayFast.packedGroup 2 0x18dc78a4001801a4404000802324b2005400c801106e2001404d834f0012007400780030176362a00cd10100022a740114001a202005c000400d801a440400c400d805600140158029002e007c0908f9301060084158800c8057005c09d80268053005c09d8039004d001629b8004800f0d9400380248003) (ReplayFast.packedGroup 1 0x1a005c000800b031a000488080128003000409d8003002e009a001c00d000a0d3c00092591f26005c003808300060634012801b0c4a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28683 : (runProg 6 (evenMask 217) (s28683,get4 s28683 0) p28683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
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
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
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
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h38 h56 h70 h78 h87 h90 h92 h94 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s28683 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3847,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1008,Z5007,Z1008,Z1008⟩,⟨Z1837,(R Z6316 u94 94),Z1837,Z1837⟩,⟨(R u113 Z2718 113),Z7483,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z179,(R Z4246 u126 126),Z179,Z179⟩,⟨(R (R Z1145 u70 70) u94 94),Z5280,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z2048,(R Z6819 u92 92),Z2048,Z2048⟩,⟨(R u124 Z2975 124),(R Z7601 u94 94),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4652,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1365,Z5464,Z1365,Z1365⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z6950 u70 70) u94 94),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u56 Z3272 56),(R Z7747 u92 92),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨Z767,(R Z4859 u8 8),Z767,Z767⟩,⟨Z1590,(R Z5707 u126 126),Z1590,Z1590⟩,⟨(R u113 Z2512 113),Z7114,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1040 u92 92),(R Z5035 u38 38),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1878,(R Z6719 u70 70),Z1878,Z1878⟩,⟨(R (R Z2786 u120 120) u126 126),Z7507,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u1 Z213 1),Z4332,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1163,Z5320,Z1163,Z1163⟩,⟨Z2097,(R Z6847 u92 92),Z2097,Z2097⟩,⟨(R u124 Z3079 124),(R Z7644 u92 92),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4741 u8 8),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1435 u26 26) u60 60),Z5493,(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨(R u109 Z2324 109),(R Z6967 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3322,(R Z7781 u94 94),Z3322,Z3322⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4896 u8 8) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1622 u87 87),(R Z5761 u38 38),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u49 Z2528 49),(R Z7217 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4044 u8 8) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1091 u87 87),Z5211,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1930 109),Z6779,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u56 Z2843 56),(R Z7535 u94 94),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4400 u87 87),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u56 Z1219 56),Z5368,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2204,Z6869,Z2204,Z2204⟩,⟨(R u109 Z3145 109),Z7666,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4777 u8 8),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1510,(R (R Z5549 u87 87) u126 126),Z1510,Z1510⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7000 u70 70) u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3380,Z7811,Z3380,Z3380⟩⟩,⟨⟨Z953,Z4941,Z953,Z953⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),Z5810,(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2576 49),(R Z7413 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3708⟩⟩,⟨⟨⟨Z139,(R Z4116 u126 126),Z139,Z139⟩,⟨Z1108,Z5247,Z1108,Z1108⟩,⟨Z2003,Z6800,Z2003,Z2003⟩,⟨(R u56 Z2859 56),(R Z7579 u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z398,(R Z4560 u38 38),Z398,Z398⟩,⟨(R u90 Z1283 90),(R Z5421 u87 87),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2240 107),(R Z6932 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3234,Z7708,Z3234,Z3234⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4805 u8 8) u38 38),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1574,Z5653,Z1574,Z1574⟩,⟨(R Z2486 u80 80),(R Z7023 u70 70),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3489⟩,⟨⟨Z992,(R Z4968 u87 87),Z992,Z992⟩,⟨Z1769,Z6005,Z1769,Z1769⟩,⟨(R u56 Z2647 56),(R Z7449 u92 92),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1019,(R Z5013 u38 38),Z1019,Z1019⟩,⟨Z1853,(R Z6416 u94 94),Z1853,Z1853⟩,⟨(R u113 Z2726 113),(R Z7492 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z185,Z4256,Z185,Z185⟩,⟨Z1150,(R (R Z5290 u38 38) u126 126),Z1150,Z1150⟩,⟨(R u56 Z2057 56),Z6825,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2999,Z7605,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z486 78),Z4676,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1403,Z5468,Z1403,Z1403⟩,⟨(R u45 Z2306 45),(R Z6954 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u56 Z3279 56),(R Z7765 u92 92),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4863 u8 8),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1601,Z5718,Z1601,Z1601⟩,⟨(R u113 Z2516 113),(R Z7134 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3976 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1051,(R Z5056 u126 126),Z1051,Z1051⟩,⟨Z1882,(R Z6724 u70 70),Z1882,Z1882⟩,⟨(R u56 Z2797 56),Z7519,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u65 Z239 65),Z4346,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1167,Z5326,Z1167,Z1167⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6851 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 Z3092 124),(R Z7650 u92 92),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4745 u8 8),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1467,(R Z5508 u126 126),Z1467,Z1467⟩,⟨(R u109 Z2328 109),(R (R Z6973 u70 70) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3341,(R Z7786 u94 94),Z3341,Z3341⟩⟩,⟨⟨(R Z905 u26 26),Z4922,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1626,(R Z5767 u38 38),Z1626,Z1626⟩,⟨(R u49 Z2532 49),(R Z7261 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4064,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1096,Z5215,Z1096,Z1096⟩,⟨Z1975,(R Z6784 u94 94),Z1975,Z1975⟩,⟨(R u56 Z2847 56),Z7543,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z333,Z4474,Z333,Z333⟩,⟨Z1241,Z5375,Z1241,Z1241⟩,⟨(R u43 Z2214 43),Z6873,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3153 u126 126),Z7675,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z589,(R Z4783 u8 8),Z589,Z589⟩,⟨(R Z1516 u94 94),(R (R Z5560 u38 38) u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7004 u70 70) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3388,Z7829,Z3388,Z3388⟩⟩,⟨⟨Z960,(R Z4950 u126 126),Z960,Z960⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R Z5826 u38 38) u126 126),(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2602 113),Z7418,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3719⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4196,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1112,Z5257,Z1112,Z1112⟩,⟨Z2018,Z6805,Z2018,Z2018⟩,⟨(R u56 Z2865 56),(R (R Z7588 u92 92) u94 94),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R Z4582 u126 126),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1306,(R Z5430 u87 87),Z1306,Z1306⟩,⟨(R u43 Z2244 43),(R (R Z6936 u70 70) u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3244,(R (R Z7733 u92 92) u94 94),Z3244,Z3244⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4815 u8 8) u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1578,(R Z5664 u38 38),Z1578,Z1578⟩,⟨(R u49 Z2494 49),(R Z7031 u70 70),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3498⟩,⟨⟨Z996,(R Z4973 u87 87),Z996,Z996⟩,⟨Z1780,(R Z6042 u70 70),Z1780,Z1780⟩,⟨(R u124 Z2668 124),(R Z7455 u94 94),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1027,(R Z5019 u126 126),Z1027,Z1027⟩,⟨Z1866,(R Z6586 u94 94),Z1866,Z1866⟩,⟨(R Z2759 u38 38),Z7497,(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨Z190,Z4294,Z190,Z190⟩,⟨Z1154,Z5306,Z1154,Z1154⟩,⟨Z2079,Z6831,Z2079,Z2079⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7611,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u78 Z496 78),Z4708,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1410 u92 92),Z5474,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2314 109),(R Z6959 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3297 124),(R Z7771 u94 94),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4871 u8 8),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1608,(R Z5731 u38 38),Z1608,Z1608⟩,⟨(R u113 Z2520 113),(R Z7141 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3992 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1067,Z5197,Z1067,Z1067⟩,⟨Z1887,(R Z6730 u70 70),Z1887,Z1887⟩,⟨(R Z2834 u120 120),(R Z7527 u92 92),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4362 u126 126),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1174,(R Z5333 u87 87),Z1174,Z1174⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6855 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 (R Z3101 u92 92) 124),(R Z7654 u94 94),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4768 u8 8),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1475,(R Z5527 u87 87),Z1475,Z1475⟩,⟨(R u45 Z2335 45),(R Z6981 u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3355,(R Z7791 u94 94),Z3355,Z3355⟩⟩,⟨⟨(R u90 Z920 90),Z4928,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1636,(R Z5777 u126 126),Z1636,Z1636⟩,⟨(R u113 Z2552 113),(R Z7401 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4080,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1100,Z5221,Z1100,Z1100⟩,⟨Z1986,Z6789,Z1986,Z1986⟩,⟨(R u56 Z2851 56),Z7561,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R Z347 u87 87),Z4496,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R Z1251 u87 87) u120 120),Z5381,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u107 Z2228 107),(R Z6886 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3174,Z7684,Z3174,Z3174⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4792 u8 8),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1528,(R Z5566 u87 87),Z1528,Z1528⟩,⟨(R u16 Z2455 16),(R (R Z7008 u70 70) u94 94),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3418,Z7839,Z3418,Z3418⟩⟩,⟨⟨(R Z983 u87 87),Z4956,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5837 u38 38) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2613 113),(R Z7424 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3756⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4212,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1117,Z5267,Z1117,Z1117⟩,⟨Z2026,(R Z6809 u94 94),Z2026,Z2026⟩,⟨(R u113 Z2928 113),(R Z7592 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4604,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1353 90),(R Z5446 u38 38),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2251 43),(R Z6940 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3260,(R (R Z7737 u92 92) u94 94),Z3260,Z3260⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R Z4824 u8 8) u87 87) u126 126),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1582,(R Z5670 u126 126),Z1582,Z1582⟩,⟨(R u49 Z2502 49),(R Z7085 u92 92),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3505⟩,⟨⟨Z1000,Z4992,Z1000,Z1000⟩,⟨(R u43 Z1789 43),(R Z6056 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2681,(R Z7460 u94 94),Z2681,Z2681⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1036 u92 92),(R Z5029 u38 38),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1874,(R Z6600 u94 94),Z1874,Z1874⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7502 u92 92),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z194,Z4324,Z194,Z194⟩,⟨Z1158,Z5316,Z1158,Z1158⟩,⟨Z2088,(R Z6842 u92 92),Z2088,Z2088⟩,⟨(R u107 Z3041 107),Z7629,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4736 u8 8),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1419,(R Z5483 u38 38),Z1419,Z1419⟩,⟨(R u109 Z2320 109),(R Z6963 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3317,(R Z7776 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4881 u8 8) u38 38) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1617,(R Z5752 u126 126),Z1617,Z1617⟩,⟨(R u49 Z2524 49),Z7151,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4012 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1078,(R Z5206 u126 126),Z1078,Z1078⟩,⟨(R u45 Z1904 45),Z6751,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z7531 u94 94),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z300,(R Z4376 u87 87),Z300,Z300⟩,⟨Z1206,Z5353,Z1206,Z1206⟩,⟨Z2177,Z6860,Z2177,Z2177⟩,⟨(R u45 Z3108 45),(R Z7659 u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z559,(R Z4773 u8 8),Z559,Z559⟩,⟨Z1503,(R Z5541 u87 87),Z1503,Z1503⟩,⟨(R u109 Z2360 109),(R (R Z6994 u70 70) u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3373,(R Z7796 u94 94),Z3373,Z3373⟩⟩,⟨⟨(R u90 Z927 90),Z4932,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u16 Z1642 16),(R Z5789 u38 38),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2556 113),Z7407,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4096,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1104,(R (R Z5227 u38 38) u87 87),Z1104,Z1104⟩,⟨(R Z1993 u70 70),Z6795,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u56 Z2855 56),(R Z7569 u94 94),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R Z352 u87 87),Z4528,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1275 u26 26),(R Z5410 u126 126),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u107 Z2235 107),(R Z6897 u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3181,(R Z7701 u94 94),Z3181,Z3181⟩⟩,⟨⟨(R u45 Z634 45),(R Z4801 u8 8),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z5576 u87 87),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨Z2482,(R Z7012 u70 70),Z2482,Z2482⟩,Z3464⟩,⟨⟨(R Z988 u87 87),Z4960,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1754 u38 38),Z5856,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2626,Z7433,Z2626,Z2626⟩,Z3761⟩⟩,⟨⟨⟨Z175,(R Z4224 u38 38),Z175,Z175⟩,⟨Z1128,Z5272,Z1128,Z1128⟩,⟨Z2043,Z6813,Z2043,Z2043⟩,⟨Z2946,(R Z7597 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z449 65),(R Z4628 u38 38),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(R Z5456 u38 38),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u107 Z2272 107),(R Z6945 u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3264,(R Z7743 u92 92),Z3264,Z3264⟩⟩,⟨⟨Z724,(R Z4844 u8 8),Z724,Z724⟩,⟨Z1586,(R (R Z5685 u38 38) u126 126),Z1586,Z1586⟩,⟨(R u113 Z2508 113),Z7094,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3521⟩,⟨⟨Z1004,Z5002,Z1004,Z1004⟩,⟨(R u107 Z1827 107),(R Z6088 u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2708 113),Z7467,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3848,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1009,(R Z5010 u126 126),Z1009,Z1009⟩,⟨Z1840,Z6334,Z1840,Z1840⟩,⟨(R u113 Z2719 113),Z7485,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z180,(R Z4248 u126 126),Z180,Z180⟩,⟨(R (R Z1146 u70 70) u94 94),(R Z5285 u38 38),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2049,(R Z6820 u94 94),Z2049,Z2049⟩,⟨(R u124 (R u90 Z2976 90) 124),(R Z7602 u94 94),(R u124 (R u90 Z2976 90) 124),(R u124 (R u90 Z2976 90) 124)⟩⟩,⟨⟨(R Z483 u26 26),Z4656,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1385,(R Z5465 u38 38),Z1385,Z1385⟩,⟨(R u107 Z2277 107),(R Z6951 u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u56 Z3273 56),(R Z7758 u92 92),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4860 u8 8) u38 38),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1591,(R Z5709 u38 38),Z1591,Z1591⟩,⟨(R u113 Z2513 113),Z7115,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1041 u92 92),Z5042,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1879,(R (R Z6721 u70 70) u92 92),Z1879,Z1879⟩,⟨Z2787,Z7508,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z231 65),(R Z4338 u38 38),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1164,Z5321,Z1164,Z1164⟩,⟨(R Z2099 u120 120),(R Z6848 u94 94),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u124 Z3083 124),(R Z7647 u92 92),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4742 u8 8),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1437 u26 26) u60 60),Z5494,(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨(R u109 Z2325 109),(R Z6968 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3324,(R Z7782 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4897 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1623 u87 87),(R Z5762 u38 38),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2529 49),(R Z7218 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3599⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4048 u8 8),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1093,Z5212,Z1093,Z1093⟩,⟨(R u109 Z1931 109),Z6780,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2844 56),(R Z7536 u94 94),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z328,(R Z4402 u87 87),Z328,Z328⟩,⟨(R Z1222 u8 8),Z5372,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2206,Z6870,Z2206,Z2206⟩,⟨(R u109 Z3147 109),Z7669,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z579,(R Z4778 u8 8),Z579,Z579⟩,⟨(R Z1513 u94 94),(R Z5550 u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7001 u70 70) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3382,Z7812,Z3382,Z3382⟩⟩,⟨⟨Z957,Z4942,Z957,Z957⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(R Z5817 u38 38),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2579 49),(R Z7414 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3712⟩⟩,⟨⟨⟨Z141,Z4120,Z141,Z141⟩,⟨Z1109,Z5248,Z1109,Z1109⟩,⟨Z2006,Z6801,Z2006,Z2006⟩,⟨(R u56 Z2860 56),Z7584,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z4564,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R u90 Z1284 90),(R (R Z5423 u38 38) u87 87),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2241 107),(R Z6933 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3235,Z7709,Z3235,Z3235⟩⟩,⟨⟨(R u109 Z657 109),(R Z4806 u8 8),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1575,Z5657,Z1575,Z1575⟩,⟨(R u49 Z2490 49),(R Z7026 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3491⟩,⟨⟨Z993,(R Z4969 u87 87),Z993,Z993⟩,⟨Z1770,Z6006,Z1770,Z1770⟩,⟨(R Z2652 u60 60),(R Z7452 u92 92),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1021,Z5014,Z1021,Z1021⟩,⟨Z1856,(R Z6458 u94 94),Z1856,Z1856⟩,⟨Z2731,Z7494,Z2731,Z2731⟩⟩,⟨⟨Z186,Z4270,Z186,Z186⟩,⟨Z1151,(R Z5291 u38 38),Z1151,Z1151⟩,⟨(R u56 Z2066 56),Z6827,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u43 Z3011 43),Z7607,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4688 u126 126),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1407 u92 92),(R Z5471 u126 126),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2309 45),(R Z6955 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3280,(R Z7768 u92 92),Z3280,Z3280⟩⟩,⟨⟨Z776,(R (R Z4866 u8 8) u126 126),Z776,Z776⟩,⟨Z1602,Z5720,Z1602,Z1602⟩,⟨(R u113 Z2517 113),(R Z7137 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3982 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1063,Z5193,Z1063,Z1063⟩,⟨Z1884,(R Z6725 u70 70),Z1884,Z1884⟩,⟨Z2807,(R (R Z7522 u92 92) u94 94),Z2807,Z2807⟩⟩,⟨⟨(R Z244 u70 70),Z4348,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1168,(R Z5328 u87 87),Z1168,Z1168⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6852 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 Z3095 124),(R Z7651 u92 92),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4746 u8 8),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1468,(R Z5521 u87 87),Z1468,Z1468⟩,⟨Z2329,(R Z6977 u70 70),Z2329,Z2329⟩,⟨Z3351,(R Z7787 u94 94),Z3351,Z3351⟩⟩,⟨⟨Z906,(R Z4923 u87 87),Z906,Z906⟩,⟨(R u16 Z1628 16),Z5769,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2549 113),(R Z7264 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4068 u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1097,Z5216,Z1097,Z1097⟩,⟨Z1980,Z6785,Z1980,Z1980⟩,⟨(R u56 Z2848 56),Z7545,(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨Z335,(R Z4484 u38 38),Z335,Z335⟩,⟨Z1244,Z5376,Z1244,Z1244⟩,⟨(R u43 Z2222 43),Z6874,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3165,Z7678,Z3165,Z3165⟩⟩,⟨⟨Z593,(R Z4784 u8 8),Z593,Z593⟩,⟨(R Z1517 u94 94),(R (R Z5561 u38 38) u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7005 u70 70) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3412,Z7833,Z3412,Z3412⟩⟩,⟨⟨Z970,(R Z4952 u87 87),Z970,Z970⟩,⟨Z1678,(R Z5827 u38 38),Z1678,Z1678⟩,⟨(R u113 Z2603 113),Z7419,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3722⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4200 u87 87),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1113,Z5258,Z1113,Z1113⟩,⟨Z2020,Z6806,Z2020,Z2020⟩,⟨(R u56 Z2866 56),(R Z7589 u92 92),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R Z4584 u126 126),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨(R u90 Z1341 90),Z5443,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2246 43),(R (R Z6937 u70 70) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3246,(R (R Z7734 u92 92) u94 94),Z3246,Z3246⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4816 u8 8) u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1579,Z5665,Z1579,Z1579⟩,⟨(R u49 Z2495 49),(R Z7033 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3500⟩,⟨⟨Z997,(R Z4974 u87 87),Z997,Z997⟩,⟨Z1781,(R Z6044 u70 70),Z1781,Z1781⟩,⟨(R u124 Z2669 124),(R Z7456 u94 94),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1028,(R Z5021 u38 38),Z1028,Z1028⟩,⟨Z1869,(R Z6588 u94 94),Z1869,Z1869⟩,⟨Z2770,Z7498,Z2770,Z2770⟩⟩,⟨⟨Z191,(R Z4306 u126 126),Z191,Z191⟩,⟨Z1155,(R Z5312 u126 126),Z1155,Z1155⟩,⟨Z2082,Z6833,Z2082,Z2082⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7619,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4732 u126 126),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R Z1411 u92 92),Z5476,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2315 109),(R Z6960 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3300,(R Z7772 u94 94),Z3300,Z3300⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4876 u8 8) u38 38),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1610,Z5733,Z1610,Z1610⟩,⟨(R u113 Z2521 113),(R Z7142 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3996 u8 8) u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1068,Z5198,Z1068,Z1068⟩,⟨Z1888,(R Z6738 u92 92),Z1888,Z1888⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z7528 u92 92),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),(R Z4364 u126 126),(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨Z1201,(R Z5335 u87 87),Z1201,Z1201⟩,⟨Z2155,Z6857,Z2155,Z2155⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z7655 u94 94),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4769 u8 8),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1477,(R Z5532 u87 87),Z1477,Z1477⟩,⟨(R u109 Z2356 109),(R (R Z6983 u70 70) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3357,(R Z7792 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u90 Z923 90),(R Z4929 u38 38),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u16 Z1637 16),(R Z5781 u126 126),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2553 113),(R Z7402 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4084,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1101,(R Z5223 u87 87),Z1101,Z1101⟩,⟨Z1990,Z6792,Z1990,Z1990⟩,⟨(R u56 Z2852 56),Z7563,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z349 u87 87),Z4516,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z5391 u38 38),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u107 Z2229 107),(R Z6887 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3176,Z7686,Z3176,Z3176⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4794 u8 8),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1534,(R Z5567 u87 87),Z1534,Z1534⟩,⟨Z2456,(R Z7009 u70 70),Z2456,Z2456⟩,⟨Z3434,Z7843,Z3434,Z3434⟩⟩,⟨⟨(R Z984 u87 87),Z4957,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5842,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2614 113),(R Z7425 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3758⟩⟩,⟨⟨⟨Z172,Z4214,Z172,Z172⟩,⟨Z1121,Z5268,Z1121,Z1121⟩,⟨Z2029,Z6810,Z2029,Z2029⟩,⟨(R u113 Z2934 113),(R Z7593 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4616 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),Z5447,(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R u107 Z2269 107),(R Z6941 u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3261,(R (R Z7738 u92 92) u94 94),Z3261,Z3261⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R Z4825 u8 8) u87 87),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨Z1583,Z5671,Z1583,Z1583⟩,⟨(R u49 Z2505 49),(R Z7086 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3506⟩,⟨⟨Z1001,(R Z4994 u38 38),Z1001,Z1001⟩,⟨(R u107 Z1815 107),(R (R Z6066 u70 70) u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2688 49),Z7463,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3882,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1037 u92 92),(R Z5030 u38 38),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1875,(R Z6716 u70 70),Z1875,Z1875⟩,⟨(R Z2783 u120 120),(R Z7503 u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4326,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1159,Z5317,Z1159,Z1159⟩,⟨Z2090,(R Z6843 u92 92),Z2090,Z2090⟩,⟨(R u107 Z3042 107),(R Z7634 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z4737 u8 8) u87 87),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1421,(R (R Z5486 u38 38) u126 126),Z1421,Z1421⟩,⟨(R u109 Z2321 109),(R Z6964 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3318,(R Z7777 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4882 u8 8) u38 38),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1619 u87 87),(R Z5753 u38 38),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2525 49),Z7167,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4020 u8 8) u38 38),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,Z5207,Z1088,Z1088⟩,⟨(R u109 Z1918 109),(R Z6755 u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2839 u87 87),(R Z7532 u94 94),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z320,(R Z4380 u87 87),Z320,Z320⟩,⟨(R u56 Z1208 56),(R Z5355 u38 38),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2178,Z6862,Z2178,Z2178⟩,⟨(R u45 Z3115 45),Z7662,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z565,(R Z4774 u8 8),Z565,Z565⟩,⟨Z1506,(R (R Z5543 u38 38) u87 87),Z1506,Z1506⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z6995 u70 70) u92 92),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3375,Z7804,Z3375,Z3375⟩⟩,⟨⟨Z932,(R Z4935 u126 126),Z932,Z932⟩,⟨Z1643,(R Z5790 u38 38),Z1643,Z1643⟩,⟨(R u113 Z2557 113),Z7410,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4100,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1105,(R Z5228 u87 87),Z1105,Z1105⟩,⟨(R Z1994 u70 70),(R Z6796 u92 92),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u56 Z2856 56),Z7573,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z385,Z4536,Z385,Z385⟩,⟨(R Z1276 u26 26),Z5411,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u107 Z2236 107),(R Z6898 u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3182,(R Z7704 u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4802 u8 8),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1545 u14 14) u26 26),(R (R Z5579 u87 87) u126 126),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R Z2483 u80 80),(R Z7013 u70 70),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3465⟩,⟨⟨Z989,Z4961,Z989,Z989⟩,⟨Z1755,(R Z5868 u126 126),Z1755,Z1755⟩,⟨Z2628,(R Z7435 u94 94),Z2628,Z2628⟩,Z3762⟩⟩,⟨⟨⟨Z176,Z4228,Z176,Z176⟩,⟨Z1134,(R Z5275 u126 126),Z1134,Z1134⟩,⟨Z2044,Z6814,Z2044,Z2044⟩,⟨(R (R Z2968 u26 26) u60 60),(R Z7598 u94 94),(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨Z455,(R Z4632 u38 38),Z455,Z455⟩,⟨Z1360,Z5457,Z1360,Z1360⟩,⟨(R u107 Z2273 107),(R Z6946 u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u56 Z3266 56),(R Z7744 u92 92),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4849 u8 8),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1587,(R Z5696 u126 126),Z1587,Z1587⟩,⟨(R u113 Z2509 113),(R Z7098 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3524⟩,⟨⟨Z1005,(R Z5004 u38 38),Z1005,Z1005⟩,⟨(R u107 Z1828 107),Z6302,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2712 113),Z7475,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3854,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1016,Z5011,Z1016,Z1016⟩,⟨Z1849,Z6336,Z1849,Z1849⟩,⟨(R u113 Z2720 113),Z7489,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z183,Z4252,Z183,Z183⟩,⟨(R (R Z1147 u70 70) u94 94),(R Z5286 u38 38),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z2054,Z6823,Z2054,Z2054⟩,⟨(R u124 (R u90 Z2987 90) 124),(R Z7603 u94 94),(R u124 (R u90 Z2987 90) 124),(R u124 (R u90 Z2987 90) 124)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4668 u126 126),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1386,Z5466,Z1386,Z1386⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6952 u70 70),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3274,(R Z7759 u92 92),Z3274,Z3274⟩⟩,⟨⟨(R Z773 u80 80),(R Z4861 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1592,Z5712,Z1592,Z1592⟩,⟨(R u113 Z2514 113),Z7125,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3954,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1042,(R Z5049 u126 126),Z1042,Z1042⟩,⟨Z1880,(R (R Z6722 u70 70) u94 94),Z1880,Z1880⟩,⟨(R u56 Z2795 56),Z7509,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4340 u38 38),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1165,Z5322,Z1165,Z1165⟩,⟨(R Z2100 u120 120),(R Z6849 u94 94),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u124 Z3089 124),(R Z7648 u92 92),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4743 u8 8) u38 38),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1439 u26 26) u60 60),(R Z5501 u126 126),(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨(R u109 Z2326 109),(R Z6970 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3326,(R Z7783 u94 94),Z3326,Z3326⟩⟩,⟨⟨Z883,(R (R Z4903 u8 8) u126 126),Z883,Z883⟩,⟨(R Z1624 u87 87),(R Z5763 u38 38),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u49 Z2530 49),(R (R Z7248 u92 92) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4056,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1094 u87 87),Z5213,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1970,Z6781,Z1970,Z1970⟩,⟨(R u56 Z2845 56),(R Z7538 u94 94),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z330,(R Z4404 u87 87),Z330,Z330⟩,⟨Z1238,Z5373,Z1238,Z1238⟩,⟨(R u43 Z2212 43),Z6871,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3150 109),Z7673,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4779 u8 8),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1514 u94 94),(R Z5554 u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7002 u70 70) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3384,Z7815,Z3384,Z3384⟩⟩,⟨⟨Z958,(R Z4944 u38 38),Z958,Z958⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z5818 u38 38),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u49 Z2588 49),Z7415,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3713⟩⟩,⟨⟨⟨Z161,Z4190,Z161,Z161⟩,⟨Z1110,(R Z5250 u38 38),Z1110,Z1110⟩,⟨Z2009,Z6802,Z2009,Z2009⟩,⟨(R u56 Z2861 56),Z7585,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4570,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u90 Z1287 90),(R Z5424 u87 87),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2242,(R Z6934 u70 70),Z2242,Z2242⟩,⟨Z3236,Z7711,Z3236,Z3236⟩⟩,⟨⟨(R u109 Z659 109),(R Z4808 u8 8),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1576,Z5658,Z1576,Z1576⟩,⟨(R u49 Z2491 49),(R Z7027 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3495⟩,⟨⟨Z994,(R Z4970 u87 87),Z994,Z994⟩,⟨Z1778,Z6007,Z1778,Z1778⟩,⟨(R u124 Z2662 124),(R Z7453 u94 94),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1022,Z5015,Z1022,Z1022⟩,⟨Z1858,(R Z6460 u94 94),Z1858,Z1858⟩,⟨Z2734,Z7495,Z2734,Z2734⟩⟩,⟨⟨Z188,Z4274,Z188,Z188⟩,⟨Z1152,Z5298,Z1152,Z1152⟩,⟨Z2076,Z6828,Z2076,Z2076⟩,⟨(R u43 Z3018 43),Z7608,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4702 u126 126),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R Z1408 u92 92),Z5472,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2312 45),(R Z6956 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u56 Z3284 56),(R Z7769 u94 94),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4867 u8 8),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1604,(R Z5726 u38 38),Z1604,Z1604⟩,⟨(R u113 Z2518 113),(R Z7138 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3984 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1064,(R Z5194 u87 87),Z1064,Z1064⟩,⟨Z1885,(R Z6726 u70 70),Z1885,Z1885⟩,⟨Z2827,(R Z7523 u92 92),Z2827,Z2827⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4350,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1170,(R Z5329 u87 87),Z1170,Z1170⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6853 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z3099 124),(R Z7652 u94 94),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4749 u8 8) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1471,(R Z5522 u87 87),Z1471,Z1471⟩,⟨(R u45 Z2330 45),(R Z6978 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3352,(R Z7788 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R Z907 u26 26),Z4925,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u16 Z1631 16),Z5773,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2550 113),Z7398,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4074,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1098,Z5217,Z1098,Z1098⟩,⟨Z1981,Z6786,Z1981,Z1981⟩,⟨(R u56 Z2849 56),Z7557,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨Z341,Z4488,Z341,Z341⟩,⟨(R (R Z1249 u87 87) u120 120),Z5377,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u43 Z2224 43),Z6877,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3169,Z7679,Z3169,Z3169⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4787 u8 8),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1521,(R (R (R Z5564 u38 38) u87 87) u126 126),Z1521,Z1521⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7006 u70 70) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3413,Z7834,Z3413,Z3413⟩⟩,⟨⟨Z971,Z4954,Z971,Z971⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5830 u38 38) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2604 113),Z7420,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3733⟩⟩,⟨⟨⟨Z165,Z4206,Z165,Z165⟩,⟨Z1114,(R Z5260 u38 38),Z1114,Z1114⟩,⟨Z2021,Z6807,Z2021,Z2021⟩,⟨Z2893,(R Z7590 u92 92),Z2893,Z2893⟩⟩,⟨⟨Z406,(R Z4592 u38 38),Z406,Z406⟩,⟨(R u90 Z1342 90),Z5444,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2247 43),(R Z6938 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3252,(R (R Z7735 u92 92) u94 94),Z3252,Z3252⟩⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R (R Z4818 u8 8) u38 38) u87 87),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨Z1580,Z5666,Z1580,Z1580⟩,⟨(R u49 Z2496 49),(R Z7073 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3501⟩,⟨⟨Z998,(R Z4978 u87 87),Z998,Z998⟩,⟨Z1782,(R Z6052 u70 70),Z1782,Z1782⟩,⟨(R u124 Z2674 124),(R Z7457 u94 94),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1031,Z5024,Z1031,Z1031⟩,⟨Z1870,(R Z6592 u94 94),Z1870,Z1870⟩,⟨Z2779,Z7500,Z2779,Z2779⟩⟩,⟨⟨Z192,(R Z4314 u87 87),Z192,Z192⟩,⟨Z1156,(R Z5313 u87 87),Z1156,Z1156⟩,⟨Z2084,(R (R Z6839 u92 92) u94 94),Z2084,Z2084⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7622,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4734 u8 8),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1412,(R Z5481 u38 38),Z1412,Z1412⟩,⟨(R u109 Z2316 109),(R (R Z6961 u70 70) u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3309 124),(R Z7773 u94 94),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4877 u8 8) u38 38),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1611,(R Z5745 u126 126),Z1611,Z1611⟩,⟨Z2522,(R Z7144 u94 94),Z2522,Z2522⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4004 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,(R Z5200 u38 38),Z1076,Z1076⟩,⟨Z1889,(R Z6739 u94 94),Z1889,Z1889⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7529 u92 92),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z4366,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1202,(R (R Z5338 u87 87) u126 126),Z1202,Z1202⟩,⟨Z2175,Z6858,Z2175,Z2175⟩,⟨(R u124 (R Z3103 u92 92) 124),(R Z7656 u94 94),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4770 u8 8) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1490,(R (R Z5534 u38 38) u87 87),Z1490,Z1490⟩,⟨(R u109 Z2357 109),(R (R (R Z6992 u70 70) u92 92) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3359,(R Z7793 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u90 Z924 90),Z4930,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u16 Z1639 16),Z5782,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2554 113),Z7403,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4088,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1102,(R Z5224 u87 87),Z1102,Z1102⟩,⟨(R Z1991 u70 70),Z6793,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u56 Z2853 56),Z7565,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z350 u87 87),Z4520,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1253 u120 120),(R Z5392 u38 38),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u107 Z2230 107),(R Z6889 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3177,(R Z7698 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4798 u8 8),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R Z5570 u87 87) u126 126),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨Z2475,(R Z7010 u70 70),Z2475,Z2475⟩,⟨Z3460,Z7845,Z3460,Z3460⟩⟩,⟨⟨(R Z985 u87 87),(R Z4958 u38 38),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1731,Z5846,Z1731,Z1731⟩,⟨(R u113 Z2616 113),Z7429,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3759⟩⟩,⟨⟨⟨Z173,Z4216,Z173,Z173⟩,⟨Z1122,(R Z5269 u38 38),Z1122,Z1122⟩,⟨Z2032,Z6811,Z2032,Z2032⟩,⟨(R u113 Z2937 113),(R Z7594 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4624 u38 38),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),Z5449,(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u107 Z2270 107),(R Z6942 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3262,(R (R Z7739 u92 92) u94 94),Z3262,Z3262⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R Z4839 u8 8),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1584,(R Z5681 u38 38),Z1584,Z1584⟩,⟨(R u113 Z2506 113),Z7091,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3517⟩,⟨⟨Z1002,Z4997,Z1002,Z1002⟩,⟨(R u107 Z1818 107),(R (R Z6068 u70 70) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2694 49),Z7464,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3883,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1038,(R Z5031 u38 38),Z1038,Z1038⟩,⟨Z1876,(R Z6717 u70 70),Z1876,Z1876⟩,⟨(R (R Z2784 u120 120) u126 126),Z7505,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u1 Z200 1),Z4328,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1160,Z5318,Z1160,Z1160⟩,⟨Z2093,(R Z6844 u92 92),Z2093,Z2093⟩,⟨(R u107 Z3044 107),Z7640,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4739 u8 8),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1430,(R Z5487 u38 38),Z1430,Z1430⟩,⟨(R u109 Z2322 109),(R Z6965 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3319,(R Z7778 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4884 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1620 u87 87),Z5754,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u49 Z2526 49),Z7189,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4030 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1089 u87 87),(R Z5208 u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u109 Z1924 109),Z6758,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u56 Z2841 56),(R Z7533 u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4390 u38 38) u87 87),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u56 Z1210 56),Z5358,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2201,Z6863,Z2201,Z2201⟩,⟨(R u45 Z3121 45),Z7663,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4775 u8 8),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1507,(R Z5544 u87 87),Z1507,Z1507⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z6996 u70 70) u92 92),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3376,Z7808,Z3376,Z3376⟩⟩,⟨⟨Z936,Z4937,Z936,Z936⟩,⟨Z1647,(R Z5791 u38 38),Z1647,Z1647⟩,⟨(R u113 Z2558 113),Z7411,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4102,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1106,(R Z5230 u87 87),Z1106,Z1106⟩,⟨(R Z1995 u70 70),(R Z6797 u94 94),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u56 Z2857 56),Z7574,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z386,(R Z4548 u126 126),Z386,Z386⟩,⟨(R Z1278 u26 26),(R Z5417 u126 126),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2238 107),(R (R Z6907 u70 70) u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3211,Z7705,Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4803 u8 8),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1572,(R Z5580 u87 87),Z1572,Z1572⟩,⟨(R Z2484 u80 80),(R Z7015 u70 70),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3467⟩,⟨⟨Z990,(R Z4964 u126 126),Z990,Z990⟩,⟨(R Z1756 u38 38),(R Z5994 u94 94),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u56 Z2634 56),(R (R Z7444 u92 92) u94 94),(R u56 Z2634 56),(R u56 Z2634 56)⟩,Z3763⟩⟩,⟨⟨⟨Z177,Z4232,Z177,Z177⟩,⟨(R (R Z1142 u70 70) u94 94),Z5276,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2046,Z6816,Z2046,Z2046⟩,⟨(R (R Z2970 u26 26) u60 60),(R Z7599 u94 94),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨Z459,(R (R Z4644 u38 38) u126 126),Z459,Z459⟩,⟨Z1361,Z5459,Z1361,Z1361⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6947 u70 70),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3267,(R Z7745 u92 92),Z3267,Z3267⟩⟩,⟨⟨Z750,(R (R Z4851 u8 8) u38 38),Z750,Z750⟩,⟨Z1588,(R Z5700 u126 126),Z1588,Z1588⟩,⟨(R u113 Z2510 113),Z7104,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3528⟩,⟨⟨Z1006,Z5005,Z1006,Z1006⟩,⟨(R u107 Z1830 107),Z6304,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2713 113),Z7479,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1018,Z5012,Z1018,Z1018⟩,⟨Z1850,Z6404,Z1850,Z1850⟩,⟨(R u113 Z2725 113),(R Z7491 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z184,Z4254,Z184,Z184⟩,⟨Z1149,(R Z5287 u38 38),Z1149,Z1149⟩,⟨(R u56 Z2055 56),Z6824,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u124 (R u90 Z2988 90) 124),(R Z7604 u94 94),(R u124 (R u90 Z2988 90) 124),(R u124 (R u90 Z2988 90) 124)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4672,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1397,Z5467,Z1397,Z1397⟩,⟨(R u45 Z2301 45),(R Z6953 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u56 Z3278 56),(R Z7762 u92 92),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4862 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1599,Z5716,Z1599,Z1599⟩,⟨(R u113 Z2515 113),(R (R Z7128 u92 92) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3547⟩⟩,⟨⟨⟨Z35,(R Z3974 u8 8),Z35,Z35⟩,⟨Z1044,Z5050,Z1044,Z1044⟩,⟨Z1881,(R Z6723 u70 70),Z1881,Z1881⟩,⟨(R u56 Z2796 56),Z7511,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u65 Z237 65),Z4342,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1166,(R Z5325 u126 126),Z1166,Z1166⟩,⟨(R Z2101 u120 120),(R Z6850 u94 94),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u124 Z3090 124),(R Z7649 u92 92),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4744 u8 8),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1466,Z5502,Z1466,Z1466⟩,⟨(R u109 Z2327 109),(R (R Z6972 u70 70) u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3331,(R Z7784 u94 94),Z3331,Z3331⟩⟩,⟨⟨(R Z904 u26 26),Z4921,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1625,(R (R Z5766 u38 38) u126 126),Z1625,Z1625⟩,⟨(R u49 Z2531 49),(R Z7253 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3602⟩⟩,⟨⟨⟨Z88,Z4062,Z88,Z88⟩,⟨Z1095,(R Z5214 u38 38),Z1095,Z1095⟩,⟨Z1972,(R Z6783 u92 92),Z1972,Z1972⟩,⟨(R u56 Z2846 56),Z7541,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z331,Z4472,Z331,Z331⟩,⟨Z1239,(R Z5374 u38 38),Z1239,Z1239⟩,⟨(R u43 Z2213 43),Z6872,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3151 109),Z7674,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4782 u8 8) u126 126),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R Z1515 u94 94),(R (R Z5559 u38 38) u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7003 u70 70) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3385,Z7816,Z3385,Z3385⟩⟩,⟨⟨Z959,Z4947,Z959,Z959⟩,⟨(R (R Z1676 u80 80) u92 92),(R Z5823 u38 38),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R u49 Z2590 49),Z7417,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3716⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4194,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1111,Z5253,Z1111,Z1111⟩,⟨Z2017,Z6804,Z2017,Z2017⟩,⟨(R u56 Z2864 56),Z7587,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R Z402 u70 70),Z4572,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u90 Z1290 90),(R Z5426 u87 87),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u43 Z2243 43),(R Z6935 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3237,Z7719,Z3237,Z3237⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4811 u8 8) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1577,Z5662,Z1577,Z1577⟩,⟨(R u49 Z2492 49),(R Z7030 u70 70),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3496⟩,⟨⟨Z995,(R (R Z4971 u38 38) u87 87),Z995,Z995⟩,⟨Z1779,Z6008,Z1779,Z1779⟩,⟨(R u124 Z2663 124),(R Z7454 u94 94),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,Z5016,Z1025,Z1025⟩,⟨Z1862,(R Z6560 u92 92),Z1862,Z1862⟩,⟨(R u56 Z2749 56),Z7496,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z189,(R Z4284 u38 38),Z189,Z189⟩,⟨Z1153,(R Z5305 u126 126),Z1153,Z1153⟩,⟨Z2077,(R Z6830 u94 94),Z2077,Z2077⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7609,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4704 u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1409 u92 92),(R Z5473 u38 38),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2313 109),(R Z6958 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3296 124),(R Z7770 u94 94),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4868 u8 8) u38 38),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1605,(R Z5727 u38 38),Z1605,Z1605⟩,⟨(R u113 Z2519 113),(R Z7140 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3990 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1065,Z5196,Z1065,Z1065⟩,⟨Z1886,(R Z6727 u70 70),Z1886,Z1886⟩,⟨Z2830,(R Z7526 u92 92),Z2830,Z2830⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z4352,(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1173,(R Z5330 u87 87),Z1173,Z1173⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6854 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z7653 u94 94),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4750 u8 8),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1474,(R (R Z5524 u38 38) u87 87),Z1474,Z1474⟩,⟨(R u45 Z2332 45),(R Z6979 u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3353,(R Z7790 u94 94),Z3353,Z3353⟩⟩,⟨⟨(R Z908 u26 26),Z4926,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u16 Z1633 16),Z5774,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2551 113),Z7399,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4076,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1099,(R Z5220 u126 126),Z1099,Z1099⟩,⟨Z1983,Z6788,Z1983,Z1983⟩,⟨(R u56 Z2850 56),Z7560,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z344,Z4494,Z344,Z344⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z5380 u126 126),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u43 Z2225 43),Z6880,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3171,Z7682,Z3171,Z3171⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4791 u8 8) u38 38),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1523,(R (R Z5565 u38 38) u87 87),Z1523,Z1523⟩,⟨Z2435,(R (R Z7007 u70 70) u94 94),Z2435,Z2435⟩,⟨Z3415,Z7837,Z3415,Z3415⟩⟩,⟨⟨Z982,Z4955,Z982,Z982⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5831 u38 38),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2605 113),Z7422,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3735⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4208,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1115,Z5263,Z1115,Z1115⟩,⟨Z2025,(R Z6808 u92 92),Z2025,Z2025⟩,⟨(R u49 Z2902 49),(R Z7591 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4600,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1343 90),Z5445,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2249 43),(R Z6939 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3258,(R (R Z7736 u92 92) u94 94),Z3258,Z3258⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R Z4821 u8 8) u87 87),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1581,Z5667,Z1581,Z1581⟩,⟨(R u49 Z2499 49),Z7078,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3503⟩,⟨⟨Z999,Z4991,Z999,Z999⟩,⟨Z1784,(R Z6054 u70 70),Z1784,Z1784⟩,⟨(R Z2677 u120 120),(R Z7458 u94 94),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1034,Z5028,Z1034,Z1034⟩,⟨Z1873,(R Z6598 u94 94),Z1873,Z1873⟩,⟨(R (R Z2781 u120 120) u126 126),Z7501,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z193,Z4322,Z193,Z193⟩,⟨Z1157,Z5315,Z1157,Z1157⟩,⟨Z2086,(R Z6840 u92 92),Z2086,Z2086⟩,⟨(R u107 Z3037 107),Z7623,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4735 u8 8),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1418,(R Z5482 u38 38),Z1418,Z1418⟩,⟨(R u109 Z2317 109),(R (R Z6962 u70 70) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z7775 u94 94),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4878 u8 8) u38 38),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1614,Z5746,Z1614,Z1614⟩,⟨(R u49 Z2523 49),Z7149,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4008 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,Z5203,Z1077,Z1077⟩,⟨Z1890,Z6742,Z1890,Z1890⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z7530 u92 92),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u38 38),Z4368,(R (R (R Z273 u8 8) u14 14) u38 38),(R (R (R Z273 u8 8) u14 14) u38 38)⟩,⟨(R u56 Z1205 56),(R Z5339 u87 87),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2176,Z6859,Z2176,Z2176⟩,⟨(R u124 (R Z3104 u92 92) 124),(R Z7657 u94 94),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4772 u8 8),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1492,(R Z5537 u87 87),Z1492,Z1492⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z6993 u70 70) u92 92),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3372,(R Z7795 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u90 Z926 90),Z4931,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u16 Z1641 16),(R Z5788 u126 126),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2555 113),Z7406,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4092 u38 38),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1103,(R Z5225 u87 87),Z1103,Z1103⟩,⟨(R Z1992 u70 70),Z6794,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u56 Z2854 56),(R Z7568 u92 92),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4524 u38 38),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1254,(R Z5396 u38 38),Z1254,Z1254⟩,⟨(R u107 Z2232 107),(R (R Z6892 u70 70) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3179,(R Z7700 u94 94),Z3179,Z3179⟩⟩,⟨⟨Z618,(R (R Z4799 u8 8) u87 87),Z618,Z618⟩,⟨(R Z1541 u26 26),(R Z5572 u87 87),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨Z2478,(R Z7011 u70 70),Z2478,Z2478⟩,Z3462⟩,⟨⟨Z986,Z4959,Z986,Z986⟩,⟨(R Z1753 u38 38),(R Z5852 u126 126),(R Z1753 u38 38),(R Z1753 u38 38)⟩,⟨(R u113 Z2617 113),Z7430,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3760⟩⟩,⟨⟨⟨Z174,Z4220,Z174,Z174⟩,⟨Z1125,Z5271,Z1125,Z1125⟩,⟨Z2041,Z6812,Z2041,Z2041⟩,⟨Z2942,(R Z7596 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z443 65),(R Z4626 u38 38),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),Z5455,(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6943 u70 70),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3263,(R (R Z7740 u92 92) u94 94),Z3263,Z3263⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (R Z4841 u8 8) u38 38),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨Z1585,(R Z5682 u38 38),Z1585,Z1585⟩,⟨(R u113 Z2507 113),Z7092,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3519⟩,⟨⟨Z1003,(R Z5000 u126 126),Z1003,Z1003⟩,⟨(R u107 Z1819 107),(R Z6086 u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2700 49),Z7465,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3884,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1039 u92 92),(R (R Z5034 u38 38) u126 126),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1877,(R Z6718 u70 70),Z1877,Z1877⟩,⟨(R Z2785 u126 126),Z7506,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u1 Z206 1),Z4330,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1161,(R Z5319 u38 38),Z1161,Z1161⟩,⟨(R Z2096 u120 120),(R Z6845 u92 92),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u107 Z3045 107),(R (R Z7643 u92 92) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z512,(R Z4740 u8 8),Z512,Z512⟩,⟨(R Z1434 u26 26),Z5489,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u109 Z2323 109),(R Z6966 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3320,(R Z7779 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4889 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1621,Z5756,Z1621,Z1621⟩,⟨(R u49 Z2527 49),(R Z7193 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4032 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1090 u87 87),Z5210,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u109 Z1925 109),Z6760,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u56 Z2842 56),(R Z7534 u94 94),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4392 u38 38) u87 87),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u56 Z1216 56),Z5362,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2203,Z6866,Z2203,Z2203⟩,⟨(R u109 Z3143 109),Z7664,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4776 u8 8) u38 38),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1509,(R Z5546 u87 87),Z1509,Z1509⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6997 u70 70) u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3378,Z7809,Z3378,Z3378⟩⟩,⟨⟨Z941,Z4940,Z941,Z941⟩,⟨Z1660,(R (R Z5794 u38 38) u126 126),Z1660,Z1660⟩,⟨Z2575,Z7412,Z2575,Z2575⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4104,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1107,(R Z5234 u87 87),Z1107,Z1107⟩,⟨Z1996,Z6798,Z1996,Z1996⟩,⟨(R u56 Z2858 56),Z7577,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z389,Z4552,Z389,Z389⟩,⟨(R u90 Z1281 90),(R Z5419 u87 87),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u107 Z2239 107),(R (R Z6908 u70 70) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3232,Z7707,Z3232,Z3232⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4804 u8 8),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1573,(R (R Z5586 u87 87) u126 126),Z1573,Z1573⟩,⟨(R Z2485 u80 80),(R Z7021 u70 70),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3488⟩,⟨⟨Z991,Z4965,Z991,Z991⟩,⟨Z1768,(R Z5996 u94 94),Z1768,Z1768⟩,⟨(R u56 Z2640 56),(R Z7448 u92 92),(R u56 Z2640 56),(R u56 Z2640 56)⟩,Z3767⟩⟩,⟨⟨⟨Z178,Z4236,Z178,Z178⟩,⟨(R Z1143 u94 94),(R Z5277 u38 38),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2047,Z6818,Z2047,Z2047⟩,⟨(R (R Z2972 u26 26) u60 60),(R Z7600 u94 94),(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨Z463,(R Z4648 u38 38),Z463,Z463⟩,⟨Z1362,Z5463,Z1362,Z1362⟩,⟨(R u107 Z2275 107),(R (R Z6949 u70 70) u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3268,(R Z7746 u92 92),Z3268,Z3268⟩⟩,⟨⟨Z764,(R Z4854 u8 8),Z764,Z764⟩,⟨Z1589,Z5701,Z1589,Z1589⟩,⟨(R u113 Z2511 113),(R Z7109 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3531⟩,⟨⟨Z1007,Z5006,Z1007,Z1007⟩,⟨Z1833,(R Z6314 u94 94),Z1833,Z1833⟩,⟨(R u113 Z2714 113),Z7482,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3845⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28683 ok28683)
