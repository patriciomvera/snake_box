import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s12249 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 936856486981271620) (lf 90117) (lf 90117)) (lf 11289920813158002606098) (lf 15503777959) (lf 9371783745845017919518)) (node (lf 13624500363) (lf 35738356244535) (lf 2089213) (lf 918844287226576968)) (node (lf 1261056275853262856) (lf 59928551661581) (lf 3342697) (lf 7674476113383164837896)) (node (lf 1035920284480454790) (lf 14564368585) (lf 123155503644696) (lf 1071957875780075532))) (node (node (lf 4630585349) (lf 12148056213) (lf 15906480301) (lf 102266124582956)) (node (lf 43432789811215) (lf 1144019871287689374) (lf 3326223) (lf 9298059838636526469184)) (node (lf 157234323775510) (lf 14027448525) (lf 3187075) (lf 7674584199774221926408)) (node (lf 8560118009301034123428) (lf 696349) (lf 819749693805658140) (lf 8560054940210190172174))) (node (node (lf 9597689991) (lf 9076653869361651925158) (lf 8389566579) (lf 16912908412)) (node (lf 10035244958226898321416) (lf 46734412161093) (lf 3162407) (lf 1004396184921784334)) (node (lf 123705863905425) (lf 134704470204565) (lf 15033720928) (lf 7674728314962298044424)) (node (lf 24741897609229) (lf 1892581) (lf 116560312827932) (lf 6272640672762163413028))) (node (node (lf 92919001391241) (lf 12550758555) (lf 1144050111280365750) (lf 123158724870216)) (node (lf 117110136316053) (lf 44535120437257) (lf 3440961) (lf 1044951123033391140)) (node (lf 99517413531813) (lf 1728663) (lf 105562780467216) (lf 6493992581253686394892)) (node (lf 11611185293) (lf 7852564517) (lf 94568603549726) (lf 8560226089090658467876)))) (node (node (node (node (lf 1106053) (lf 1071971072872398928) (lf 1106053) (lf 1106053)) (lf 102816485367955) (lf 15638257833) (lf 9371954882630858309662)) (node (lf 80999653353768227677749252) (lf 69823350956087) (lf 1843393) (lf 8264979114614571089974)) (node (lf 101715094446217) (lf 1062963875027648652) (lf 3342701) (lf 7674485120582419595272)) (node (lf 57727112241189) (lf 14564270233) (lf 774706000279355420) (lf 8781587004781436207116))) (node (node (lf 10000343173) (lf 9002839869819446395028) (lf 16040911055) (lf 123156845821996)) (node (lf 113810124972175) (lf 175926223028272) (lf 3375385) (lf 9371954905720602493000)) (node (lf 105014166282383) (lf 123709085573265) (lf 3383707) (lf 7674593206973476683784)) (node (lf 8560118009301034107016) (lf 1843423) (lf 1474588) (lf 8560226076996030562318))) (node (node (lf 13355835527) (lf 9076653868811560468630) (lf 134705544077493) (lf 123157516910646)) (node (lf 97317584773261) (lf 125908377215173) (lf 3244331) (lf 122606285127700)) (node (lf 8265006124671624741008) (lf 1098995421161226388) (lf 1144026468625399884) (lf 8707908112678497615880)) (node (lf 59926672416805) (lf 1925351) (lf 1144014369366392860) (lf 828755800930730020))) (node (node (lf 7379454317793767399558) (lf 9224227823600260169882) (lf 17114816699) (lf 138552156323916)) (node (lf 1237015) (lf 114912455598217) (lf 3178821) (lf 122607895969840)) (node (lf 6641602578041397330052) (lf 2023623) (lf 918833289694380048) (lf 8781388846397831544844)) (node (lf 35737416605737) (lf 15906676933) (lf 102265185058846) (lf 936849888703545382)))) (node (node (node (node (lf 1204359) (lf 1099005864776204392) (lf 1204359) (lf 1204359)) (lf 101716973740197) (lf 7315742763) (lf 123156577386536)) (node (lf 81000834017453136398098436) (lf 69823216705567) (lf 3252619) (lf 8265060179407863906358)) (node (lf 7969822190145161576596) (lf 8781650092566125297862) (lf 3482023) (lf 101165808287752)) (node (lf 57727112224777) (lf 1663131) (lf 954849988058529820) (lf 828752500919402510))) (node (node (lf 13221601413) (lf 11437512784544503480342) (lf 1908945) (lf 8264979109117012951084)) (node (lf 927828394321764486) (lf 21475369008) (lf 3359007) (lf 122606285062156)) (node (lf 8191210140627843104918) (lf 123709085556881) (lf 1335324) (lf 7674638242969750470664)) (node (lf 1053944578930204834) (lf 1843297) (lf 13422362652) (lf 8781695092272004923406))) (node (node (lf 1122313) (lf 101716973658265) (lf 2023543) (lf 138550948364346)) (node (lf 3422724115) (lf 8412670170696942895236) (lf 3162419) (lf 122607493185586)) (node (lf 417827) (lf 974871) (lf 1143993478645252112) (lf 7674485122781442850828)) (node (lf 11879686315) (lf 8929278100447367282850) (lf 1144024264971190300) (lf 8707628904894762926116))) (node (node (lf 2885804043) (lf 12953493677) (lf 2072813) (lf 138552693194836)) (node (lf 10671562903) (lf 13893214411) (lf 3178833) (lf 129757338861676)) (node (lf 8412526040113556504708) (lf 729173) (lf 900803493189877784) (lf 8560054939110678544396)) (node (lf 1369121227708629008) (lf 15369543845) (lf 138549069316126) (lf 1062950678538584106)))) (node (node (node (node (lf 7158066364012550996100) (lf 8707908152260916215888) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12416622741) (lf 15772246187) (lf 7822338313941447966760)) (node (lf 918828891648401546) (lf 140200551866527) (lf 3244301) (lf 8265042167208377647162)) (node (lf 10671579283) (lf 12396576851988690042896) (lf 3449251) (lf 1062937482117349384)) (node (lf 97318121824393) (lf 1024097) (lf 837761893560287260) (lf 8707601871202370748430))) (node (node (lf 1105927) (lf 135802102669479) (lf 7852679219) (lf 12483723322)) (node (lf 26939175854093) (lf 565315) (lf 3227941) (lf 1044951121422778380)) (node (lf 88521357598865) (lf 15101206673) (lf 918828892922937388) (lf 1062950676256882696)) (node (lf 1417261) (lf 1013431976446263456) (lf 16912449564) (lf 1062939682751217700))) (node (node (lf 79791760605864921497911300) (lf 1531963) (lf 16577880247) (lf 116561118134336)) (node (lf 10182728842672787832836) (lf 15503843527) (lf 3424567) (lf 134155385176180)) (node (lf 1466531) (lf 2023641) (lf 7600815242275805528080) (lf 738678309214519308)) (node (lf 130303739125925) (lf 7047258149) (lf 1135020364117164060) (lf 1044936279626416164))) (node (node (lf 13624254603) (lf 138551351525548) (lf 17114816703) (lf 1008906384169500726)) (node (lf 12282224791) (lf 13893197963) (lf 3318163) (lf 1062977069569114216)) (node (lf 100616656707719) (lf 729161) (lf 6862963498122637312024) (lf 882806691430170636)) (node (lf 864788446778294416) (lf 7449927719) (lf 9371765731446508404766) (lf 8781695107665167712298))))) (node (node (node (node (node (lf 90119) (lf 1044942878038360132) (lf 90119) (lf 90119)) (lf 11289920815357025861650) (lf 1908841) (lf 7822284265248361283614)) (node (lf 1155085) (lf 35738356244511) (lf 17114833121) (lf 1144024268595511368)) (node (lf 1261056275853246472) (lf 1062963875027697860) (lf 3178861) (lf 8559919828922833928200)) (node (lf 1035927981061849222) (lf 14564368537) (lf 138548666662936) (lf 1098979473544347660))) (node (node (lf 1409392645) (lf 16443154597) (lf 1957999) (lf 105564659515436)) (node (lf 9961593089371192508422) (lf 1144019871287656606) (lf 3490065) (lf 7822338327135587500096)) (node (lf 157234323775502) (lf 123709085573321) (lf 3219847) (lf 8560027915313891016712)) (node (lf 8560081976655523119240) (lf 1024077) (lf 900814488306286620) (lf 8707628892800135020558))) (node (node (lf 11208302727) (lf 9076653869361651925142) (lf 8389566549) (lf 17047126142)) (node (lf 97316511015053) (lf 97926681079912863791333380) (lf 3211559) (lf 1004399483456716814)) (node (lf 864779649745617040) (lf 1098997070630109380) (lf 15033983072) (lf 8560226073697495678984)) (node (lf 59926403964965) (lf 1925349) (lf 139650057355292) (lf 7674593222366639472676))) (node (node (lf 110511187435657) (lf 16845856939) (lf 206716105818200) (lf 138551887888456)) (node (lf 117110136283269) (lf 57729259970569) (lf 3506497) (lf 1071972720797663268)) (node (lf 95119098552453) (lf 1827015) (lf 116557896908816) (lf 828752500785184780)) (node (lf 15906218149) (lf 16443580645) (lf 6862963501421172195358) (lf 8781587017975575740452)))) (node (node (node (node (lf 1138821) (lf 1098992670636671056) (lf 1138821) (lf 1138821)) (lf 133603213615283) (lf 15638241449) (lf 9372080983420424912926)) (node (lf 81000834017446539126980612) (lf 69823350956063) (lf 139654889996480) (lf 9371783759039157452854)) (node (lf 101715631349897) (lf 61028331806735) (lf 3162479) (lf 8559928836122088685576)) (node (lf 57727112241161) (lf 2056415) (lf 10603446300) (lf 8781695091172493295628))) (node (node (lf 13221568645) (lf 1499191) (lf 1958065) (lf 138550008840236)) (node (lf 711647915559436422) (lf 21475369022) (lf 3424537) (lf 1004407179635572744)) (node (lf 105014032031887) (lf 14027448465) (lf 3441023) (lf 8707610875103090622472)) (node (lf 10994736873683535806474) (lf 1827023) (lf 12214255644) (lf 8707800029585975410702))) (node (node (lf 11208417415) (lf 101717107974313) (lf 1135041812513980596) (lf 138550679928886)) (node (lf 97317584773257) (lf 125908377247941) (lf 3309867) (lf 1004407180440879124)) (node (lf 303139) (lf 729111) (lf 9663905808) (lf 8781695088973470040072)) (node (lf 59926672416781) (lf 1892547) (lf 1008908577555300380) (lf 7010528450110397169700))) (node (node (lf 7379454317793767399556) (lf 12550840493) (lf 16846315707) (lf 139651667968076)) (node (lf 2080579607) (lf 8560226109437932765320) (lf 3227973) (lf 1004407182319927344)) (node (lf 8412526040113757855906) (lf 1630359) (lf 9298023783451228373008) (lf 6494019602851450667020)) (node (lf 35737416605713) (lf 15906676901) (lf 105563719991326) (lf 8560226090190170095654)))) (node (node (node (node (lf 1597575) (lf 1071986466035187820) (lf 1597575) (lf 1597575)) (lf 12148170901) (lf 7449960491) (lf 138549740404776)) (node (lf 112711552868493) (lf 69823216672799) (lf 3285391) (lf 8265096208204882935862)) (node (lf 7969822186296669536392) (lf 8191291231262545068174) (lf 3252619) (lf 855771899257929736)) (node (lf 57727649128457) (lf 1126021966727823514) (lf 1144001175226662940) (lf 7010501416418004992014))) (node (node (lf 11074183301) (lf 105015777091751) (lf 1908913) (lf 9371783753541599313964)) (node (lf 927828394254614662) (lf 12953575609) (lf 3440927) (lf 122607895674892)) (node (lf 8191210140627843104910) (lf 14027432081) (lf 1597468) (lf 7674647250169005228040)) (node (lf 1053936882281627786) (lf 193520556769360) (lf 13825064988) (lf 8781695095570539806740))) (node (node (lf 22541666230281) (lf 864792845495992488) (lf 1040503) (lf 139650460008506)) (node (lf 7748434236364146507923) (lf 8412670172895966150788) (lf 3195187) (lf 14966784160)) (node (lf 1351843) (lf 1540295949652901910) (lf 92368640737296) (lf 8559928838321111941132)) (node (lf 130304007577771) (lf 1876069) (lf 954875276826345500) (lf 8781415881189735350308))) (node (node (lf 9597722763) (lf 16980123829) (lf 2089087) (lf 138553498501216)) (node (lf 12282175639) (lf 15772262603) (lf 3244369) (lf 1044957721847988286)) (node (lf 10847144912192706764834) (lf 5973385241) (lf 918817891967795224) (lf 8707628891700623392780)) (node (lf 11879686313) (lf 9003074085041038983332) (lf 139648580960286) (lf 8560226092389193351210)))) (node (node (node (node (lf 1089541) (lf 8781695128555888640080) (lf 1089541) (lf 1089541)) (lf 16443187381) (lf 13429788191944845590572) (lf 9298077839840896450600)) (node (lf 918828891447050372) (lf 140200551833759) (lf 3293453) (lf 9371900854828492554298)) (node (lf 10671579275) (lf 12396644407632502292496) (lf 3473785) (lf 1071944681372106760)) (node (lf 128104984289447) (lf 794653) (lf 1134999473395925020) (lf 8781388847497343172622))) (node (node (lf 1006706695) (lf 105015642841255) (lf 16577896691) (lf 12886376512)) (node (lf 44531361898509) (lf 1614019) (lf 3260709) (lf 122606285078542)) (node (lf 123705863954585) (lf 1745107) (lf 1597620) (lf 1071957875511640072)) (node (lf 26941055131685) (lf 942181) (lf 17046683676) (lf 1062946279820984368))) (node (node (lf 92918464454791) (lf 12819325099) (lf 17114783975) (lf 123158187999296)) (node (lf 10182981046450943836164) (lf 13893165191) (lf 3350935) (lf 950363985986175012)) (node (lf 1351717) (lf 1777815) (lf 7527046280379342618640) (lf 792721504743063564)) (node (lf 130303739125901) (lf 7315693637) (lf 1144030862041055260) (lf 1062950678135930916))) (node (node (lf 10403045515) (lf 138550948823212) (lf 17114783935) (lf 900822192135667770)) (node (lf 1253401) (lf 1679437) (lf 3375457) (lf 6051162634893771505672)) (node (lf 127005875314855) (lf 5973286937) (lf 9371720692151699734552) (lf 936849886958714892)) (node (lf 1466419) (lf 15638257831) (lf 7084387480700872769566) (lf 8781713122063677227050))))) (node (node (node (node (node (lf 155655) (lf 1044949475108126800) (lf 155655) (lf 155655)) (lf 102816619602099) (lf 7047028777) (lf 9371810767442782191646)) (node (lf 42333143965709) (lf 69823350956091) (lf 2089185) (lf 1144037462735044704)) (node (lf 88520954912905) (lf 936861435992506508) (lf 3244397) (lf 6051171642093026263048)) (node (lf 1384489) (lf 15101272265) (lf 8265042148516679974936) (lf 8560226075896518934540))) (node (node (lf 2483134469) (lf 16443154581) (lf 1648378493627318350) (lf 112161729380396)) (node (lf 87420906365067) (lf 1581121) (lf 3178773) (lf 9371954901322555981888)) (node (lf 88521357615247) (lf 14027448521) (lf 3416479) (lf 8707601867903835865096)) (node (lf 8560118005452542083208) (lf 630813) (lf 954857684640038940) (lf 8781415869095107444750))) (node (node (lf 10134610055) (lf 9076626847213796245654) (lf 134706483601589) (lf 105565330604086)) (node (lf 88520417992841) (lf 97926681115943859833552900) (lf 3162411) (lf 1004407180038225934)) (node (lf 1008911880453079192) (lf 972894631594852500) (lf 16912769148) (lf 8707800026287440527368)) (node (lf 59926403964941) (lf 1990885) (lf 837769590141796380) (lf 8781397866791225835556))) (node (node (lf 110512261243017) (lf 138001528610995) (lf 206716105719896) (lf 139651399532616)) (node (lf 810731505810817156) (lf 57729796874249) (lf 3522881) (lf 1004407181648838694)) (node (lf 125905692598437) (lf 2023647) (lf 123154966773776) (lf 7674584201973245181964)) (node (lf 8707655931444491223180) (lf 15638241477) (lf 9371720695450234617886) (lf 8781695104366632828964)))) (node (node (node (node (lf 1597573) (lf 1062977067757174888) (lf 1597573) (lf 1597573)) (lf 133603213631667) (lf 1925227) (lf 94569274638376)) (node (lf 81000834017453136398098442) (lf 34638576148511) (lf 3187075) (lf 9371810780636921724982)) (node (lf 6789122479188201341064) (lf 1504262754050629702) (lf 3285391) (lf 7674512142180183867400)) (node (lf 26940786647049) (lf 1826971) (lf 98966649946140) (lf 8781713105571002810380))) (node (node (lf 10000375941) (lf 34638307680295) (lf 1941713) (lf 139649520484396)) (node (lf 927820697673220230) (lf 175926223028272) (lf 3473689) (lf 950373879711924232)) (node (lf 105014031999119) (lf 123709085556937) (lf 3506559) (lf 8781397851398063046664)) (node (lf 90068884532266470469812234) (lf 2089183) (lf 12482723868) (lf 8781587005880947834894))) (node (node (lf 13356032135) (lf 101717107974297) (lf 1135041812513849524) (lf 139650191573046)) (node (lf 7674566190327676371080) (lf 7822338331541218279556) (lf 3391789) (lf 122606553661476)) (node (lf 319523) (lf 974919) (lf 819734300642738192) (lf 6051171644292049518604)) (node (lf 59926403915789) (lf 1925315) (lf 1144016568389681180) (lf 7674611236765148987428))) (node (node (lf 1006739467) (lf 16980074677) (lf 16846250171) (lf 123159127523406)) (node (lf 3691192343) (lf 8560262142083443769480) (lf 3457353) (lf 1004407182454145074)) (node (lf 8412490009117514285188) (lf 2023575) (lf 7527172381168909221904) (lf 828755799320117260)) (node (lf 35737416572945) (lf 16443547845) (lf 109961766567966) (lf 8781695105466144456742)))) (node (node (node (node (lf 1204363) (lf 1099008063799459948) (lf 1204363) (lf 1204363)) (lf 16443154611) (lf 15906726059) (lf 7822284270745919422504)) (node (lf 774698310208405636) (lf 105015911309471) (lf 3350935) (lf 8265006138411358617658)) (node (lf 7969822190145161576584) (lf 8781650092566125297806) (lf 3375481) (lf 936836692550746120)) (node (lf 97318121824421) (lf 794709) (lf 11274616860) (lf 7674584203072756809742))) (node (node (lf 13221666949) (lf 135802505339063) (lf 1712305) (lf 7822338316140471222316)) (node (lf 1187857) (lf 106115691323553) (lf 3490079) (lf 950363984375562252)) (node (lf 8191210140627843072142) (lf 15101206729) (lf 13087703068) (lf 936849886690279432)) (node (lf 8633913990596238000266) (lf 15101272225) (lf 14227767324) (lf 792723705108496420))) (node (node (lf 40133852274697) (lf 864792845495992472) (lf 974903) (lf 109964048269376)) (node (lf 1220629) (lf 5302198343) (lf 3277107) (lf 122608298491966)) (node (lf 1368227) (lf 1827033) (lf 7084306408210998558736) (lf 8707502790911056789516)) (node (lf 11611234469) (lf 7315726437) (lf 1135019264605519900) (lf 8707655926492527198244))) (node (node (lf 10403029131) (lf 16980025517) (lf 210015244697710) (lf 139653010145376)) (node (lf 10671546515) (lf 13758980235) (lf 3342673) (lf 1062972120357503038)) (node (lf 10847144904496058220550) (lf 6510288969) (lf 954846689523630104) (lf 8781415867995595816972)) (node (lf 11879686289) (lf 7449944167) (lf 6863008537417445982238) (lf 8781587021274110623786)))) (node (node (node (node (lf 872488965) (lf 8781713156148537688168) (lf 872488965) (lf 872488965)) (lf 101716973625493) (lf 13429720636300764741676) (lf 9298113868637915480104)) (node (lf 918828891648401540) (lf 1144019871287689398) (lf 3326221) (lf 9371954898024021098554)) (node (lf 12550660251) (lf 12396644407632502259728) (lf 3506553) (lf 6125057697579801018376)) (node (lf 101716705222821) (lf 696397) (lf 1144006672784883740) (lf 8560036925811680657422))) (node (node (lf 2617319431) (lf 135802505322663) (lf 9224480056519836713138) (lf 13423247432)) (node (lf 44531361898505) (lf 1663171) (lf 3309861) (lf 950349690858405902)) (node (lf 123705863954577) (lf 1990867) (lf 13087752250) (lf 1098979473275912200)) (node (lf 26941055131661) (lf 942187) (lf 100067638165532) (lf 104465953980478))) (node (node (lf 92918464454789) (lf 16845889723) (lf 17114783927) (lf 138551351017536)) (node (lf 99516071190675) (lf 1646665) (lf 3375425) (lf 1004407181514620964)) (node (lf 88255274378863047984037892) (lf 1728711) (lf 12080775184) (lf 1062937482385784844)) (node (lf 11879686309) (lf 7315693605) (lf 1144037459110920220) (lf 1071957877390688292))) (node (node (lf 11476787339) (lf 138551351476396) (lf 17114718399) (lf 1008908583192756282)) (node (lf 1261021641035644936) (lf 59928820162629) (lf 3514795) (lf 6124949611188743929864)) (node (lf 819747502366670982) (lf 729113) (lf 12080840728) (lf 1044936278015803404)) (node (lf 11289668611578869858322) (lf 16040911015) (lf 7822257243650597011486) (lf 936849889508851762))))) (node (node (node (node (node (lf 548871) (lf 1062963873617641552) (lf 548871) (lf 548871)) (lf 133602945179827) (lf 13282128667113555558440) (lf 9371900839435329765406)) (node (lf 42334217805837) (lf 35738356211743) (lf 2072801) (lf 7084387493895012302902)) (node (lf 101715631349909) (lf 1062963875027697804) (lf 3309933) (lf 6124958618387998687240)) (node (lf 22542605918217) (lf 15101272217) (lf 756691601501437980) (lf 8707800028486463782924))) (node (node (lf 2483200005) (lf 134702322458773) (lf 16040943823) (lf 116559775957036)) (node (lf 87420906365063) (lf 175926223028272) (lf 3277077) (lf 7822338331533634011208)) (node (lf 88521357582479) (lf 15101206735) (lf 3359103) (lf 8781388844198808289288)) (node (lf 8560118009301034123400) (lf 1024029) (lf 1144008871808172060) (lf 1044936278150021134))) (node (node (lf 11208351879) (lf 9076653869361651826838) (lf 139104664330421) (lf 116560447045686)) (node (lf 97317584773263) (lf 117111747322053) (lf 3195179) (lf 1062972117136277518)) (node (lf 1008911880453079184) (lf 1098997070630109332) (lf 16913031292) (lf 9002947931467330224136)) (node (lf 26941055082509) (lf 1876163) (lf 954863182198259740) (lf 6494019616045590200356))) (node (node (lf 7379382255801213173892) (lf 105015911211163) (lf 206715971502168) (lf 123158993305676)) (node (lf 954862087049461892) (lf 99135754527523827993837576) (lf 3547567) (lf 1004407181917274154)) (node (lf 125906229436549) (lf 1826967) (lf 138548129792016) (lf 8707601870102859120652)) (node (lf 1450033) (lf 16443613413) (lf 100066161770526) (lf 8781713118765142343716)))) (node (node (node (node (lf 1138823) (lf 1071984267011932264) (lf 1138823) (lf 1138823)) (lf 12416622771) (lf 7449976939) (lf 105564391079976)) (node (lf 81000834017453136196747268) (lf 69823216705591) (lf 3219847) (lf 8265042165009354391606)) (node (lf 7969714099905612644488) (lf 113813078204559) (lf 3342703) (lf 765699906710355976)) (node (lf 57727649128485) (lf 1728715) (lf 819741997224149020) (lf 6125057700878335901710))) (node (node (lf 11074117765) (lf 11437512784544503578646) (lf 1941681) (lf 918833291573428268)) (node (lf 927828394321764490) (lf 175926223028272) (lf 3490073) (lf 1004380791624548364)) (node (lf 8191075032088930599054) (lf 15101206733) (lf 3539327) (lf 7674611221371986198536)) (node (lf 10994736881380117200906) (lf 1826975) (lf 12885426204) (lf 8707908115977032499214))) (node (node (lf 7305658333200028598407) (lf 101717107875993) (lf 1135041811574325428) (lf 123157785346106)) (node (lf 7674638247921714299016) (lf 8412634141899923931268) (lf 3178801) (lf 122607358967856)) (node (lf 352291) (lf 581655) (lf 1134986279256293392) (lf 6272532573176966791180)) (node (lf 11068262641749675245580) (lf 1990851) (lf 954873077803057180) (lf 8560054952304818077732))) (node (node (lf 2885787659) (lf 16980074669) (lf 2072701) (lf 123159530176596)) (node (lf 3691241495) (lf 8560262142083443753096) (lf 3359055) (lf 122608298688574)) (node (lf 8412526037914533249156) (lf 9076798002143725928598) (lf 10200776728) (lf 7674611223571009454092)) (node (lf 1369129474381414440) (lf 16443547813) (lf 123155906297886) (lf 8707655929791062081578)))) (node (node (node (node (lf 1597579) (lf 1099009163311087726) (lf 1597579) (lf 1597579)) (lf 12416622757) (lf 16040943787) (lf 9298023796645367906344)) (node (lf 918813498284261508) (lf 140200551866551) (lf 3293449) (lf 9371810782835944980538)) (node (lf 7969822190145161560200) (lf 8781650092566125265038) (lf 3424633) (lf 1044923083607834632)) (node (lf 101716168335525) (lf 794701) (lf 819747494782369820) (lf 8560027918612425900046))) (node (node (lf 13221798021) (lf 101717107859607) (lf 1071986469257216176) (lf 9371954890327439704108)) (node (lf 9346855575561) (lf 12953575601) (lf 3178789) (lf 1004407179904008204)) (node (lf 8191210140077751713934) (lf 123709085524113) (lf 139651063988252) (lf 1044936277747367944)) (node (lf 1053944578863022218) (lf 15101206689) (lf 15033171996) (lf 101166076919844))) (node (node (lf 40134926082057) (lf 864792845495894168) (lf 8523800631) (lf 113262583201856)) (node (lf 46731190542357) (lf 13893181639) (lf 3309875) (lf 129757338665068)) (node (lf 1400995) (lf 1777863) (lf 7379454313390888255504) (lf 8781289767206029213708)) (node (lf 95119232770189) (lf 7852597349) (lf 954876376337989660) (lf 936849888569327652))) (node (node (lf 11476770955) (lf 138551351525556) (lf 210015244697662) (lf 139654889193596)) (node (lf 10671546503) (lf 15772278987) (lf 3424599) (lf 1099000917376532542)) (node (lf 88859811120682653817520134) (lf 794713) (lf 1143997876691763224) (lf 8707655913298387664908)) (node (lf 11879653521) (lf 7047274535) (lf 7084369466302363254814) (lf 8707908131370195288106)))) (node (node (node (node (lf 2483101701) (lf 9003083092232709718120) (lf 2483101701) (lf 2483101701)) (lf 134702591025317) (lf 110016824868412175078228012) (lf 12081004588)) (node (lf 1171471) (lf 9371810785588751548574) (lf 3293455) (lf 7822320312737077985344)) (node (lf 1302559) (lf 12396644407632368042000) (lf 3539321) (lf 828752500516749320)) (node (lf 128105521160357) (lf 1024085) (lf 11543085084) (lf 7674611224670521081870))) (node (node (lf 2617368583) (lf 7010591510958326464662) (lf 2007157) (lf 15033860192)) (node (lf 44531361882121) (lf 1613893) (lf 3326245) (lf 1004392886386851854)) (node (lf 123708011454623) (lf 64327135043605) (lf 13087801408) (lf 7674701293364533772296)) (node (lf 59926672416811) (lf 106994141370981130044981282) (lf 112162266251292) (lf 107764488863812))) (node (node (lf 92919001325701) (lf 12550824107) (lf 16577781943) (lf 116561655005256)) (node (lf 99516071190661) (lf 57729259986953) (lf 3408193) (lf 950373881590972452)) (node (lf 10773348923200854310916) (lf 2023635) (lf 100065222246416) (lf 6272631652368769122316)) (node (lf 11879686285) (lf 7852564549) (lf 1144052852273938460) (lf 8781505953182282924068))) (node (node (lf 13624270987) (lf 1564735) (lf 9408965512754617893054) (lf 918839889180065856)) (node (lf 1261056275853262868) (lf 59928820162573) (lf 3260771) (lf 828739306377019400)) (node (lf 1035927981128999074) (lf 15101272277) (lf 109961363914776) (lf 1062950676525318156)) (node (lf 11289920815357227327522) (lf 16577781927) (lf 8264979101420431556638) (lf 8781695112063214223410))))))
set_option maxRecDepth 524288 in
private def p12249 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x154080426781ae03fa03cc29300f1095614082aa845b03841a341b586560c5a03cc1b500f1087e19883b8843b146426c42118a3212aa0dac52d036907f60b3812083f712c409041978512065c0db416182c2149a0ecc4b503b20ab20f8c3ad08d20a6423f41ef86760d1a0f1c2c706850786077817283b70cec1a1406b905a03fa034c069001201aa08dc11b014a04ba0ecc4fd09c5075e294852683ab081412141b788ae0a2423b41b588ae0a4c23b419f852a03e4412419b88ee065e2938529030b1374155417585ae0bb20b9c283024105c6079811082df0a1c41081678556058e25881618a521372096c0f11049036e1d4883c81a70b1c1a240cf86fa0402061c40107fe0dba05cc51d09fa12ba04ec0c30129026620a807703b606d2043c09900160272017c413005d00e61fd819b108900de03f830f015601141b7402f80e206aa00dc07d0365001e42384b6800b06243a140038036000c0cb87348007001c00d80050e5e053c39481850e6a067c3a183f7005e131c24784c302ea000c01b4007800e1cd2017c735000e0014397802f00de156a017c0050e5e053c01781ab0822142201bc01b033e1d0c0b0800502ce1cbc0a7802f030a1cc40f081e30e021d1420883d50356131424684cf0a0607c420e80850b51001e01782170c3d001639a8153000a096401b8417036e00e40eb8037082e001c03e80b8807300dc20b8007000a09640178153036a002c03b82fa806f085c01b4007800a006c0b0825902a606c2002c0050e6608440038037810e07640674007800a1ccc1088007010e075c05c4007882e054c03e8036800b001c01c808703b2033c0eb80050171033e0b3801b033e10da05cc70102ce1cc438480cf01721572002c01b032e1ca4002822d0e7e08ac159847d054604a438a4087805e187a01cc01b032e1ca40a6821f043a1d1c386843901a2080a002c0070036067c3a181970e520fdc0a6802f030a054c0ff852303fa0eec1de84390e1a00143a38033044e05dc1f78171098207640eb848d0e8a1c042818254800f006c0cf8743032e1ca41fb814d030a134c24784c3000e1cfc1168172800f006c0c281970e52067c3a183f709a6123c261814d000e08ac0b94007803606140cb8729033e1d0c1fb84d3091e130c268848d099e07ec0a6802f02ce1cc40a986ad02ea00e401f870900fa001c3a3821f0c7214ec30f826702c600640f781f101a602d409680aa800f006c0cb872909a6123c261814d030a067c3a183f702ea00fc384807d000e135424984ff02a60f5c21c83bf081a00de0ea81b2805f059c3988153037200bc1e183eb0e8a072c0df870109221cba017c1b901b61c34017802302dd00be0dc81670e62054c01b874503961c040178086806f06e401b816f8e0200bc0a98086806f06e406d870d02ce1cc40a981bd0e5e105401b874704460b4c0d940db82a600cc1108170806f06e40b38731037a1cbc0a98415006e021e0b78170806f059c39881bd0e5e06e40a9800b006e14140da87410e66096415c83df067e054421c80d10406134424684a509d2036c04382c48037054c00d81b90a7205bc0b545398036059c39883eb0e8a072c380816f1091067629084d08037006c0b7c2170e69006e0ce87470a721d041ef801b07d61d14424870106120c0431781d502de1cba424c153005e07840b4416f8822053c424401b833a1d1c29c874107be0ae40a9816b02de07540f081e3003600cc39787010e8a1c340a7806f08220c0419f81ab058a131429084e8833b054c1f7819d044607540b54845808e06020cec3ef02a6211439781e30e8a10440a7822303c214e4380874100de0c041ed819c909301bc180819c8a13078c3a2419d883a140c246819c892b125428448478a4213022adc1e10e0114e60a9803707e205ba17dc15302e20fc43a083eb0e8a059c398870106120c0429c855a85a706e40b3873102a6002c03b81710e020fac0e5874484ab107417d830105a61d020f7c4cf03de0a9438a810704a9141601787010016059c398815303961d1412f850482cf07740b38734879300240058181079206ca422c22302d5148e06881fc8a270aec01b83f1059d141620a81b489d71484262449b8986148c269449180ee06ca047c08f083f141c13dc4f9093506b628984ea833b13140d54167833a054c0b68741108a059c10b816a82cf00cc386802f0e02006c00582b902a60f0c1e983eb07de059c3a2874706020cfc16284e909d6123424884c50a0a06cc397814f082201bc0e281ad083e0964237827a908b06740a9821702d105b60a9803707e205b2421c5050973144c25c484187ba009c0af453980fa14e40b883c3036520fe20b81b28ab71c040f38709019e02e42ad483d86fe0ee2058c529096102be057800f016120ee01e83f702e920e62298465055e145c28c84e090630ea41c2833707711ade1d4833b06fe0dba35ac3ab106111b635a86b706dd0d06236846b07a10bbe08d801885d70bbc1ab82ea85a70aec1a083ed05a520de23d82a2906b0e2408a483382a605540d2432387520c8c418c2d7062d20be1788302905b12c429484a89057048c414c4770a5b12d427e852c822f10641c9410d822e0d6c086482787ea104c2124825823a04c2411c37d08c52086143807981de048203ac07500f20e4a0aec14b02b9) (ReplayFast.packedGroup 6 0x7340e081c70dea1b9c0e986ea807306440c681870de61bac01c86e488b70a94269428d854a0eb41d484bd05190546107821709820a941c6838b0d621b3436a8151051a07340e382690dae074c3674415818e02ba147c233054506c60e681c10d8e06c4360410b887206aa062c3a9075e042c06281488363105412d81b081970a941d683a90196122a0d9c1c70c19032e06584cd054a06cc1d483af028e051405a824d04e20d8c1b2836706aa085c1368471051a1bd423686dd07ba01b40e6828e83670eb41d483af08b5003e00781b2851f00941b9828e882f0ea41b383af06aa088420b43ff875a0ea41ff848a8197032c260c3af075a0a9427682a0897b09b42454177854a05da20bc1450982044a1ffc3ad075e139a065c6ef019609b426a40cb854a0ffa02cc059082e12f2059c0cb054a0ea41b383af06aa02cc1b283670442084c1ff824304da11c414686f5039a1b72276c26d07fd13a62c482870b41133615283ff04da05dc2744151854a0eb41d782170432083c10d86cd0d921b4436c802507c2057c0688439096e06740a881ab0456096414084cc89d3135436a44e784da0a82266c29f0da90a3e263815e851b0eb41d784cd09ce0a3c146860489cf13341d683af0bee1a34148868689cb0d941b38249041e091a0a7c411029d136e1cd85b889b3103c20e429385160a4c32244d5875a0ebc26a8653051617a226ac3ad075e0a0c14285f2893f0c2c413445788ae127a269c3a9075e09440a244c5898a1b52268c24b048513361d784cd099f0a2c14482850be913361d683af0be60a1c32644c7895e0222262c3a9075e051a147c293051e17ea261c2a104850a36146869689830ea41d780cb028d05de1d683af054100f601e817688b710a4151440787ea101a214c24d028909c6138827507ff0eb41d4848a87fb093408a40b38226051203ec3fd0679011e1d583af00fa011c05943b3803e05720e9c41503a6006a1bac3dd05b2210c20e42ef87ea0f6408c82d9804a057210fc3870282087a120c42905b20c420c1c3750765054e02380f482670fbc0a94031806201cc04b4131887e078a07ac18308b60ff419640d38922084407a40a58702078c069843f01aa029207fc37d01fd03d61be834d07fe03fa052c455048100b601680310685017607a80a501ea04d409980f705dd016e02e805b00310466203847f097d03d608c80f5026112d622a84530b910cde1c2833705d912c62488464895f12e424c406b81d601ac09044ad81da03fa120c0ed04810196032824f01e620d2255c05301f9106622184628103106404081b2894f114c231449f81de127a252c49108c50b5e16b831087db0fb4168430785a20fa41834321864220ba106c061021905ae106816a834303c408a404380860682251c04100cd0396033801101c9109e1a88462840f1164103816a85ef0f4417b8427062111d6229847487bf01f41ef43ff887e0ffa080c0ed0201113e2298476853b04bc08e829c889b0fb416743c5889e0f14226449f851a0b4a16fc2df08c9125e102823e879300d4167402b805200ac1a142b7856e20da161c291105506d61d581b48407062c41d420182ae0f220a5c14b108105460a8820083ff05440ff41ab82a2080a0a7c14f035506be0a781ae85730ae4161415f8296057a249c4fd09450d4e28c83528923146428b448f8a4a1332246c4db0a1d11fe26d850088cf136c27a443d89f2127a20bc4f9092d103628684a687731484285435389ee0d4a0bbc14d02ed078e1c081e2869b1154411421f8752087a017c14f005d006e0ab801a867b055442242d185760b420b5c33d0879054e0a9816a82d3054c0b4418382aa060a1a4c3a9077106060aa818082ff05540bf417d82aa05f21a2c33b06910d0e19d8344859b0aec16642cf85760b3a189c3ab062506c60ab81b08367055c0d9431587560c52188c3ab06210cb61d6847e8007000c3904135875e04d2097c3af025d0cae1d7882482630ebc0984133875e04ca05cc38501710b9e14a832a8133055c04c403982aa00e209bc3af026d0afe178830680af101402b411b875e046a05cc3a9065a0ee202bc33b00ae0df405c8351069a040425684af0a2213f4276851d05ce119c15f843f0685029605280a700310d3e22a846281730cec1be8405017211941a7851b0a3a144427e84ed095e0b9c07e82bf01aa0d1205cc37d00ae101408080b908c9100609d819e825b0ea409d812c858f093407082c6824303ac09043ff81aa07ba1b9c3730c461204243839b0c620a5c31b43fb88ca14541fbc5290a4e11da1f5c45508c907ee1c183ea83270a2c22980eb06fa064c0fd43eb888e05ca1efc157107d0f5e07580fe877f014c08043bd8e961c9c0c4872c820714a427740fd82060d2c07e43bb842213821b9c26d0c3d078e19d81e281a70cec069436d858a0ac21a3c2890555099e1b98266832714a426e851509520abc232819302010c9619286b4845b03ac0fe4173867608b20b1c28301d60aac0b18172867f0a44169424186fa0902195c3af01f2047409b431786d60da412142fb85e20e4a120c0ff0172118a11fc23f06da0902169c82902410b1e0798111870604420cfc3af033d0a5e2298285033507660ec812082c3058415641d5852e07520f0c1d70a29059e143816703c10b1627384e48567)) (q (ReplayFast.packedGroup 6 0x15ba0e9c1d303550a0e1638171090e0a0c30842c787360b1a1a5c343089a07ba163c5950507035c1bc840505060a2c0b88487058219d41cd834a85070b1c15540ff850603fa1a5c2c101ae078c2028379050e16ea163c1fd069a1382143c45307f5074e141828b0b9906ae15087bc81af035c098c48702e1035e09880d70c7e09b40b840d78356035c160839b03a50a06143828b0b91074e0e985a883c70a2c2dd41d380c60e240e9817103f616ac03c82c6835718f40b8826d0263035c140813103560b0418981e30712018c0e982970d090c4e14b85dc83c705bc14181fd05561384248835307420e9421f869303c61a420d5c38900c606ac0b786888357074c33e413181ae0a040b882c1062604c41a581fb069d04c61c4806303a60e6c1ca83970b8617042df813103550c4e189839b0b9a01e42e2434f86ee0e541cd83970b8216f42df8131069d0d2e1cd816f072a171a189c0630712074c31c42df85160c4a140c28102e212041a5428181ae05c40fd811f09020a841b287bd049a0a0416f86a8869719ec1a5839b052e17421a5c2970d510a061cd83950b9d035e14088310afe0a040b8883101ae120c0c2868281af05c41be82811062120c1b285b100d6035406b834b0cbd0d9614586648697111c0af4329887e057a140c2810c7e05c413682810b020a041b2822c85030ca42be8329050205c41cd83950aea0e5c22381e30ae50ca616982c1073616ea163c39b072a176a160c48102e10a060b882c10b0a03ac24082810d510b060b8839b0ae20b4c24085d084e30fa41f381da82e3019432e83a700ca16ba06fc445040d01961b980df054a0f84239817104a20194145811f05461ef2032c0df054a0f84239817106e6092c245838b058e0e1c02f806506ea0b343df86690cc60b0433840df87c20e2c06f828082e305c41f0838b0c9603bc140417182e20f84133c28b03270abc0c7c32909b905c60c983af0716184c1f08373049a0e1c0b8828b08a60aac14084e10696088424887b7031e11920c9c3af07c20e2c2c180eb06fa04840c98271087e12a41eb80d50b36099c0af861c87d711cc152848a860f0c1c18240df81d6160a02fc05f01be04321f0c3af07160efe2428676877b0cc406d43af871619cc1cd85b907170e9c1cc838b0b6d0dc61b8841882e309340b843ad843604321c5c18507150e460f582ac828b092c0a2438d87760ac21c5c485074e16ea016c02d012d0b4e145845301d60b4a1b9c18506e6190a1bac32f06910dce3208485073218fa165c2cb01950d3e1a78515016220821b6c36d0a3d0d4e1a58426869b0d4425841ed8b2a07b42a5433f890a16ea16fc69908ae1a3a118c0f3049e044a117c35309220b7a10ec24f041906ae2298149067e14ac1a584a482bf0dfc0f7412186fa114c145812081ff0a2c32940398922084410e815f069a03fc067822f046210e406881ab093600e21b3c28b0ce90a46148869505161a72148c28305221a921b2c65b0506193a0bfc041015504862318515016204820bec43b08960f04230404b82fa05fc02580c286c70dfc0f7844d02990ba6174802b059d05e61ad8359048a07540bc41e1901a1f6c0c8873882f305e400c406783c2113a021c1a90086019a1aac3ef08950ca60eb844e86270a1c141868a831b133c0c68600856f002400580aa830b0a2c0c2827183ae09c2146c1eb05610a0614581fc83b30a2c0ec42718516113a11ec28502c20522101c37d08c907560ac815504890636141818c83a703cc1fe411581e601841278114836704d41ad834883630d5c1a4412f86520d241ab835b06260e44097418d85020a142fc4177839a0dd20b1c37d077d057e1be83ea82030df40804151847a0ada0a6c37f06850526142844e828b11740ea40d9823a04ba065c37f03b502ce05983bd031606443e240c585760f3c1e383830686076c070844a81671d2c3f681870fc902661688302808f15142a383d0804f0a942768026807305341014027804e13540bb86ee804f0ea41d783550432086c0f780270072011c14285ff072a17f2023c3ad07520ebc30483950c0d00e61d683a905160a0c34e83950d35009e1528271075a0ebc01c8027053e092c126860d075a011c1d683af013217940b186328133064c14b85e2808f15e414b857a804f00e410d820f0432085c152827107520ebc36e86cb0dda1bdc01380d107c2057c25d840d0daa051413c80fb06e6036201cc217007205dc36e80470dd6026406486d481330a942624047839206ec37a80990dcd00e606280b3008e00e415280cb0dd2072c37840cb875a0ea4238848a818b00e435940b3818a032c1d583af0166105435740b3818a0eac1d78415018a011c01c80cb054a0ea41d781490166051a0a4c2710362105c35f40c580721b4a023c04700720a941ff86ee808f09c402382a509d900e606584c1042e00e436286bf0d5e1aec0628149054a09c41d683a9075e13a41b9848a829307340e386c7085e1b0a062c2a507520ebc2144047875a0ebc02385e5050618ca023c28b050a178a01cc2a504e2130410b81510496093401c84d5071a0e2c10284e5008e09a201cc36306ca0ea41b383af06aa1b5423686dd018a052435580c7007206cc3754151842e1304152827106c60d941b3835502a20314146846d0dba1aac22d80390c1a) (ReplayFast.packedGroup 6 0x8ac00381b903f20274217842b090e093c15f801300220f141028225022605fc0cc807f022e0912009c1b9018e051c0a1836301c209f2003c129056a005c0638143007a051c150801308660edc03d8387056e079c13f842f0856121c0038073057e11341b1810701c200fc01b845108760d54082809f012e19fc00a80e710020c044034097855a137405881d7012e048c23b860a812f13740eb8477074619aa01fc25d007d01ce15b8073036e0bc404b4007856a031c0948147085610bc00b8143007a004c21983b700f6057c0658173020a041c003807300620bc40db4007857e0a8412c82a3056e0b3c28983d3000e1e043bd86ff0ec61df41fa801f03220b9408c815c800f02ac00387d70e3e1f6407382e50d0102ae39e8811101602ac1728280800f001c39d87390e6a1cdc17f840f0d0210140bb4007800e039c05f8568800f201c404880507ea064400382d902a61fa425b8441047606740ff87fc82a30ecc172811881cf0bfc0f088130e7220343ed82e505dd02ae3c1881505fe202a009c129056a005c15182a1018e00f42198143028e0edc03d8387056e079c13f80ab090e10ac0088235049a00dc0db8073060e05d4335844f0a5e0b14157867e802310ac0798013002200dc120803f067a09941224011885603cc00882b706d2054418882f902fe044c0d280e6802710ac21780f300f60adc0f9809d00260da40a8831105f205fc13e81a50461004e00982b7006e07541208307007e0d04166826507e6065412240ab82520ad40638147090e02ac0bac3a5073a16d2055c129018e0adc01e8433056a050c0a383b700f60fb413f81750155005e15a80c70252051c1db8143070e00f423d8037002d05d60f3842f090a0c84335817503d207cc315839f0c6907a630d839f0c3105d61d086a70d460de42028838815704a406382b7007a10cc15a8143028e0edc03d83ed085e0c842e9839f0ba901ee1c4842b02e900de1d5838f006d00fe188807b0089005e063847d00f600f423c804508fa031c09483b706220e3c01f40138026005c055417585ae05d417c817e834b088413581a503f101161d5835d061e0e4a00ac77b0efe0bf43bc401180220054055403f807e0be4055403f808a01241da83ab08f60dba005c03f001506b60f482e1035a13cc0fd400b80da002a097c37f025d07a61ed820c80cb11bc032416b88d605aa045c025095e08ba012c02505fe02ec04540b98392072c3ac409987ba0eca049c3bd01720262023c093079a0f3c1e583c7008e0e9c29941e383d6099a049c487012609b42a1839b0a6906be0ed8227068502561c684ac812714f40d784890a7e06bc29981e3090a0e9412c848705760254049827883c7121400683a5052e152204ac2970cd5003615d800d057a005c04a41af8a860e6c29940938666024c0f44169867204f406d4095865e0c0c18284210129054e20783dd0836210c1d941338ec61db40e1877e815f09841c940a383ba02ba005c40f014500260738009001504460708110807300e4270412b855e0eec0a9411786d20c42072c11704d102be1118132805300a4072407b825601ec0db80ae821701c418581e3035d028e1fc830b0146109424684a0806700cc110816881a30344085409d80e60272140c0bf0ad900e622a803884a3050403c41d381fa074c1a9423f827a067a069c0ed01a5076607581d882b7124c271415982b2055411f40d782b61f0c0c580d682b7056c0c880d6835703540af415782b2055c13440ad80fe02b20d4c1c50f8d0636314813f890a18b430f818d0bc2019c09f86230b3e0a5c310826d074e18aa0c6c4850c5a06140d4406783560dd4244848506b60dfc24386230c5a189c315806508a617841b8818d00cd00f60948414800f007c01e800702b908be1ee81cd05b10516078813b01b101f60a2807c809b01340c0422d80560d2a097c02b06c501f6097845d00fa0922106c2fd05c20ae20fdc30b063107a621083088297070c0a541e3814610f4265415386f60aca086c10d05d2036a09bc011002a02b207bc61103d218a2005c00b015903d607a815301ee04da0b9c38302e5074e06a8328836f0c4418a82db015504d609d80f1053a04d2097c45d065902a6054812e826b03c409d813482c30a240b081b68357189424383a30c5506a62448622831b09fc142832b0c4105c616f818c825f04f4097416b88b205aa0b7c3f709b904c6211830c81ff0eac17d40d78e861f840c387ea80bf094402f4079826201e432d839b01ad03be0f783450702144a06bc5af00f3035c03c817101de121c0b7839b0cf103be06b8283035201e408a8387073618fa06bc2c101ae01e414181a900c20944077817103f603fc243839b07421a4a07fc11f04da094407f40ef86f203bc22a88210e2208bc25941a982e2121c160807907360d9c1168580831f07343dd40ff822a0d64079820d0426130a03cc17100f20b1c14180d7090203fc13682810b86060e0c782aa81ff120403081f706f20b7408a824f043a0e0c388826d0b86078c143840305c606a43df803307e20b4203cc171090e01e416083130b9501e60b88283058e074c03080d706f2047c16080ff05be0a7c38985c300f20a1c172818309f6075c0a485c481ff0b1c14182c1049e047c07f81aa83a7047c128848103a50b1e16085bb05a6))) (q (q (ReplayFast.packedGroup 6 0x563f381c50ed1000621a8433085e10ac2448487076206e40fa81df03a207740008015003e032c2aa802f003a01663fc81910fa500be1d3856a803f1ec43d687570f3602fc0c88554802b06e400a80b90ac1005600a860f0ac202f405b876503221e1200ac561002a1ea405f8752802b007c3d58751002a1e5200fc2e5017e1d340c883d9012201d2000c1dd03a2077c0fa81b9086a10cc217842b07620034000801d0ff21f4c0c8807e803b00bc03880cb003a1f8c40d80930f11007601d801d0ed21e2c00f819105ca016403a401d80e2007403e849d092a119c036881d0fca0f7417f8411083901b61728093063e0bfc3f3402f8f621eb43ab879b00de02fc0494001801a10d4219842f08560ec4000806d005e132425c8095017a02dc3c387650f0a064404c406d801a10d4219842f076201b405280890e9a1d4c0c885528113007403780890932127425c849508ce035c3d7879707ba0bfc26c40d780ea0b943cc82ff063d02963a887950f5201bc049406d886610bc03680bf0e9a1d4c3aa819107aa0fd40a8406d886a10cc21787ab0ea21e543d4801583220052000c0b9000201b418580d70ebe1dc40c882e50149035e00e807d093a119c18e831b05ca0bfc3fb406d8f9a1fcc036876e80031e8c3d0879f0e9e0bfc00040cb817a02dc3c4407f8ff61e943ba87f500fe1f4a05cc0b90ede02f43a740b9816e02fc3cf40a58aae0c942ac406d80da024a007c3c10786003c0c040a18ac20256006854a811f196c00685b68043023c010408d83da16ba045c30b0b6500061ea80210116141c000827b0119024e00f84c700e9024625f847f080d022e048841f09b101f603680b7011101ce2d780618b5a0a142dd405f814216ca02ec223044203ba016c14d06fe0432013c33b0059006631f84890c7600361cd800d09020372006c0dd001a0064152802701d607f4145829104da1a12013c39b01260e6c013405b88be01ca013c0ed00fa120401380e30171009e03e8473001a035c006807d00c219240238111023a0a64234815701ea009c071839f00ba0cec04581e701ee043c1d286670726020417982f500b6017a045c019073e017419d845508d204741be800d05620254073808b09ba138406a843f02060e9410886670202029407f81ef0cc219b41ac82d505ca04c40f8407d80fa003406540ed873603b2071c0dd04ea0374240826f024103761cd80f88197193c14b867480330e6c00c818501c5024e00685ee803300342f7839b003101f600680ca8033042c049800d022206e406e81330246011c03e85410c9e052429782c50c7e0064089413388e60034152810f047a193c25e80ec81bb003406e81828223042c00682970c9e044400683ea822309bc0c6410f83d61592085c39b01c7038c24080f9801a0e9c33940ed801a18fa071c00d0ce9035e33a84810ce5032e15284bc81730a9413c409387361604006c00d07420172045c455010b0db4231403985120d1c0768038801b121c0064029805204ba010c3d509b100560e1801480270084009407f80da022a012c1cd0049017e234805e80eb007c03f406b8662024a012c06d004900c602880d6801b0e9c018800d01b60ce42b3405782e6086c08840318266003405a83a706fe0dd406d842d086a0cd4087805704d6121401880f880af04fc04380b8801b00340c28136801b0e9c006813b0be100b603a802c801b00341d3813700630a5c328400d801a042c09b806b074e17c2006c10b074e04cc09e8139001a19a4173837f0ace011c06f8085089201ec06580e300620b2433184a300ae0154309824b0dfd003608a800d01bd04e61d3864b026e042c1bf80d309c20d1a09bc3a7077d042e1d3858281f30e9433540df823a0dfc1d4833b040a03e414a810b007e11ac06f41218c860a5c31c406b86fa0484145843f035601aa099c3a70c8104a61b4845905ed00fe072845f007d00de079803682370dfc06984e104a902be13180ae8217042c0ac4117842608540af411588920b2a085c2190436057a02dc2090416016c0ab81170816042a072c34101ca0f42089c0f7054d0376144864881870a242af40c1854a0a2414985e6814f0dbc026c0c3009901f6142864e80c30a6c07c807d05cd017e14c811d04d101760898487074e19c2027c0530562056c0604019827204541ab821d049e0184079811b00be037402e8179003208ec053804e823f047c0a180648227044c33741238272067a08cc2890c8d01f6102846900f9045e0d382170345044e1cd85b4821f144c0d74049870e04ec078810e808b01241ae8393008a02b2058c0b10fe204cc0e087da82130e0c084822c821710241e841058826042a05cc10501721ee40e3875c820b1ed40c7875a802300440828113039a06a2089c76103861daa00ac06f002a08ba004c1370011041e03c85ea820b00443ea87ef03821dda073c36d08c9022e0e6808a816304cc0e281cd0f9102ae06583c902bd025e332828b0bd901fe1ec819102b901ee22481ee80e705ec123403f8186092201ec3e507c6076a01bc24d0225005e1af836109a1005625b84eb029d004e05e8012801702ec005401385fa06b2008c011038e072c0de87d0802300443b381bb0ee500460df81c90ebd001e09480c7007a0ad415b84330286051c1c383b700f6005c15082a301e6) (ReplayFast.packedGroup 6 0x384018c39f0b6900be22981710335008600680a1003a00dc070839f0b22078c2d2401d801a163c010826680230ed41db800d000212142448487003a004400d826b0b76009600682970b59008e2438016802304f4006827d04f2001400b801f0aa2169c29b828d09c2008c173839f0bb6037c01e827100f6045421b8221010e0f7c0084023892212d42e4837101a6176a00fc13d001a007c2cf81eb01410086006854d03d6168200fc197073e114c00682b109ba13840eb849108ea080c2118403008e10dc2d585b504e2037a00ec485001a000c2dd400f801a16ea001c00d0026060a000c015001a000421a81e7090a12242438003018e07d406d8279007e08fc25a85bb001a16e41cf811902de0aa2003c387009208640d04003801a000404f8435086610bc21581e7090a1224243800301f6007400380db003e0ac42708211001609e40dc81f303a200cc02984ab009e1c6c38c87170e2a1c3c01182ff00de0082005c00d04b2067c0074007890e122424281e7086a000c07d801d001a00040238433085e0ea400383b5024a049c15884e10922084400581f3004a16742a885df0956058c06a835106a60dc421f815f0bb50096006801b04d601840c9401b801a16a200bc00d0b71002e006827904fa16ec12c81f903ce0ac4270821109220df400684a7087e028401c800b040a092c0b580171066125c18b805b01ca065417683c307e608a400d80d5006a03f404e80550162168a00ec1430049000e21a8485000600141c3813b0691004e145858a8007079c00e40018912121c009800103e607dc21a843303ce1214244848704f2000c0a2801d801a16ec00682670b15000e00e802503660364173827f06b603a41b582ed0006013200fc00d003e153a001c00302560012012c00d000a00942ef80650b25009600681d90b15007612c800d02860b9c002800f801600e42dd400b801a16aa002c00d0add000e00685510186064a000c015001a121c2448485085610bc21984350002002c0f3801d076a000c002859d0326058414582850b2e161c1738598800b07e40ef800d00b21d0c38587030176152a001c00d00160ea4191859505da0d741b4836b001a07e405381dd0166003c0458729000a000a00ec033003a016438b401d870a0d22007c00f0e1500562448487002719741d385ae801f1c1c0c48704801707d4005816d05d609f410b8737001e0164019400f8096183a005c1f504f2003c009800b0065004e0fa87490e461d2c3a1870b0616004c064813f039a1c0a009c00d002616ca005c1f500160162009c1b10369002e1d48385066e0dac1b4835d014e02cc00980c9001604fa009c0d9007d003e13c86230026003c30740138c461d2439181cd00ee1c0a007c04b07520e1419b836b06d20d7405380b3001e0324005c01303121c94382800300161bea009c6fd0e3a0734395400f81b2041a000c435086610bc2158489090e000400a800f02da0bac13e8033042e0164402880f0f4e20340098802801f000424481f9002a00cc00e8001086a10cc217842b0912121c01780b30fca206c3d8880f103a09e413e82590432083c10d87b30ffe207c06884d7033a09ec25b802502961e2c3fc80c9001d00be05a801d002a000421a8433085e122424383a904f200c4064813f007600ba018c0cd00d620643f08031001e1fcc0e1806680d701ac03a806680d7036c006830b007e02a42eb839f0bb100fe00680790b1500ee12c803f007601aa00ec015003a00ce0068594803b000424481f90322005421a843308561214244801d01661f7437187e300660b9403687df012e04f40d9406d84660a3c09a8256803b064400a84350866007401886df00660166202804d801a16c2019c3a9070a0cdc1b5804c803b06440c58015000210d4172801d090a12241d4806d0f1e1e441c28387076a095c11980330f25007605a84350856079c2428489090e0ea41d8830b063a13c41dc849f003a01c409e8279012e0162038c13f019a020c0e7848f09be0aa413f80338366025a00ec00d064616ca00ac0010912121c00a80330146057c0384015891210d4243801d002a01de06480db00e101d63cb87af030e070c3ce800f0f4101c632e839f0cb1012e2028654802b007405a8015000212243118435086610bc2158487075203341da82790c1e0964025806b007e00ec017c02f0fc100fe01f8796807700ec082406b80e201d40e687f70df201aa03ac6b900d61dc2038c6e10f9e01ae04080ae80970ea40c8818b00da01ac01886df00961f5a035c2e500d501b635e878f0f22012e0258239046e029a035c30b0caa0c8c32b405980b2020412d826304c21b6c1c940598f921f0414787ca807f1d4c0e687ae805f20640e68784802b00042448435086610ac2438015014605b4175803302be09f410b8809101e0b9440b869f08861a8200ac01d000210d4219842f0856122424380150192036c01f80b3005e0164007c0770102003c100806b013500be311802f103a070c3f2403f8c2e0e7c30a402f83221f8c17288310ca9005600e80010912188c2158435008e10cc2178487075203341da827904fa0054307802f103a1f940e6878a805f02cc0c881550dc61f4c3ee804b001e096c131826104be086c11b8207007d005600a81c303821e3200fc39f0ac50076000848903f1)) (q (ReplayFast.packedGroup 4 0x121c00b8015001a121400380090aee12240008051073e176c03982ab09c2124410881d3019d00260128014800f121c2448277002a003c2428015001a16ec243848904ee00040058251000e0e7c004400b802a00342d68453004e121c2448277049a03cc2428015001a0e7c00580c502e6045c02b8449076e08f4150808d0486016c2a5800d0b1614c4161812900bd00461bf80db06ea0042013c485002a003401380250b91009e0138015001a121401685770b9a0e7c08d85da805b065c00a4027804e0054244848704ee003e007802b801a00c2013c015090a00342d5800d032e164c0b385cc802301741bf800100560cd421a8431025e01a410c8042801f03c409d8056801700342da40078282087c0318109000d0026301800d0b21001e1c380e100f600b2000c015090e122424280010022002c00b838706ea0ea4019833506720c9c216800f000e03c402481a104ee09f419581450802047412d825d0012094c013804503ca1adc0b2817d0155003e032800d001e163407083ad02e500ce00680db001e001c1cf85c0801f0194010400b890a003c24384850022005c0058065001a162a017c065065e036c010800b804a002c0024021801a0e7c2c84011801a12142448487076a00440a0813b003616ec0068017032e0084135802f006e) (q (ReplayFast.packedGroup 3 0x400a816900550006000800580460052000c00100360052000c00b000e003c0cf83b5076e00242298015001a1224000805104d600141be839f003e079c158808509c210fc10880fd01aa057c2da400f80120054244811f090a00040a18021005e036c008800e8017114c00a800b0335003e19a80288017005400682890b55002600a800d090e16e400a801b000e002400a800d091209ac050800b089e14bc16283910b3d002e200800d00250026003801500020ea4004839f001604ec08e812d028a0974020800f0676036c1c983270159003e00685c08017114c060819a8013001c00a826b001e065c00e4007802a) (ReplayFast.packedGroup 2 0x400180010b51000e1cd801880030004002800304e6023a002c0050012001c00681830b7500260018007001a09b4030400780060e6c13985ae800b1204001c003000219cc26d8003873200041d385b680030054000800d067d000600a8003000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12249 : (runProg 6 (evenMask 217) (s12249,get4 s12249 0) p12249).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h26 h28 h30 h46 h60 h64 h78 h87 h94 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s12249 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z7748 u28 28),(R u1 Z4 1),(R u1 Z4 1)⟩,(R Z1278 u26 26),(R u113 Z2617 113),Z5267⟩,⟨(R u65 Z239 65),Z1573,(R u128 (R u120 Z3292 120) 128),(R Z5617 u26 26)⟩,⟨(R (R Z590 u16 16) u28 28),Z1962,Z3800,Z6725⟩,⟨(R Z985 u87 87),(R u107 Z2270 107),(R (R Z4974 u23 23) u87 87),(R Z6998 u28 28)⟩⟩,⟨⟨(R u1 Z39 1),(R u94 Z1350 94),(R u120 Z2776 120),(R (R Z5420 u23 23) u87 87)⟩,⟨Z309,(R Z1622 u87 87),Z3390,Z5759⟩,⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R u120 Z2078 120),Z3866,Z6787⟩,⟨Z1037,(R u46 (R u45 Z2336 45) 46),(R Z5090 u78 78),Z7102⟩⟩,⟨⟨(R u65 Z115 65),Z1408,(R u60 Z2947 60),(R (R (R Z5519 u23 23) u26 26) u87 87)⟩,⟨(R Z374 u16 16),Z1742,Z3498,Z6120⟩,⟨Z821,Z2201,(R (R Z4402 u23 23) u87 87),Z6863⟩,⟨Z1101,(R u113 Z2506 113),(R (R Z5121 u26 26) u78 78),Z7398⟩⟩,⟨⟨Z184,(R u94 Z1500 94),(R Z3047 u124 124),(R (R Z5554 u23 23) u87 87)⟩,⟨Z501,Z1850,Z3616,Z6330⟩,⟨Z920,(R u107 Z2234 107),(R (R Z4816 u23 23) u87 87),Z6934⟩,⟨(R u94 Z1138 94),(R u49 Z2531 49),(R (R Z5208 u23 23) u87 87),Z7474⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z7756 u28 28),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1286,(R u120 Z2661 120),Z5306⟩,⟨Z268,Z1579,(R u128 (R u120 Z3310 120) 128),Z5658⟩,⟨Z605,(R Z1995 u110 110),Z3817,Z6742⟩,⟨Z993,(R u107 Z2277 107),(R Z5058 u78 78),Z7024⟩⟩,⟨⟨(R u65 Z63 65),Z1357,(R u120 Z2819 120),(R (R Z5426 u23 23) u87 87)⟩,⟨Z335,(R (R (R Z1647 u28 28) u30 30) u64 64),Z3432,Z5810⟩,⟨Z758,Z2084,Z3881,Z6800⟩,⟨Z1041,(R u109 (R u107 Z2409 107) 109),(R (R (R (R Z5102 u23 23) u26 26) u78 78) u87 87),Z7158⟩⟩,⟨⟨(R u65 Z127 65),Z1412,Z2992,(R (R Z5527 u23 23) u87 87)⟩,⟨Z393,Z1771,Z3521,(R Z6172 u16 16)⟩,⟨Z828,(R Z2206 u110 110),Z4648,Z6874⟩,⟨Z1108,(R u113 Z2511 113),(R Z5137 u78 78),(R Z7413 u28 28)⟩⟩,⟨⟨Z192,Z1518,(R u109 Z3147 109),(R (R Z5564 u23 23) u87 87)⟩,⟨Z512,Z1876,Z3632,(R Z6456 u28 28)⟩,⟨Z930,(R u107 Z2238 107),(R Z4830 u26 26),Z6943⟩,⟨Z1212,(R u113 Z2554 113),(R (R Z5224 u23 23) u87 87),(R Z7525 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7761 u28 28),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1335,(R u49 Z2688 49),(R (R Z5335 u23 23) u87 87)⟩,⟨Z273,Z1588,Z3322,Z5682⟩,⟨Z614,Z2043,Z3830,(R (R Z6769 u16 16) u28 28)⟩,⟨Z1005,(R u109 Z2326 109),(R Z5067 u78 78),(R Z7072 u28 28)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1385 u28 28),(R u128 (R u120 Z2883 120) 128),Z5459⟩,⟨(R Z351 u87 87),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z3460,(R Z6040 u16 16)⟩,⟨Z773,Z2090,(R (R (R Z4134 u23 23) u78 78) u87 87),Z6823⟩,⟨(R Z1090 u87 87),Z2435,(R (R (R Z5106 u23 23) u78 78) u87 87),Z7164⟩⟩,⟨⟨Z141,Z1453,Z2999,(R (R Z5540 u23 23) u87 87)⟩,⟨(R u1 Z414 1),Z1781,Z3553,(R Z6252 u16 16)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u43 Z2224 43),(R Z4767 u78 78),Z6895⟩,⟨(R u94 Z1123 94),(R u113 Z2521 113),(R Z5164 u78 78),Z7419⟩⟩,⟨⟨(R u1 Z206 1),(R u94 Z1556 94),(R u128 (R u94 Z3199 94) 128),(R (R Z5575 u23 23) u87 87)⟩,⟨(R u107 Z545 107),(R u109 Z1918 109),Z3689,(R Z6556 u28 28)⟩,⟨Z934,(R u60 (R u43 Z2245 43) 60),(R Z4912 u78 78),Z6966⟩,⟨(R (R Z1224 u23 23) u56 56),(R u113 Z2558 113),(R (R Z5233 u23 23) u87 87),(R Z7593 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z7833,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u94 Z1345 94),(R u113 Z2726 113),Z5391⟩,⟨(R Z297 u78 78),Z1614,Z3375,Z5720⟩,⟨(R u109 Z657 109),(R Z2072 u56 56),Z3861,(R Z6775 u16 16)⟩,⟨Z1021,(R u46 (R u45 Z2332 45) 46),(R Z5077 u78 78),Z7078⟩⟩,⟨⟨Z88,Z1395,(R u49 Z2902 49),(R (R (R Z5510 u23 23) u26 26) u87 87)⟩,⟨Z356,(R u49 (R u1 Z1688 1) 49),Z3491,Z6082⟩,⟨Z808,(R u120 Z2095 120),Z4338,(R Z6844 u28 28)⟩,⟨Z1095,(R Z2483 u110 110),(R (R (R Z5113 u23 23) u78 78) u87 87),(R Z7303 u16 16)⟩⟩,⟨⟨Z164,Z1466,(R u107 Z3041 107),(R (R Z5545 u23 23) u87 87)⟩,⟨(R Z480 u26 26),(R u107 Z1827 107),Z3575,(R Z6288 u16 16)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u107 Z2229 107),Z4792,(R Z6917 u16 16)⟩,⟨Z1128,(R u49 Z2526 49),(R Z5176 u78 78),(R Z7448 u28 28)⟩⟩,⟨⟨(R u65 Z227 65),(R u94 (R Z1569 u78 78) 94),(R u128 Z3241 128),(R Z5593 u26 26)⟩,⟨(R u107 Z557 107),(R u109 Z1931 109),Z3756,Z6674⟩,⟨Z970,(R u60 (R u43 Z2250 43) 60),Z4955,(R Z6994 u28 28)⟩,⟨(R Z1248 u87 87),(R u49 Z2588 49),Z5257,Z7624⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z7749 u28 28),(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z1279 u26 26),Z2628,Z5271⟩,⟨Z247,Z1575,(R u128 Z3293 128),(R Z5624 u26 26)⟩,⟨(R (R Z591 u16 16) u28 28),(R Z1990 u110 110),Z3810,Z6726⟩,⟨(R Z988 u87 87),(R u107 Z2272 107),(R (R Z4977 u23 23) u87 87),(R Z6999 u28 28)⟩⟩,⟨⟨(R u1 Z40 1),(R u94 Z1351 94),Z2787,(R (R Z5421 u23 23) u87 87)⟩,⟨(R Z323 u23 23),(R Z1623 u87 87),Z3397,Z5762⟩,⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z2080,Z3868,Z6788⟩,⟨Z1038,(R u46 (R u45 Z2337 45) 46),(R Z5093 u78 78),Z7103⟩⟩,⟨⟨(R u65 Z117 65),Z1409,(R u60 Z2958 60),(R (R (R Z5520 u23 23) u26 26) u87 87)⟩,⟨Z382,Z1754,Z3500,Z6124⟩,⟨(R Z824 u78 78),(R Z2202 u110 110),(R (R Z4404 u23 23) u87 87),Z6869⟩,⟨Z1102,(R u113 Z2507 113),(R (R Z5126 u26 26) u78 78),Z7405⟩⟩,⟨⟨Z185,(R u94 Z1501 94),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R Z5557 u23 23) u87 87)⟩,⟨Z505,Z1853,Z3618,Z6338⟩,⟨Z921,(R u107 Z2235 107),(R (R Z4820 u23 23) u87 87),(R Z6936 u28 28)⟩,⟨(R u94 Z1139 94),(R u113 Z2550 113),Z5211,Z7476⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z7757 u28 28),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1287,(R u120 Z2667 120),Z5312⟩,⟨Z270,Z1582,(R u128 (R Z3313 u124 124) 128),Z5662⟩,⟨Z608,Z2006,Z3818,Z6743⟩,⟨Z999,(R u109 Z2320 109),(R (R (R Z5059 u23 23) u78 78) u87 87),Z7028⟩⟩,⟨⟨(R u65 Z65 65),Z1360,(R u128 (R u120 Z2875 120) 128),(R (R Z5429 u23 23) u87 87)⟩,⟨(R Z347 u87 87),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z3434,Z6000⟩,⟨Z764,(R u120 Z2085 120),Z3883,Z6802⟩,⟨(R Z1065 u23 23),(R u109 (R u107 Z2419 107) 109),(R (R (R Z5103 u23 23) u78 78) u87 87),Z7159⟩⟩,⟨⟨(R u65 Z128 65),Z1441,(R Z2994 u124 124),(R (R Z5530 u23 23) u87 87)⟩,⟨Z396,Z1774,Z3524,Z6204⟩,⟨(R u49 (R u1 Z840 1) 49),(R u43 Z2214 43),(R (R (R Z4754 u23 23) u78 78) u87 87),Z6875⟩,⟨Z1111,(R u113 Z2513 113),(R Z5143 u78 78),Z7415⟩⟩,⟨⟨Z193,(R u94 Z1550 94),(R u109 Z3150 109),(R (R Z5565 u23 23) u87 87)⟩,⟨(R u43 Z519 43),Z1886,Z3635,Z6464⟩,⟨Z931,(R u107 Z2239 107),Z4866,Z6959⟩,⟨Z1215,(R u113 Z2555 113),(R (R Z5225 u23 23) u87 87),Z7552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7763 u28 28),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u94 Z1339 94),(R u49 Z2694 49),(R (R Z5338 u23 23) u87 87)⟩,⟨Z289,Z1591,Z3324,Z5693⟩,⟨Z615,Z2044,Z3854,(R Z6771 u16 16)⟩,⟨Z1008,(R (R u109 Z2328 109) u110 110),(R Z5072 u78 78),Z7074⟩⟩,⟨⟨(R u65 Z69 65),Z1391,(R u128 (R u120 Z2884 120) 128),Z5463⟩,⟨(R Z352 u87 87),(R u128 Z1658 128),Z3463,(R Z6064 u28 28)⟩,⟨Z774,(R u120 Z2091 120),(R (R (R Z4136 u23 23) u78 78) u87 87),Z6833⟩,⟨(R Z1091 u87 87),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z5108 u23 23) u78 78) u87 87),Z7284⟩⟩,⟨⟨Z158,(R Z1461 u124 124),(R u60 (R u43 Z3005 43) 60),(R (R Z5541 u23 23) u87 87)⟩,⟨Z455,Z1782,Z3555,(R (R Z6256 u16 16) u28 28)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R Z4785 u23 23) u87 87),Z6896⟩,⟨Z1125,Z2522,(R Z5166 u78 78),Z7420⟩⟩,⟨⟨(R u65 Z221 65),(R u94 Z1558 94),Z3211,(R (R Z5579 u23 23) u87 87)⟩,⟨(R u107 Z548 107),(R u109 Z1924 109),Z3691,Z6612⟩,⟨(R Z958 u23 23),(R u43 Z2246 43),(R Z4913 u78 78),Z6967⟩,⟨(R u120 Z1240 120),Z2574,(R (R Z5234 u23 23) u87 87),Z7618⟩⟩⟩,⟨⟨⟨⟨Z35,Z7834,Z35,Z35⟩,(R u94 Z1346 94),(R Z2756 u56 56),Z5395⟩,⟨(R Z298 u78 78),Z1617,Z3378,Z5742⟩,⟨(R u109 Z659 109),(R Z2073 u56 56),Z3862,(R Z6776 u16 16)⟩,⟨Z1022,(R u46 (R u45 Z2333 45) 46),(R Z5086 u78 78),Z7079⟩⟩,⟨⟨(R u1 Z89 1),Z1397,(R u113 Z2921 113),(R (R (R Z5511 u23 23) u26 26) u87 87)⟩,⟨Z357,(R u113 (R u65 Z1714 65) 113),Z3493,(R Z6108 u16 16)⟩,⟨Z810,(R u109 (R u107 Z2129 107) 109),(R (R (R Z4372 u23 23) u26 26) u87 87),(R Z6845 u28 28)⟩,⟨Z1096,(R u49 Z2492 49),(R (R (R Z5114 u23 23) u78 78) u87 87),(R Z7339 u16 16)⟩⟩,⟨⟨Z173,(R u94 Z1494 94),(R u107 Z3042 107),(R (R Z5546 u23 23) u87 87)⟩,⟨(R Z484 u26 26),(R u107 Z1828 107),Z3613,Z6318⟩,⟨Z883,(R u107 Z2230 107),Z4805,(R Z6920 u16 16)⟩,⟨Z1131,(R u49 Z2528 49),(R Z5182 u78 78),(R Z7449 u28 28)⟩⟩,⟨⟨(R u65 Z231 65),(R u94 (R Z1570 u78 78) 94),(R u128 Z3244 128),(R Z5599 u26 26)⟩,⟨Z565,Z1943,Z3758,Z6716⟩,⟨Z971,(R u43 Z2251 43),Z4965,(R Z6995 u28 28)⟩,⟨Z1254,(R u113 Z2605 113),Z5258,Z7627⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z7754 u28 28),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1281,(R u60 Z2648 60),Z5276⟩,⟨Z262,Z1576,(R u128 (R u120 Z3298 120) 128),(R Z5646 u26 26)⟩,⟨Z602,(R Z1991 u110 110),Z3813,Z6733⟩,⟨Z989,(R u107 Z2273 107),Z5024,Z7022⟩⟩,⟨⟨(R u1 Z41 1),(R u94 Z1352 94),(R (R Z2810 u23 23) u56 56),(R (R Z5423 u23 23) u87 87)⟩,⟨Z328,Z1625,Z3412,Z5782⟩,⟨Z752,(R u120 Z2081 120),Z3875,Z6789⟩,⟨Z1039,(R u46 (R u45 Z2338 45) 46),(R Z5096 u78 78),Z7104⟩⟩,⟨⟨(R u65 Z125 65),Z1410,Z2982,(R (R Z5522 u23 23) u87 87)⟩,⟨Z384,Z1756,Z3517,Z6140⟩,⟨(R Z826 u78 78),(R Z2203 u110 110),(R (R Z4414 u23 23) u87 87),Z6870⟩,⟨Z1105,(R u113 Z2508 113),(R Z5127 u78 78),Z7408⟩⟩,⟨⟨Z187,Z1505,(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R Z5558 u23 23) u87 87)⟩,⟨(R Z506 u78 78),Z1856,Z3619,Z6372⟩,⟨Z922,(R u107 Z2236 107),(R (R Z4821 u23 23) u87 87),Z6940⟩,⟨Z1144,(R u113 Z2551 113),Z5221,Z7480⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7759 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1293,Z2681,(R (R Z5313 u23 23) u87 87)⟩,⟨Z271,Z1584,Z3318,Z5671⟩,⟨Z612,(R (R Z2017 u37 37) u47 47),Z3823,Z6758⟩,⟨Z1001,(R u109 Z2321 109),(R (R Z5060 u26 26) u78 78),Z7031⟩⟩,⟨⟨(R u65 Z66 65),Z1371,(R u128 (R u120 Z2880 120) 128),(R (R Z5430 u23 23) u87 87)⟩,⟨(R Z349 u87 87),(R (R (R Z1649 u16 16) u30 30) u64 64),Z3436,Z6006⟩,⟨Z767,Z2086,Z3885,Z6803⟩,⟨Z1067,(R u109 (R u107 Z2420 107) 109),(R (R (R Z5104 u23 23) u78 78) u87 87),Z7160⟩⟩,⟨⟨(R u65 Z130 65),Z1442,(R Z2995 u124 124),(R (R Z5531 u23 23) u87 87)⟩,⟨Z401,Z1779,Z3528,(R Z6236 u16 16)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u43 Z2222 43),(R Z4756 u78 78),Z6886⟩,⟨Z1114,(R u113 Z2516 113),(R Z5147 u78 78),Z7417⟩⟩,⟨⟨(R u1 Z195 1),(R u94 Z1552 94),(R u109 Z3151 109),(R (R Z5567 u23 23) u87 87)⟩,⟨(R u43 Z522 43),Z1888,Z3656,Z6504⟩,⟨Z932,(R u107 Z2240 107),Z4868,(R Z6961 u28 28)⟩,⟨Z1218,(R u113 Z2556 113),(R (R Z5226 u23 23) u87 87),Z7558⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7764 u28 28),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u94 Z1340 94),(R u113 Z2714 113),Z5376⟩,⟨(R Z294 u78 78),Z1610,Z3328,Z5712⟩,⟨Z616,Z2046,Z3858,(R Z6773 u16 16)⟩,⟨Z1016,(R u46 (R u45 Z2330 45) 46),(R (R (R Z5074 u23 23) u78 78) u87 87),Z7076⟩⟩,⟨⟨(R u65 Z70 65),Z1393,(R u128 (R u120 Z2886 120) 128),Z5482⟩,⟨Z353,Z1659,Z3465,Z6070⟩,⟨Z775,(R u120 Z2092 120),(R (R Z4140 u26 26) u78 78),(R Z6842 u28 28)⟩,⟨Z1093,(R u128 Z2480 128),(R (R (R Z5109 u23 23) u78 78) u87 87),(R Z7295 u16 16)⟩⟩,⟨⟨Z159,(R Z1462 u124 124),(R u60 (R u43 Z3009 43) 60),(R (R Z5542 u23 23) u87 87)⟩,⟨Z459,(R u43 Z1789 43),Z3559,(R Z6264 u16 16)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u107 Z2227 107),Z4789,Z6897⟩,⟨(R u94 Z1126 94),(R u49 Z2523 49),(R Z5170 u78 78),Z7430⟩⟩,⟨⟨(R u65 Z225 65),(R u94 Z1563 94),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z5580 u23 23) u87 87)⟩,⟨(R u107 Z551 107),(R u109 Z1925 109),Z3696,Z6616⟩,⟨(R Z959 u23 23),(R u43 Z2247 43),(R Z4915 u78 78),Z6968⟩,⟨(R u120 Z1243 120),(R u49 Z2576 49),Z5247,Z7620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z7843,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1347,(R Z2757 u56 56),Z5406⟩,⟨(R Z299 u78 78),(R Z1620 u87 87),Z3380,Z5746⟩,⟨(R u109 Z660 109),(R Z2074 u56 56),Z3863,Z6779⟩,⟨Z1026,(R u46 (R u45 Z2334 45) 46),(R Z5087 u78 78),Z7090⟩⟩,⟨⟨(R u1 Z91 1),Z1404,Z2942,(R (R (R Z5512 u23 23) u26 26) u87 87)⟩,⟨Z360,(R u113 (R u65 Z1723 65) 113),Z3495,Z6110⟩,⟨Z812,(R u109 (R u107 Z2140 107) 109),(R (R Z4380 u23 23) u87 87),(R Z6846 u28 28)⟩,⟨Z1098,(R u49 Z2499 49),(R (R Z5115 u26 26) u78 78),(R (R Z7354 u16 16) u28 28)⟩⟩,⟨⟨Z179,(R u94 Z1496 94),(R u107 Z3044 107),(R (R Z5549 u23 23) u87 87)⟩,⟨Z488,Z1837,Z3614,Z6320⟩,⟨Z906,(R u107 Z2232 107),(R (R (R Z4813 u23 23) u26 26) u87 87),(R Z6928 u16 16)⟩,⟨(R u94 Z1132 94),(R u49 Z2529 49),(R Z5186 u78 78),(R Z7450 u28 28)⟩⟩,⟨⟨(R u65 Z232 65),(R u94 (R Z1571 u78 78) 94),(R u128 Z3246 128),(R Z5603 u26 26)⟩,⟨(R (R Z586 u16 16) u28 28),Z1955,Z3763,Z6717⟩,⟨(R Z983 u87 87),(R u60 (R u43 Z2252 43) 60),(R (R (R Z4966 u23 23) u26 26) u87 87),(R Z6996 u28 28)⟩,⟨(R Z1275 u26 26),(R u113 Z2614 113),Z5262,(R Z7691 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z7755 u28 28),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1284,(R Z2651 u56 56),Z5302⟩,⟨Z267,Z1578,(R u128 (R u120 Z3304 120) 128),Z5653⟩,⟨Z603,(R Z1993 u110 110),Z3816,Z6734⟩,⟨Z992,(R u107 Z2275 107),(R Z5057 u78 78),Z7023⟩⟩,⟨⟨(R u1 Z43 1),Z1353,(R u120 Z2816 120),(R (R Z5425 u23 23) u87 87)⟩,⟨Z331,(R (R (R Z1646 u16 16) u28 28) u30 30),Z3417,Z5790⟩,⟨Z755,(R u120 Z2083 120),Z3880,Z6790⟩,⟨Z1040,(R u46 (R u45 Z2339 45) 46),(R Z5101 u78 78),(R Z7132 u28 28)⟩⟩,⟨⟨(R u65 Z126 65),Z1411,Z2991,(R (R Z5526 u23 23) u87 87)⟩,⟨Z387,Z1768,Z3519,Z6156⟩,⟨(R Z827 u78 78),(R Z2204 u110 110),(R (R Z4416 u23 23) u87 87),Z6872⟩,⟨Z1107,(R u113 Z2509 113),(R Z5132 u78 78),Z7411⟩⟩,⟨⟨Z189,Z1506,(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R Z5561 u23 23) u87 87)⟩,⟨(R Z510 u78 78),Z1861,Z3620,Z6420⟩,⟨Z929,(R u107 Z2237 107),(R (R Z4824 u23 23) u87 87),Z6942⟩,⟨Z1201,(R u113 Z2553 113),(R (R Z5223 u23 23) u87 87),Z7483⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7760 u28 28),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u94 Z1334 94),(R u49 Z2682 49),(R (R Z5330 u23 23) u87 87)⟩,⟨Z272,Z1585,Z3320,Z5675⟩,⟨Z613,Z2035,Z3825,(R Z6766 u16 16)⟩,⟨Z1002,(R u109 Z2322 109),(R Z5061 u78 78),Z7068⟩⟩,⟨⟨(R u65 Z67 65),(R Z1383 u28 28),(R u128 (R u120 Z2881 120) 128),(R Z5435 u26 26)⟩,⟨(R Z350 u87 87),(R (R (R Z1650 u16 16) u28 28) u64 64),Z3437,Z6032⟩,⟨Z772,(R u120 Z2089 120),Z3886,Z6812⟩,⟨(R Z1068 u23 23),(R u109 (R u107 Z2421 107) 109),(R (R (R Z5105 u23 23) u78 78) u87 87),Z7163⟩⟩,⟨⟨Z139,Z1447,(R Z2998 u124 124),(R (R Z5537 u23 23) u87 87)⟩,⟨Z402,Z1780,Z3545,(R Z6248 u16 16)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u43 Z2223 43),(R Z4766 u78 78),Z6888⟩,⟨(R Z1116 u30 30),(R u113 Z2518 113),(R Z5159 u78 78),Z7418⟩⟩,⟨⟨(R u1 Z200 1),(R u94 Z1554 94),Z3158,(R (R Z5572 u23 23) u87 87)⟩,⟨(R u43 Z531 43),Z1889,Z3680,(R Z6540 u28 28)⟩,⟨Z933,(R u107 Z2241 107),(R (R (R Z4907 u23 23) u78 78) u87 87),Z6965⟩,⟨(R (R Z1223 u23 23) u56 56),(R u113 Z2557 113),(R (R Z5230 u23 23) u87 87),Z7574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7766 u28 28),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u94 Z1344 94),(R u113 Z2720 113),Z5380⟩,⟨(R Z295 u78 78),Z1611,Z3357,Z5716⟩,⟨Z617,Z2047,Z3860,(R Z6774 u16 16)⟩,⟨Z1017,(R u46 (R u45 Z2331 45) 46),(R Z5076 u78 78),Z7077⟩⟩,⟨⟨(R u65 Z71 65),Z1394,(R u120 Z2889 120),Z5502⟩,⟨Z354,(R u128 Z1660 128),Z3488,Z6072⟩,⟨Z776,Z2093,(R Z4188 u78 78),(R Z6843 u28 28)⟩,⟨(R Z1094 u87 87),(R u128 Z2481 128),(R (R (R Z5110 u23 23) u78 78) u87 87),(R (R Z7297 u16 16) u28 28)⟩⟩,⟨⟨Z161,(R Z1464 u124 124),(R u43 Z3018 43),(R (R Z5544 u23 23) u87 87)⟩,⟨Z472,(R u107 Z1815 107),Z3560,(R Z6280 u16 16)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u107 Z2228 107),Z4790,Z6898⟩,⟨Z1127,(R u49 Z2524 49),(R Z5172 u78 78),(R Z7447 u28 28)⟩⟩,⟨⟨(R u65 Z226 65),(R u94 (R Z1568 u78 78) 94),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z5586 u23 23) u87 87)⟩,⟨(R u107 Z556 107),(R u109 Z1930 109),Z3719,Z6624⟩,⟨Z960,(R u60 (R u43 Z2248 43) 60),(R Z4920 u78 78),Z6978⟩,⟨(R u120 Z1246 120),(R u49 Z2579 49),Z5248,Z7623⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z7846,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1348,Z2759,(R (R (R Z5418 u23 23) u26 26) u87 87)⟩,⟨Z300,Z1621,Z3388,Z5755⟩,⟨Z724,(R Z2075 u56 56),Z3864,(R Z6783 u28 28)⟩,⟨Z1030,(R u46 (R u45 Z2335 45) 46),(R (R (R Z5088 u23 23) u78 78) u87 87),Z7101⟩⟩,⟨⟨(R u1 Z100 1),Z1407,Z2946,(R (R (R Z5516 u23 23) u26 26) u87 87)⟩,⟨Z366,Z1731,Z3496,Z6112⟩,⟨Z813,Z2175,(R (R Z4384 u23 23) u87 87),Z6857⟩,⟨Z1099,(R u49 Z2505 49),(R (R Z5119 u26 26) u78 78),(R (R Z7355 u16 16) u28 28)⟩⟩,⟨⟨Z181,(R u94 Z1497 94),(R u107 Z3045 107),(R (R Z5553 u23 23) u87 87)⟩,⟨Z499,Z1847,Z3615,Z6326⟩,⟨(R Z908 u26 26),(R u107 Z2233 107),(R (R Z4814 u23 23) u87 87),Z6933⟩,⟨(R u94 Z1135 94),(R u49 Z2530 49),(R Z5192 u78 78),Z7465⟩⟩,⟨⟨(R u65 Z233 65),Z1572,Z3263,(R Z5609 u26 26)⟩,⟨(R (R Z588 u16 16) u28 28),Z1959,Z3771,(R Z6721 u28 28)⟩,⟨(R Z984 u87 87),(R u107 Z2269 107),(R (R Z4970 u23 23) u87 87),(R Z6997 u28 28)⟩,⟨(R Z1276 u26 26),(R u113 Z2616 113),Z5263,Z7724⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12249 ok12249)
