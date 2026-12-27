import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s30425 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1148555360443678942) (lf 57349) (lf 57349)) (node (lf 2080612379) (lf 98965710602256) (lf 2080612379) (lf 2080612379)) (node (lf 35737953558553) (lf 1144037459110920256) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288969) (lf 9002812830075578630164) (lf 6510288969) (lf 6510288969))) (node (node (lf 79790579942186610048679940) (lf 3195187) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811120682653817520134) (lf 9371846792941266337816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115943859833552900) (lf 1004399485335765034) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457348688) (lf 114359947362360) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 918828891447050372) (lf 3342701) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 59926403964941) (lf 10603724830) (lf 59926403964941) (lf 59926403964941)) (node (lf 8634004080183119200394) (lf 936823494652919816) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1621353596925313064) (lf 7674638259462424887334) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 12013707411) (lf 878304194132918326) (lf 12013707411) (lf 12013707411)) (node (lf 63225610018867) (lf 8265096207105371308084) (lf 63225610018867) (lf 63225610018867)) (node (lf 53331750363153) (lf 936852085981970444) (lf 53331750363153) (lf 53331750363153)) (node (lf 16980549875) (lf 1099008064067895404) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 1597579) (lf 3211529) (lf 1597579) (lf 1597579)) (node (lf 1302559) (lf 7600977371862391160848) (lf 1302559) (lf 1302559)) (node (lf 138001394393259) (lf 139651802185806) (lf 138001394393259) (lf 138001394393259)) (node (lf 778267) (lf 792723705108496420) (lf 778267) (lf 778267))) (node (node (lf 92919001391241) (lf 3293509) (lf 92919001391241) (lf 92919001391241)) (node (lf 31338833174537) (lf 819747494782369820) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217785703672605851654) (lf 1099008065611399276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925351) (lf 1062977066146562152) (lf 1925351) (lf 1925351))) (node (node (lf 927820697673220230) (lf 3441021) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103915728511117) (lf 6715425583125804515368) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886871693) (lf 7674485122781442850828) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943819) (lf 801734195918815274) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516071190661) (lf 1008913531397734458) (lf 99516071190661) (lf 99516071190661)) (node (lf 8929061901273753084066) (lf 1144014369366474806) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 696403) (lf 846770197963816974) (lf 696403) (lf 696403)) (lf 2023667))) (node (node (node (lf 10000343173) (lf 3326229) (lf 10000343173) (lf 10000343173)) (node (lf 123156108132496) (lf 6862900447727854010392) (lf 123156108132496) (lf 123156108132496)) (node (lf 138551150149804) (lf 950373879711924232) (lf 138551150149804) (lf 138551150149804)) (node (lf 1663131) (lf 936839992696242214) (lf 1663131) (lf 1663131))) (node (node (lf 11476770955) (lf 3244369) (lf 11476770955) (lf 11476770955)) (node (lf 97318121824393) (lf 12482723868) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527527676485877828) (lf 765699906710355976) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693637) (lf 8707628904894762926116) (lf 7315693637) (lf 7315693637))) (node (node (lf 10035389090457605750796) (lf 107212584484888) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3288653839) (lf 123156577386536) (lf 3288653839) (lf 3288653839)) (node (lf 1695823) (lf 882793497290637324) (lf 1695823) (lf 1695823)) (node (lf 139104127393965) (lf 1098975073886732336) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10268893331) (lf 1144026468625399884) (lf 10268893331) (lf 10268893331)) (node (lf 103915996995749) (lf 1135009369000771642) (lf 103915996995749) (lf 103915996995749)) (node (lf 134704470204565) (lf 936836693356052500) (lf 134704470204565) (lf 134704470204565)) (lf 8523849851))) (node (node (node (lf 10134560903) (lf 3178789) (lf 10134560903) (lf 10134560903)) (node (lf 88255274414891845003001860) (lf 819738699360550936) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523309087) (lf 116009886548010) (lf 8523309087) (lf 8523309087)) (node (lf 14832804045) (lf 103365905481776) (lf 14832804045) (lf 14832804045))) (node (node (lf 80999653353768227677749252) (lf 3473761) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7181017131) (lf 17046683676) (lf 7181017131) (lf 7181017131)) (node (lf 128107132035209) (lf 8560027915313891016712) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449944167) (lf 9002812838871671652388) (lf 7449944167) (lf 7449944167))) (node (node (lf 97317584773261) (lf 1597468) (lf 97317584773261) (lf 97317584773261)) (node (lf 3288703017) (lf 7527091336166825705524) (lf 3288703017) (lf 3288703017)) (node (lf 131405532684431) (lf 846770197829599244) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144045712696983758) (lf 107764756545592) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10330573028832560988180) (lf 684626310076760080) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825655859) (lf 927851479636181056) (lf 3825655859) (lf 3825655859)) (node (lf 1777863) (lf 6567806583544469602324) (lf 1777863) (lf 1777863)) (lf 1711436586065690716)))) (node (node (node (node (lf 77978150488493595035746308) (lf 17047716064) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959676955) (lf 837748699823554576) (lf 3959676955) (lf 3959676955)) (node (lf 31339638497305) (lf 112163608428616) (lf 31339638497305) (lf 31339638497305)) (node (lf 14564368585) (lf 1062930883168108564) (lf 14564368585) (lf 14564368585))) (node (node (lf 79791760605869320014209030) (lf 3211577) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1035927981128999074) (lf 116558433779736) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 125908377215173) (lf 1044957720908464176) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101272225) (lf 134151156957240) (lf 15101272225) (lf 15101272225))) (node (node (lf 43432789811215) (lf 3178869) (lf 43432789811215) (lf 43432789811215)) (node (lf 59926403915789) (lf 9371846796239801221150) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 882808890184990728) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638241449) (lf 936839987327336486) (lf 15638241449) (lf 15638241449))) (node (node (lf 1220629) (lf 927848737836482614) (lf 1220629) (lf 1220629)) (node (lf 92487031301390908245950482) (lf 138550545711156) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912858316945) (lf 720657313769357326) (lf 114912858316945) (lf 114912858316945)) (lf 16980549845))) (node (node (node (lf 1089541) (lf 3178765) (lf 1089541) (lf 1089541)) (node (lf 8191075032088930599054) (lf 123154966773776) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1126003273486385306) (lf 139652204838996) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 104576584825608356753915930) (lf 882795697656070180) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 6198790635083801870468) (lf 3424585) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786647049) (lf 11274616860) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503843527) (lf 630578718380752904) (lf 15503843527) (lf 15503843527)) (node (lf 1990891) (lf 6494001601647080685604) (lf 1990891) (lf 1990891))) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (node (lf 130304812884109) (lf 819747495453573160) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510062301325) (lf 6567707499954620760076) (lf 121510062301325) (lf 121510062301325)) (node (lf 9224444023324234301610) (lf 1062942977796014122) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 810731505810817156) (lf 112163272884288) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1482805) (lf 9371864823832450269238) (lf 1482805) (lf 1482805)) (node (lf 1728707) (lf 936826793187803150) (lf 1728707) (lf 1728707)) (lf 17114783987))) (node (node (node (lf 11074117765) (lf 3490073) (lf 11074117765) (lf 11074117765)) (node (lf 319523) (lf 6715371531134182948888) (lf 319523) (lf 319523)) (node (lf 8523358267) (lf 1004396184921784334) (lf 8523358267) (lf 8523358267)) (node (lf 6510321749) (lf 1098969579281874982) (lf 6510321749) (lf 6510321749))) (node (node (lf 13624270987) (lf 3490133) (lf 13624270987) (lf 13624270987)) (node (lf 128104984289445) (lf 116553870213148) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595147973) (lf 103364831543304) (lf 128106595147973) (lf 128106595147973)) (node (lf 6778560549) (lf 846773497975144484) (lf 6778560549) (lf 6778560549))) (node (node (lf 88520417992845) (lf 927848735823216664) (lf 88520417992845) (lf 88520417992845)) (node (lf 7449485327) (lf 7527082324569524437036) (lf 7449485327) (lf 7449485327)) (node (lf 100948774286038799349235726) (lf 1098966279404814348) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298226494919463764140) (lf 9003074054247129382960) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671546515) (lf 1144027568137027662) (lf 10671546515) (lf 10671546515)) (node (lf 134702322573477) (lf 112162668904506) (lf 134702322573477) (lf 134702322573477)) (node (lf 9002984002601856041108) (lf 6272631656766815633428) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16980599027))) (node (node (node (lf 11208351879) (lf 3309861) (lf 11208351879) (lf 11208351879)) (node (lf 99517145063557) (lf 9371765728147973521432) (lf 99517145063557) (lf 99517145063557)) (node (lf 1040415) (lf 1004393987374891044) (lf 1040415) (lf 1040415)) (node (lf 794719) (lf 1062946279820984368) (lf 794719) (lf 794719))) (node (node (lf 81000834017453136398098436) (lf 3162467) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 129204227498123) (lf 98966650126366) (lf 129204227498123) (lf 129204227498123)) (node (lf 8560226109437932765320) (lf 846767998537875464) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577798375) (lf 1062939679261130788) (lf 16577798375) (lf 16577798375))) (node (node (lf 114909770817673) (lf 878301993499017246) (lf 114909770817673) (lf 114909770817673)) (node (lf 4362477585) (lf 9371765743541136310324) (lf 4362477585) (lf 4362477585)) (node (lf 8781650092566125265038) (lf 6567833600744187363340) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846315699) (lf 134153036005432) (lf 16846315699) (lf 16846315699))) (node (node (lf 84122774184073) (lf 837748699420655632) (lf 84122774184073) (lf 84122774184073)) (node (lf 93696104703966975552176150) (lf 13690830912) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2023635) (lf 8781415872393642328084) (lf 2023635) (lf 2023635)) (lf 139105067245757)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 12550627475) (lf 918813493921579024) (lf 12550627475) (lf 12550627475)) (node (lf 11511056563710483300376) (lf 139651399532616) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1843417) (lf 1062952876085444628) (lf 1843417) (lf 1843417))) (node (node (lf 110510650499207) (lf 3440961) (lf 110510650499207) (lf 110510650499207)) (node (lf 1384489) (lf 756691601501437980) (lf 1384489) (lf 1384489)) (node (lf 125908377182341) (lf 1098994319501459506) (lf 125908377182341) (lf 125908377182341)) (node (lf 876647) (lf 129754989854828) (lf 876647) (lf 876647))) (node (node (lf 113809185431691) (lf 3342709) (lf 113809185431691) (lf 113809185431691)) (node (lf 103915460059301) (lf 116558836432926) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928820162573) (lf 7674728314962298044424) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925227) (lf 936852087726800934) (lf 1925227) (lf 1925227))) (node (node (lf 46731190542357) (lf 12215148598) (lf 46731190542357) (lf 46731190542357)) (node (lf 133602945179827) (lf 102266795671606) (lf 133602945179827) (lf 133602945179827)) (node (lf 123709085556937) (lf 792721504877281294) (lf 123709085556937) (lf 123709085556937)) (lf 16443416757))) (node (node (node (lf 4630585349) (lf 3326221) (lf 4630585349) (lf 4630585349)) (node (lf 999886538786652302) (lf 711652306021744664) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 139100906021045) (lf 950336496316022792) (lf 139100906021045) (lf 139100906021045)) (node (lf 2056413) (lf 1071946882005975076) (lf 2056413) (lf 2056413))) (node (node (lf 7379454317793767399558) (lf 3391821) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 57727112224777) (lf 819754091852234780) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 6493893499862860808200) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 7674593222366639472676) (lf 1990819) (lf 1990819))) (node (node (lf 26939175854089) (lf 107212047613968) (lf 26939175854089) (lf 26939175854089)) (node (lf 8707709976289488486540) (lf 837761893963087912) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 9002677717688710758412) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429720636300764741676) (lf 8707908131370195288106) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 954862087049461892) (lf 1335360) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 29140480991253) (lf 123157516910646) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972254741) (lf 738678309751390228) (lf 48933972254741) (lf 48933972254741)) (lf 16577781943))) (node (node (node (lf 13221798021) (lf 3440925) (lf 13221798021) (lf 13221798021)) (node (lf 1368227) (lf 8264898033328603856920) (lf 1368227) (lf 1368227)) (node (lf 532511) (lf 950356288330924052) (lf 532511) (lf 532511)) (node (lf 6241820749) (lf 103365502828586) (lf 6241820749) (lf 6241820749))) (node (node (lf 1155085) (lf 3473751) (lf 1155085) (lf 1155085)) (node (lf 1044931881915957412) (lf 13422362652) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128106595147913) (lf 1062937482117349384) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241445) (lf 9002803831672416895012) (lf 15638241445) (lf 15638241445))) (node (node (lf 97316511015049) (lf 1144021517937393688) (lf 97316511015049) (lf 97316511015049)) (node (lf 352271) (lf 109962706092076) (lf 352271) (lf 352271)) (node (lf 114912858300615) (lf 738667308461096972) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523735119) (lf 1098976173398360114) (lf 8523735119) (lf 8523735119))) (node (node (lf 12282159239) (lf 15033720928) (lf 12282159239) (lf 12282159239)) (node (lf 134702859460757) (lf 116560715481146) (lf 134702859460757) (lf 134702859460757)) (node (lf 729111) (lf 846766899831537684) (lf 729111) (lf 729111)) (lf 17114816747))) (node (node (node (lf 7305658333200028598407) (lf 3309863) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 125906229436549) (lf 9371783742546483036184) (lf 125906229436549) (lf 125906229436549)) (node (lf 581699) (lf 116009483042852) (lf 581699) (lf 581699)) (node (lf 1843423) (lf 103366039699506) (lf 1843423) (lf 1843423))) (node (node (lf 95117487743109) (lf 3211625) (lf 95117487743109) (lf 95117487743109)) (node (lf 8633913990596238000266) (lf 837756396404949022) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1663051) (lf 765686707202113544) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 1098981674178215972) (lf 16040911015) (lf 16040911015))) (node (node (lf 7674566190327676371080) (lf 13087522846) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 97318323159184) (lf 918833285130879028) (lf 97318323159184) (lf 97318323159184)) (node (lf 53331750412365) (lf 8707655913298387664908) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727329415221) (lf 1099008059235991608) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 119307817394313) (lf 6198817656675055681552) (lf 119307817394313) (lf 119307817394313)) (node (lf 135252212596886) (lf 13825065024) (lf 135252212596886) (lf 135252212596886)) (node (lf 2023623) (lf 846773496901402644) (lf 2023623) (lf 2023623)) (lf 16980353213)))) (node (node (node (node (lf 1335431) (lf 3326211) (lf 1335431) (lf 1335431)) (node (lf 10478164980977407000588) (lf 1134986279256588304) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 103916399648939) (lf 138552156323916) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777817) (lf 9002947938064399990804) (lf 1777817) (lf 1777817))) (node (node (lf 92918464454789) (lf 3178821) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727112241189) (lf 954849988058529820) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670170696942895236) (lf 134155384815672) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925349) (lf 1062957274937262148) (lf 1925349) (lf 1925349))) (node (node (lf 113810124955787) (lf 3219847) (lf 113810124955787) (lf 113810124955787)) (node (lf 130303739125901) (lf 6862963506918730334248) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323595) (lf 8781587002582412951560) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846266603) (lf 792726996664057898) (lf 16846266603) (lf 16846266603))) (node (node (lf 83418980840616371454885892) (lf 107214866481210) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 133603213631667) (lf 954863182198341686) (lf 133603213631667) (lf 133603213631667)) (node (lf 1008921229322191048) (lf 1071944681774759950) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2023543))) (node (node (node (lf 2483200005) (lf 3358995) (lf 2483200005) (lf 2483200005)) (node (lf 123705863905425) (lf 83567178907672) (lf 123705863905425) (lf 123705863905425)) (node (lf 1135011022429913260) (lf 87970057805832) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1728715) (lf 801732003874881574) (lf 1728715) (lf 1728715))) (node (node (lf 2885787659) (lf 3440975) (lf 2885787659) (lf 2885787659)) (node (lf 57728185999369) (lf 100059853537308) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120437257) (lf 7674512142180183867400) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852597349) (lf 6567806592340562624548) (lf 7852597349) (lf 7852597349))) (node (node (lf 44531361882121) (lf 79169334018064) (lf 44531361882121) (lf 44531361882121)) (node (lf 401451) (lf 954855485616947240) (lf 401451) (lf 401451)) (node (lf 8707800064226900869260) (lf 792721504743063564) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307900154029) (lf 9002812845468741419056) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2080579607) (lf 954873085252239432) (lf 2080579607) (lf 2080579607)) (node (lf 64325255864357) (lf 139650191573046) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632852) (lf 801728704534691860) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2007257))) (node (node (node (lf 2617319431) (lf 3359007) (lf 2617319431) (lf 2617319431)) (node (lf 24741763391493) (lf 7379508360984463310872) (lf 24741763391493) (lf 24741763391493)) (node (lf 3959873567) (lf 1071972719723921428) (lf 3959873567) (lf 3959873567)) (node (lf 6241755165) (lf 1062942981286101034) (lf 6241755165) (lf 6241755165))) (node (node (lf 24740957921293) (lf 3318163) (lf 24740957921293) (lf 24740957921293)) (node (lf 1044931881915941000) (lf 14227767324) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 128107668906181) (lf 6567779555349635563528) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547845) (lf 7674647265562168016932) (lf 16443547845) (lf 16443547845))) (node (node (lf 114910844559503) (lf 116559171977244) (lf 114910844559503) (lf 114910844559503)) (node (lf 909351) (lf 139649520484396) (lf 909351) (lf 909351)) (node (lf 131405666967695) (lf 9002749775282748817420) (lf 131405666967695) (lf 131405666967695)) (node (lf 139654017663206) (lf 9002947954557074407474) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 31337759301641) (lf 17046986878) (lf 31337759301641) (lf 31337759301641)) (node (lf 1098981675319574676) (lf 9371954898024021098554) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 974871) (lf 6567788569145960087572) (lf 974871) (lf 974871)) (lf 2072701))) (node (node (node (lf 13745036271621) (lf 3326251) (lf 13745036271621) (lf 13745036271621)) (node (lf 8412526037914533249156) (lf 10201071640) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 1099000915631702052) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 1062947379332612146) (lf 1843297) (lf 1843297))) (node (node (lf 774698310208405636) (lf 3178861) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941055131661) (lf 900806791725056030) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980235) (lf 8560081958509419560968) (lf 13758980235) (lf 13758980235)) (node (lf 1621353597059760168) (lf 9003074047650059616292) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 3422724115) (lf 98966985769012) (lf 3422724115) (lf 3422724115)) (node (lf 97318323159184) (lf 1144013269854847028) (lf 97318323159184) (lf 97318323159184)) (node (lf 53331750412305) (lf 9002812825677532119052) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724936101522781798452) (lf 1044949475376562256) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 972861642219094152) (lf 756683906530738192) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953558581) (lf 1135023662652096576) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777753) (lf 801722101290909716) (lf 1777753) (lf 1777753)) (lf 2089087))))) (node (node (node (node (node (lf 90117) (lf 2089213) (lf 90117) (lf 90117)) (node (lf 1946378259) (lf 819734301314039824) (lf 1946378259) (lf 1946378259)) (node (lf 31339772715033) (lf 16912449600) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510288921) (lf 103364025581588) (lf 6510288921) (lf 6510288921))) (node (node (lf 79791760533807327459983364) (lf 3522869) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100616656707719) (lf 112160387203096) (lf 100616656707719) (lf 100616656707719)) (node (lf 117111747322053) (lf 1071979318270083114) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457315920) (lf 127554087092280) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 918828891648401540) (lf 3162479) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941055082509) (lf 1134993975837982750) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 1044909887320424456) (lf 1679437) (lf 1679437)) (node (lf 15638257865) (lf 8560081975002093977638) (lf 15638257865) (lf 15638257865))) (node (node (lf 12013723795) (lf 100066497396790) (lf 12013723795) (lf 12013723795)) (node (lf 63225610002451) (lf 116560312827956) (lf 63225610002451) (lf 63225610002451)) (node (lf 12396576851988690042896) (lf 1062952875548573708) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 16443662549))) (node (node (node (lf 1335443) (lf 3227913) (lf 1335443) (lf 1335443)) (node (lf 10551960965571011592206) (lf 112159850332176) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 846779546229620890) (lf 123159530176596) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1007691) (lf 801730904363253796) (lf 1007691) (lf 1007691))) (node (node (lf 110511187435657) (lf 3342661) (lf 110511187435657) (lf 110511187435657)) (node (lf 57728185999399) (lf 92363272028188) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893181639) (lf 5239505895649074839560) (lf 13893181639) (lf 13893181639)) (node (lf 1990887) (lf 1099005863165591656) (lf 1990887) (lf 1990887))) (node (node (lf 927828394321764490) (lf 3506557) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 130304812916909) (lf 6862999535715749363752) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306155323589) (lf 720657313635139596) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 8707664936990316838954) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108257235077) (lf 13087752250) (lf 117108257235077) (lf 117108257235077)) (node (lf 8929043885775664726162) (lf 109963377180726) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 942163) (lf 846773496498749454) (lf 942163) (lf 942163)) (lf 2089207))) (node (node (node (lf 11074084997) (lf 3375385) (lf 11074084997) (lf 11074084997)) (node (lf 1008894837821472912) (lf 711652308303462424) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 4362559543) (lf 1004417075240370184) (lf 4362559543) (lf 4362559543)) (node (lf 2056347) (lf 1044926383753330726) (lf 2056347) (lf 2056347))) (node (node (lf 13624254603) (lf 3375445) (lf 13624254603) (lf 13624254603)) (node (lf 128104984289447) (lf 1144016568389681180) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135164195684672269221896) (lf 792721504474628104) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315693605) (lf 9002776810074652622884) (lf 7315693605) (lf 7315693605))) (node (node (lf 10035389090457605750792) (lf 878288798956634136) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 7449485351) (lf 139649252048936) (lf 7449485351) (lf 7449485351)) (node (lf 61028331806735) (lf 936836692819181580) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135037413930598604) (lf 936852088397889584) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10671562903) (lf 954876383787122766) (lf 10671562903) (lf 10671562903)) (node (lf 103915996995733) (lf 1144016568389730362) (lf 103915996995733) (lf 103915996995733)) (node (lf 9003002018649834406084) (lf 1044923084413141012) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8389615675))) (node (node (node (lf 11208302727) (lf 3195173) (lf 11208302727) (lf 11208302727)) (node (lf 99517413531813) (lf 7379517368183718068248) (lf 99517413531813) (lf 99517413531813)) (node (lf 450591) (lf 122606956314666) (lf 450591) (lf 450591)) (node (lf 16980353237) (lf 882802294725836848) (lf 16980353237) (lf 16980353237))) (node (node (lf 81000834017446539126980612) (lf 3490145) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884532266470469812234) (lf 756691603112132638) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128107668906121) (lf 6272640657369000624136) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047274535) (lf 103365099323428) (lf 7047274535) (lf 7047274535))) (node (node (lf 114909770817677) (lf 138551552344092) (lf 114909770817677) (lf 114909770817677)) (node (lf 4362477613) (lf 8264961099116549947444) (lf 4362477613) (lf 4362477613)) (node (lf 8781650092566125297862) (lf 7674611223571009454092) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7852679219) (lf 114361826410552) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330573028832560988168) (lf 684626312492679184) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 31339772796967) (lf 954873077803057216) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023641) (lf 765693304271880212) (lf 2023641) (lf 2023641)) (lf 14020088513050675347548)))) (node (node (node (node (lf 1106053) (lf 3162371) (lf 1106053) (lf 1106053)) (node (lf 10671579283) (lf 102264245534736) (lf 10671579283) (lf 10671579283)) (node (lf 35737953443865) (lf 116561655005256) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777877) (lf 1098959680723943444) (lf 1777877) (lf 1777877))) (node (node (lf 79791760605869320014209028) (lf 3359035) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1035920284480454790) (lf 123155503644696) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 117111478853765) (lf 1071979318672736304) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101206689) (lf 107764757299268) (lf 15101206689) (lf 15101206689))) (node (node (lf 5301739535) (lf 3195253) (lf 5301739535) (lf 5301739535)) (node (lf 97318390292645) (lf 112160789856286) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551710733) (lf 936852085713534984) (lf 59928551710733) (lf 59928551710733)) (node (lf 128108474212521) (lf 1044926379994841126) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 46730922074131) (lf 954870335600754742) (lf 46730922074131) (lf 46730922074131)) (node (lf 92487031319405306755432466) (lf 139650057355316) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 123709085573321) (lf 738678309348737038) (lf 123709085573321) (lf 123709085573321)) (lf 16980549813))) (node (node (node (lf 872488965) (lf 3195149) (lf 872488965) (lf 872488965)) (node (lf 999887088878043286) (lf 9371954874934276915216) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 9224218816401005428890) (lf 138553498501216) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1827037) (lf 936838893184614436) (lf 1827037) (lf 1827037))) (node (node (lf 7379382255801213173892) (lf 3457353) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727649128485) (lf 1134999473395925020) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893165191) (lf 7674476113383164837896) (lf 13893165191) (lf 13893165191)) (node (lf 1925315) (lf 6567788577942053109796) (lf 1925315) (lf 1925315))) (node (node (lf 9346855575561) (lf 3408255) (lf 9346855575561) (lf 9346855575561)) (node (lf 6936768500368374268044) (lf 8264961092519480180776) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 666609714423037964) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 1098971775351849002) (lf 1941613) (lf 1941613))) (node (node (lf 954846693886673028) (lf 113262784528448) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339638579237) (lf 113261912113206) (lf 31339638579237) (lf 31339638579237)) (node (lf 1990867) (lf 936852086116188174) (lf 1990867) (lf 1990867)) (lf 16577880247))) (node (node (node (lf 13221601413) (lf 3522841) (lf 13221601413) (lf 13221601413)) (node (lf 352291) (lf 756688304577249304) (lf 352291) (lf 352291)) (node (lf 532535) (lf 1004399483456716814) (lf 532535) (lf 532535)) (node (lf 6510321741) (lf 792727003643379754) (lf 6510321741) (lf 6510321741))) (node (node (lf 11476885643) (lf 3539285) (lf 11476885643) (lf 11476885643)) (node (lf 128104447385737) (lf 123151745286172) (lf 128104447385737) (lf 128104447385737)) (node (lf 110514274869385) (lf 882793497022201864) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906709733) (lf 7674638258362913259556) (lf 15906709733) (lf 15906709733))) (node (node (lf 97316511015053) (lf 954870333587488792) (lf 97316511015053) (lf 97316511015053)) (node (lf 352295) (lf 100067101294636) (lf 352295) (lf 352295)) (node (lf 100949364644900102929465358) (lf 6272631652368769122316) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135037413527748780) (lf 103366038847538) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12282159251) (lf 1008922877850550356) (lf 12282159251) (lf 12282159251)) (node (lf 134702322573461) (lf 9371864826031473524794) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002017000365523092) (lf 6493992585651732906004) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980599019))) (node (node (node (lf 13355835527) (lf 3326245) (lf 13355835527) (lf 13355835527)) (node (lf 125906229469349) (lf 837753097870065688) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362543153) (lf 1004399484933111844) (lf 4362543153) (lf 4362543153)) (node (lf 778319) (lf 1071953479075741744) (lf 778319) (lf 778319))) (node (node (lf 95117487743115) (lf 3195235) (lf 95117487743115) (lf 95117487743115)) (node (lf 837764100167843978) (lf 6863008537417445982238) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8560262138234951729288) (lf 7674593206973476683784) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257863) (lf 1098968476816965668) (lf 15638257863) (lf 15638257863))) (node (node (lf 114910844559497) (lf 107212987432990) (lf 114910844559497) (lf 114910844559497)) (node (lf 35737416572945) (lf 102266661453876) (lf 35737416572945) (lf 35737416572945)) (node (lf 8781650092016033906830) (lf 792710503989641228) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 1062957271447273528) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88520954929289) (lf 927820693310242832) (lf 88520954929289) (lf 88520954929289)) (node (lf 100617327796375) (lf 1144026463994478656) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728663) (lf 9002776801278559600660) (lf 1728663) (lf 1728663)) (lf 139105067180221)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 12550627467) (lf 927820693310537744) (lf 12550627467) (lf 12550627467)) (node (lf 1531963) (lf 113263388508236) (lf 1531963) (lf 1531963)) (node (lf 15101272217) (lf 1098981673104474132) (lf 15101272217) (lf 15101272217))) (node (node (lf 92919001325703) (lf 3506497) (lf 92919001325703) (lf 92919001325703)) (node (lf 26940786663461) (lf 86865713807388) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670172896167502018) (lf 1099000916571226162) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942183) (lf 134153036365940) (lf 942183) (lf 942183))) (node (node (lf 87420906365063) (lf 3252619) (lf 87420906365063) (lf 87420906365063)) (node (lf 130303739125925) (lf 123155906297886) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 9002893888271801679880) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 1062952877293404198) (lf 7449976939) (lf 7449976939))) (node (node (lf 46732801155093) (lf 12214362166) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816485367955) (lf 9297996782744185028662) (lf 102816485367955) (lf 102816485367955)) (node (lf 114912724066449) (lf 87970460139534) (lf 114912724066449) (lf 114912724066449)) (lf 139104664461525))) (node (node (node (lf 1409392645) (lf 3375377) (lf 1409392645) (lf 1409392645)) (node (lf 88521357598865) (lf 756688302966538264) (lf 88521357598865) (lf 88521357598865)) (node (lf 139100906021037) (lf 950340894362599432) (lf 139100906021037) (lf 139100906021037)) (node (lf 1810587) (lf 1098968479770247204) (lf 1810587) (lf 1810587))) (node (node (lf 7379454317793767399556) (lf 3457357) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 31339370061833) (lf 98960341893148) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729259987013) (lf 7674485120582419595272) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 8560036937906308562980) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44531361898505) (lf 878288798419763216) (lf 44531361898505) (lf 44531361898505)) (node (lf 8707709974640019669132) (lf 102265856147496) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629901) (lf 738678309214519308) (lf 130306960629901) (lf 130306960629901)) (node (lf 110016824868412175078228012) (lf 9003074050948594499626) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 954862087250813060) (lf 548928) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 64324987412517) (lf 9298167919530025418806) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135043605) (lf 747685509006147604) (lf 64327135043605) (lf 64327135043605)) (lf 2023669))) (node (node (node (lf 7231862348606289805445) (lf 3473693) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400995) (lf 9297915701458217795608) (lf 1400995) (lf 1400995)) (node (lf 1040449) (lf 116008409301012) (lf 1040449) (lf 1040449)) (node (lf 8389369941) (lf 882798996190953514) (lf 8389369941) (lf 8389369941))) (node (node (lf 15944059559947) (lf 3359067) (lf 15944059559947) (lf 15944059559947)) (node (lf 8560081976655523119240) (lf 954875276826345500) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 119311039013061) (lf 1098966279136378888) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443613413) (lf 801730897383931940) (lf 16443613413) (lf 16443613413))) (node (node (lf 114908697059465) (lf 100066497314844) (lf 114908697059465) (lf 114908697059465)) (node (lf 909355) (lf 116559775957036) (lf 909355) (lf 909355)) (node (lf 131405666967755) (lf 846766899294666764) (lf 131405666967755) (lf 131405666967755)) (node (lf 13503584176538450182222) (lf 1062952878098710578) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 6715326495144419672198) (lf 1135030264486920288) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 134702322458773) (lf 9371900854828492554298) (lf 134702322458773) (lf 134702322458773)) (node (lf 680007) (lf 7674584206371291693076) (lf 680007) (lf 680007)) (lf 17114816699))) (node (node (node (lf 1122313) (lf 3162411) (lf 1122313) (lf 1122313)) (node (lf 6641602578041397330052) (lf 900803493190172696) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1614019) (lf 122606552809508) (lf 1614019) (lf 1614019)) (node (lf 1827023) (lf 882803394237464626) (lf 1827023) (lf 1827023))) (node (node (lf 112709673787525) (lf 3228009) (lf 112709673787525) (lf 112709673787525)) (node (lf 1053944578863022218) (lf 102265185058846) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5302231115) (lf 7674611221371986198536) (lf 5302231115) (lf 5302231115)) (node (lf 15503777959) (lf 8560226089090658467876) (lf 15503777959) (lf 15503777959))) (node (node (lf 7674638247921714299016) (lf 1144021518340046878) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11879678120) (lf 954862082686713908) (lf 11879678120) (lf 11879678120)) (node (lf 44535523155985) (lf 9002803818478277361676) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727329300565) (lf 936856487249707076) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 720660063086346376) (lf 711647910256951312) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1107986125593821334) (lf 1135020364117164096) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1630359) (lf 8707655917696434176020) (lf 1630359) (lf 1630359)) (lf 139104664527037)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 1279072873654468628) (lf 1143993478645547024) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 103916399648923) (lf 139651667968076) (lf 103916399648923) (lf 103916399648923)) (node (lf 761931) (lf 9003074038853966594068) (lf 761931) (lf 761931))) (node (node (lf 110510650499205) (lf 3195205) (lf 110510650499205) (lf 110510650499205)) (node (lf 31339370061863) (lf 1008893184392282140) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412670172895966150788) (lf 129756533588076) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990885) (lf 1098986071956291652) (lf 1990885) (lf 1990885))) (node (node (lf 113810124955783) (lf 3375485) (lf 113810124955783) (lf 113810124955783)) (node (lf 103915728511141) (lf 774711499179786280) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082829) (lf 9002947931467330224136) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726091) (lf 846773498377797674) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516071190675) (lf 900827140340645946) (lf 99516071190675) (lf 99516071190675)) (node (lf 133602945163411) (lf 1008906378532094006) (lf 133602945163411) (lf 133602945163411)) (node (lf 1008921229322190992) (lf 1098966279539032078) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 8523800691))) (node (node (node (lf 4630683653) (lf 3178773) (lf 4630683653) (lf 4630683653)) (node (lf 88521290481808) (lf 954846689523630104) (lf 88521290481808) (lf 88521290481808)) (node (lf 138551150198964) (lf 1004392885984198664) (lf 138551150198964) (lf 138551150198964)) (node (lf 2056403) (lf 91270202982438) (lf 2056403) (lf 2056403))) (node (node (lf 2885804043) (lf 3457359) (lf 2885804043) (lf 2885804043)) (node (lf 97318121824421) (lf 1008906378532012060) (lf 97318121824421) (lf 97318121824421)) (node (lf 57730333745221) (lf 9002677715489687502856) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258181) (lf 765702100364902436) (lf 7047258181) (lf 7047258181))) (node (node (lf 44533509398541) (lf 107212047908880) (lf 44533509398541) (lf 44533509398541)) (node (lf 3288686607) (lf 1008898681950699560) (lf 3288686607) (lf 3288686607)) (node (lf 8707854109071898132620) (lf 801728703997820940) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590605) (lf 936845484885475376) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1677910023) (lf 1008916280780783688) (lf 1677910023) (lf 1677910023)) (node (lf 64325255864341) (lf 918836583665762362) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771141) (lf 87970862792724) (lf 134704738771141) (lf 134704738771141)) (lf 1908953))) (node (node (node (lf 4764803079) (lf 3408159) (lf 4764803079) (lf 4764803079)) (node (lf 88253503491431971867082756) (lf 7822230218754297856024) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523309111) (lf 90170691575844) (lf 8523309111) (lf 8523309111)) (node (lf 8389369885) (lf 1098971778305130538) (lf 8389369885) (lf 8389369885))) (node (node (lf 42333143965709) (lf 3375457) (lf 42333143965709) (lf 42333143965709)) (node (lf 1400875) (lf 15033171996) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 738665109437841416) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443547813) (lf 8560090981101837107236) (lf 16443547813) (lf 16443547813))) (node (node (lf 88520417976457) (lf 116561319460892) (lf 88520417976457) (lf 88520417976457)) (node (lf 7449403407) (lf 6863008549512073887796) (lf 7449403407) (lf 7449403407)) (node (lf 131405532717255) (lf 6494019602851450667020) (lf 131405532717255) (lf 131405532717255)) (node (lf 131407344877774) (lf 9003056040948131495986) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 31337759285257) (lf 17046683715) (lf 31337759285257) (lf 31337759285257)) (node (lf 1098977826827436180) (lf 138550948364346) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103367511432038938879508502) (lf 747678905762365460) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 68727732084845))) (node (node (node (lf 22541666230281) (lf 3211569) (lf 22541666230281) (lf 22541666230281)) (node (lf 8412526040113556504708) (lf 1143997876692058136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 1004396186532397094) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 1098976176351641650) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 918813498284261508) (lf 3195245) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 59926672416811) (lf 918821190502973470) (lf 59926672416811) (lf 59926672416811)) (node (lf 15772278987) (lf 846774595607740424) (lf 15772278987) (lf 15772278987)) (node (lf 13282128667113555558440) (lf 846770199574429734) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 82814444134824463330082835) (lf 107214463828020) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1466419) (lf 112162266251316) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 103363488710668) (lf 53331750395977) (lf 53331750395977)) (node (lf 13724904574675183108148) (lf 1062963873886077008) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 972865490711134344) (lf 7600815242275805528080) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 31339772813353) (lf 1144030862041055296) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510288981) (lf 846774596413046804) (lf 6510288981) (lf 6510288981)) (lf 14093884496544902529118))))) (node (node (node (node (node (lf 155653) (lf 2089185) (lf 155653) (lf 155653)) (node (lf 1946378251) (lf 100065222246416) (lf 1946378251) (lf 1946378251)) (node (lf 35737953542185) (lf 17046683712) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973286937) (lf 882786895388934164) (lf 5973286937) (lf 5973286937))) (node (node (lf 79791760605864921497911300) (lf 3359031) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875314855) (lf 9371864807339775852568) (lf 127005875314855) (lf 127005875314855)) (node (lf 125907840344261) (lf 122607358115888) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305041) (lf 129753110380600) (lf 15101305041) (lf 15101305041))) (node (node (lf 1171471) (lf 3285391) (lf 1171471) (lf 1171471)) (node (lf 59926672416805) (lf 1144001175226941470) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162635) (lf 1062924286098341896) (lf 59928820162635) (lf 59928820162635)) (node (lf 15638257833) (lf 801731996895559718) (lf 15638257833) (lf 15638257833))) (node (node (lf 12013756563) (lf 107214598045750) (lf 12013756563) (lf 12013756563)) (node (lf 92484965266054652776169490) (lf 123157382692916) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 114912858317001) (lf 1071960074803331084) (lf 114912858317001) (lf 114912858317001)) (lf 16443662517))) (node (node (node (lf 1597587) (lf 3293449) (lf 1597587) (lf 1597587)) (node (lf 88521357615247) (lf 113259361976336) (lf 88521357615247) (lf 88521357615247)) (node (lf 1126003273486450858) (lf 9371954912317672259668) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 614427) (lf 90170691354660) (lf 614427) (lf 614427))) (node (node (lf 110512261177481) (lf 3293511) (lf 110512261177481) (lf 110512261177481)) (node (lf 57727112241161) (lf 954855485616750620) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503794375) (lf 720652915320127496) (lf 15503794375) (lf 15503794375)) (node (lf 1892547) (lf 1071986464424575084) (lf 1892547) (lf 1892547))) (node (node (lf 927828394321764486) (lf 3539325) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 103915460010125) (lf 8264952085320225423400) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 6272559594774731063308) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846250155) (lf 9002812842170206535722) (lf 16846250155) (lf 16846250155))) (node (node (lf 117110136316053) (lf 1144016570873266234) (lf 117110136316053) (lf 117110136316053)) (node (lf 8929061900174174208146) (lf 8265060179407863906358) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 679955) (lf 7674638246268285353998) (lf 679955) (lf 679955)) (lf 2023655))) (node (node (node (lf 13221568645) (lf 3408153) (lf 13221568645) (lf 13221568645)) (node (lf 123156108083344) (lf 86871619387416) (lf 123156108083344) (lf 123156108083344)) (node (lf 532539) (lf 950340894631034892) (lf 532539) (lf 532539)) (node (lf 9224371956932425629850) (lf 1062940782262845478) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 10403045515) (lf 3391829) (lf 10403045515) (lf 10403045515)) (node (lf 128104447402121) (lf 112155286831132) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485877768) (lf 801728703729385480) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564549) (lf 6567833613938326896676) (lf 7852564549) (lf 7852564549))) (node (node (lf 10035389090457605734408) (lf 878300893584719896) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 401423) (lf 6862999537914772619308) (lf 401423) (lf 401423)) (node (lf 61028197556239) (lf 1044923083876270092) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135037413930598572) (lf 1062952877964492848) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10268893319) (lf 1008919579315667022) (lf 10268893319) (lf 10268893319)) (node (lf 134702859460787) (lf 109963645616186) (lf 134702859460787) (lf 134702859460787)) (node (lf 8117540287063797563540) (lf 1062937482922655764) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8523833403))) (node (node (node (lf 13355786375) (lf 3227941) (lf 13355786375) (lf 13355786375)) (node (lf 95119098552453) (lf 100065759117336) (lf 95119098552453) (lf 95119098552453)) (node (lf 1040439) (lf 12617777235) (lf 1040439) (lf 1040439)) (node (lf 16980353229) (lf 936845490254381104) (lf 16980353229) (lf 16980353229))) (node (node (lf 81000834017453136398098442) (lf 3514795) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 102815948431499) (lf 8264898036627138740254) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262142083443769540) (lf 6494001586253917896712) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927719) (lf 936838887815708708) (lf 7449927719) (lf 7449927719))) (node (node (lf 114910844559501) (lf 139651063988252) (lf 114910844559501) (lf 114910844559501)) (node (lf 3288702993) (lf 100067638165556) (lf 3288702993) (lf 3288702993)) (node (lf 8191291231262545068174) (lf 8707628891700623392780) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443662515) (lf 127555966140472) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573028832560971784) (lf 9371630615761105649680) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 3825655847) (lf 13422362688) (lf 3825655847) (lf 3825655847)) (node (lf 1777815) (lf 846770198366470164) (lf 1777815) (lf 1777815)) (lf 1711436585663037532)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 10671579275) (lf 9371783738148436525072) (lf 10671579275) (lf 10671579275)) (node (lf 11511056563710617616424) (lf 123158724870216) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 14564368537) (lf 936852086518841364) (lf 14564368537) (lf 14564368537))) (node (node (lf 84122371432583) (lf 3350935) (lf 84122371432583) (lf 84122371432583)) (node (lf 8486322021408760414342) (lf 9371954879332323426328) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125908377247941) (lf 116010422566962) (lf 125908377247941) (lf 125908377247941)) (node (lf 8302034753247350751392) (lf 114361827065936) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 5301854223) (lf 3277173) (lf 5301854223) (lf 5301854223)) (node (lf 103915728511147) (lf 8265069173412979130398) (lf 103915728511147) (lf 103915728511147)) (node (lf 59928820162629) (lf 1044938476770623496) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638012073) (lf 1062940778772758566) (lf 15638012073) (lf 15638012073))) (node (node (lf 46732801122323) (lf 1008913531129298998) (lf 46732801122323) (lf 46732801122323)) (node (lf 102816619602099) (lf 837769590544482358) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912858284177) (lf 747685508603494414) (lf 114912858284177) (lf 114912858284177)) (lf 16443547861))) (node (node (node (lf 1409359877) (lf 3244301) (lf 1409359877) (lf 1409359877)) (node (lf 999887088878043278) (lf 138548129792016) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1126002723126591642) (lf 139653010145376) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1810643) (lf 1044925284241702948) (lf 1810643) (lf 1810643))) (node (node (lf 7379454313395251101828) (lf 3490121) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31338833158153) (lf 837764092583575580) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503777927) (lf 8707493781512778776584) (lf 15503777927) (lf 15503777927)) (node (lf 1925283) (lf 747687701855387684) (lf 1925283) (lf 1925283))) (node (node (lf 26939175854093) (lf 878285499884830736) (lf 26939175854093) (lf 26939175854093)) (node (lf 8707709976289488486564) (lf 100066832859176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629957) (lf 846758103201513484) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792233005) (lf 1062952877561839658) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 954862087250813074) (lf 116559171977280) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 31339638579221) (lf 9371873831031705026614) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728659) (lf 1062952875682791438) (lf 1728659) (lf 1728659)) (lf 17114783975))) (node (node (node (lf 11074183301) (lf 3375389) (lf 11074183301) (lf 11074183301)) (node (lf 417827) (lf 7379454317788934766616) (lf 417827) (lf 417827)) (node (lf 4362526751) (lf 1071979316391034894) (lf 4362526751) (lf 4362526751)) (node (lf 8389402717) (lf 801734202898137130) (lf 8389402717) (lf 8389402717))) (node (node (lf 13624500363) (lf 3359063) (lf 13624500363) (lf 13624500363)) (node (lf 128104984289417) (lf 524316) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107132035271) (lf 936836692550746120) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443580645) (lf 8560081973902582349860) (lf 16443580645) (lf 16443580645))) (node (node (lf 114908697059469) (lf 1008913529116033048) (lf 114908697059469) (lf 114908697059469)) (node (lf 2886000655) (lf 102266124582956) (lf 2886000655) (lf 2886000655)) (node (lf 100949364644900102929432590) (lf 6493992581253686394892) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 882803388063350834) (lf 1957999) (lf 1957999))) (node (node (lf 10671546503) (lf 14228676692) (lf 10671546503) (lf 10671546503)) (node (lf 103915996881045) (lf 113262180548666) (lf 103915996881045) (lf 103915996881045)) (node (lf 729159) (lf 6567779561946705330196) (lf 729159) (lf 729159)) (lf 16980598971))) (node (node (node (lf 11208417415) (lf 3162407) (lf 11208417415) (lf 11208417415)) (node (lf 99517413499013) (lf 102264782405656) (lf 99517413499013) (lf 99517413499013)) (node (lf 175926222979120) (lf 950357388916310052) (lf 175926222979120) (lf 175926222979120)) (node (lf 1040479) (lf 1098975076840013872) (lf 1040479) (lf 1040479))) (node (node (lf 112709673787531) (lf 3309923) (lf 112709673787531) (lf 112709673787531)) (node (lf 1053944578930204834) (lf 819741997895434270) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8560262142083443769480) (lf 8560036922513145774088) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257831) (lf 936852087592583204) (lf 15638257831) (lf 15638257831))) (node (node (lf 114910844690577) (lf 927848736225869854) (lf 114910844690577) (lf 114910844690577)) (node (lf 11215908654132547092496) (lf 9371783757939645825076) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1712209) (lf 846773496364531724) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 1098986069003108408) (lf 2007157) (lf 2007157))) (node (node (lf 88520954912905) (lf 9663905808) (lf 88520954912905) (lf 88520954912905)) (node (lf 100617260679318) (lf 954876376337989696) (lf 100617260679318) (lf 100617260679318)) (node (lf 1827015) (lf 6567833605142233874452) (lf 1827015) (lf 1827015)) (lf 16980549821)))) (node (node (node (node (lf 1138823) (lf 3293443) (lf 1138823) (lf 1138823)) (node (lf 837756402512576650) (lf 1008885487811166224) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 3959840811) (lf 116561923440716) (lf 3959840811) (lf 3959840811)) (node (lf 1777865) (lf 8781532965983954173972) (lf 1777865) (lf 1777865))) (node (node (lf 110511187370119) (lf 3522881) (lf 110511187370119) (lf 110511187370119)) (node (lf 31338833174565) (lf 918821190502694940) (lf 31338833174565) (lf 31338833174565)) (node (lf 7822338331541218279556) (lf 127558314950712) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 106994141370981130044981282) (lf 936856485370658884) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 113809185431687) (lf 3449251) (lf 113809185431687) (lf 113809185431687)) (node (lf 103915460059277) (lf 138549069316126) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344237589254090412032012) (lf 8560226073697495678984) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742763) (lf 8560226090190170095654) (lf 7315742763) (lf 7315742763))) (node (node (lf 46732801187861) (lf 13087719478) (lf 46732801187861) (lf 46732801187861)) (node (lf 133603213615283) (lf 9371783759039157452854) (lf 133603213615283) (lf 133603213615283)) (node (lf 123709085556881) (lf 103364831592462) (lf 123709085556881) (lf 123709085556881)) (lf 139104664330421))) (node (node (node (lf 2483134469) (lf 3457297) (lf 2483134469) (lf 2483134469)) (node (lf 123705863954585) (lf 810731499300290584) (lf 123705863954585) (lf 123705863954585)) (node (lf 139100905971885) (lf 87970057707528) (lf 139100905971885) (lf 139100905971885)) (node (lf 1827027) (lf 765703206855852070) (lf 1827027) (lf 1827027))) (node (node (lf 1138699) (lf 3490125) (lf 1138699) (lf 1138699)) (node (lf 57728186064937) (lf 12080021532) (lf 57728186064937) (lf 57728186064937)) (node (lf 40136939708425) (lf 720657313366704136) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 9002758795676143108132) (lf 1876069) (lf 1876069))) (node (node (lf 44533509398543) (lf 878300893047848976) (lf 44533509398543) (lf 44533509398543)) (node (lf 8707709976289488437388) (lf 900812289283194920) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132676) (lf 747685508469276684) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639757) (lf 801737494453698608) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1237015) (lf 1597504) (lf 1237015) (lf 1237015)) (node (lf 64324987412501) (lf 9371954895824997842998) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632900) (lf 765699907515662356) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2023657))) (node (node (node (lf 1006706695) (lf 3490077) (lf 1006706695) (lf 1006706695)) (node (lf 1466531) (lf 6862963498122637312024) (lf 1466531) (lf 1466531)) (node (lf 8523358239) (lf 950373880517230612) (lf 8523358239) (lf 8523358239)) (node (lf 6241820701) (lf 936842191719497770) (lf 6241820701) (lf 6241820701))) (node (node (lf 42332338626571) (lf 3391835) (lf 42332338626571) (lf 42332338626571)) (node (lf 1044928033423917192) (lf 13690830876) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107132035269) (lf 6125057697579801018376) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676933) (lf 846774597486788644) (lf 15906676933) (lf 15906676933))) (node (node (lf 97317584773263) (lf 107214597963804) (lf 97317584773263) (lf 97317584773263)) (node (lf 7449436175) (lf 123156845821996) (lf 7449436175) (lf 7449436175)) (node (lf 114912858300559) (lf 7674584201973245181964) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773485263) (lf 1098981675117740082) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1253401) (lf 1144037463741677664) (lf 1253401) (lf 1253401)) (node (lf 846776247694688404) (lf 123157785346106) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 974919) (lf 8707601874500905631764) (lf 974919) (lf 974919)) (lf 16846315707))) (node (node (node (lf 13745036271623) (lf 3244331) (lf 13745036271623) (lf 13745036271623)) (node (lf 8412526040113757855906) (lf 954846689523925016) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630403) (lf 1044957720103157796) (lf 1630403) (lf 1630403)) (node (lf 2089183) (lf 936846589766008882) (lf 2089183) (lf 2089183))) (node (node (lf 112711552868493) (lf 3309929) (lf 112711552868493) (lf 112711552868493)) (node (lf 1417261) (lf 9297996769550045495326) (lf 1417261) (lf 1417261)) (node (lf 13893214411) (lf 792708304966385672) (lf 13893214411) (lf 13893214411)) (node (lf 1908841) (lf 8707800041680603316260) (lf 1908841) (lf 1908841))) (node (node (lf 7674638256168252833928) (lf 11275624488) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879678096) (lf 1008905279020466228) (lf 11879678096) (lf 11879678096)) (node (lf 53331750412361) (lf 801717703244398604) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727329300533) (lf 1044942878306795588) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 7969714099905612644488) (lf 8264852992934283558928) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 135252212498582) (lf 1008922871206674496) (lf 135252212498582) (lf 135252212498582)) (node (lf 2023575) (lf 8781442893991406600212) (lf 2023575) (lf 2023575)) (lf 139104127525053)))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 1204363) (lf 1204363)) (node (lf 1279072873654468620) (lf 7527172381168909221904) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 138001394393267) (lf 116562057658446) (lf 138001394393267) (lf 138001394393267)) (node (lf 1007709) (lf 747687708834709540) (lf 1007709) (lf 1007709))) (node (node (lf 92919001325701) (lf 3227973) (lf 92919001325701) (lf 92919001325701)) (node (lf 26940786663433) (lf 10603446300) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630279) (lf 129757338894444) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 1044949473497514064) (lf 1876163) (lf 1876163))) (node (node (lf 711647915559436422) (lf 3391869) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 97318390243469) (lf 94569274638376) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871749) (lf 720654015100207116) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 8707655929791062081578) (lf 15906726059) (lf 15906726059))) (node (node (lf 117108257235091) (lf 918841538850160698) (lf 117108257235091) (lf 117108257235091)) (node (lf 133603213598867) (lf 12214337590) (lf 133603213598867) (lf 133603213598867)) (node (lf 1008921229322158224) (lf 6567779558648170446862) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 7986896951))) (node (node (node (lf 4630814725) (lf 3277077) (lf 4630814725) (lf 4630814725)) (node (lf 1008894837821472912) (lf 10200776728) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 138551150198956) (lf 1004399483054063624) (lf 138551150198956) (lf 138551150198956)) (node (lf 1728667) (lf 103365234393126) (lf 1728667) (lf 1728667))) (node (node (lf 9597722763) (lf 3539279) (lf 9597722763) (lf 9597722763)) (node (lf 92919941079177) (lf 12214255644) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259970569) (lf 738678308946083848) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258149) (lf 846770199440212004) (lf 7047258149) (lf 7047258149))) (node (node (lf 44533509398537) (lf 1135014318145765392) (lf 44533509398537) (lf 44533509398537)) (node (lf 7449485355) (lf 11274813480) (lf 7449485355) (lf 7449485355)) (node (lf 8707854107422429315212) (lf 87970325921804) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590573) (lf 1044931877552980016) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3691192343) (lf 1008918479804039244) (lf 3691192343) (lf 3691192343)) (node (lf 64324987297813) (lf 954865381221597242) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206597) (lf 103364831641620) (lf 134705007206597) (lf 134705007206597)) (lf 135256306680024))) (node (node (node (lf 2617368583) (lf 3440927) (lf 2617368583) (lf 2617368583)) (node (lf 88255274414894044227608610) (lf 98966247473176) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 483359) (lf 90170691674148) (lf 483359) (lf 483359)) (node (lf 15101305045) (lf 801737501433020464) (lf 15101305045) (lf 15101305045))) (node (node (lf 42334217707533) (lf 3408225) (lf 42334217707533) (lf 42334217707533)) (node (lf 3959791659) (lf 1144037459110920220) (lf 3959791659) (lf 3959791659)) (node (lf 128106595131529) (lf 846766899026231304) (lf 128106595131529) (lf 128106595131529)) (node (lf 15369543845) (lf 8707664933691781955620) (lf 15369543845) (lf 15369543845))) (node (node (lf 97316510998665) (lf 123158389325852) (lf 97316510998665) (lf 97316510998665)) (node (lf 909327) (lf 819754092523339828) (lf 909327) (lf 909327)) (node (lf 113813078204559) (lf 6567806579146423091212) (lf 113813078204559) (lf 113813078204559)) (node (lf 139654017663182) (lf 9003074055346641010738) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 10330428896601853558792) (lf 17047249022) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1098981675319459988) (lf 139650460008506) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1777875) (lf 846767999343181844) (lf 1777875) (lf 1777875)) (lf 1711436586065756268))) (node (node (node (lf 40133852274697) (lf 3244337) (lf 40133852274697) (lf 40133852274697)) (node (lf 1368103) (lf 7527172385566955733016) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 1004399485067329574) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 12617777208) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7527046280383705464964) (lf 3244397) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 954849988058808350) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893197963) (lf 7674647250169005228040) (lf 13893197963) (lf 13893197963)) (node (lf 13282128667113555558440) (lf 792724797640802342) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10134659219) (lf 1008913530995081268) (lf 10134659219) (lf 10134659219)) (node (lf 32439284441139) (lf 9371864822732938641460) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535388905489) (lf 1062926485121597452) (lf 44535388905489) (lf 44535388905489)) (node (lf 112434676543674628493180980) (lf 1062977068025610344) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 972865490711117960) (lf 92368640737296) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 31339772813337) (lf 15033172032) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973385289) (lf 7231925398996240449556) (lf 5973385289) (lf 5973385289)) (lf 17114816751))))) (node (node (node (node (node (lf 155655) (lf 2072801) (lf 155655) (lf 155655)) (node (lf 3959660571) (lf 9371765723749927010320) (lf 3959660571) (lf 3959660571)) (node (lf 35737953542169) (lf 1144052852273938496) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101272277) (lf 936830091722686484) (lf 15101272277) (lf 15101272277))) (node (node (lf 79791760605869319544422404) (lf 3178809) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 819747502366670982) (lf 8265096191712208519192) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 112713432342661) (lf 116011094638640) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101304993) (lf 130852622024760) (lf 15101304993) (lf 15101304993))) (node (node (lf 2080514063) (lf 3482023) (lf 2080514063) (lf 2080514063)) (node (lf 59926672416781) (lf 109961766567966) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551710789) (lf 1098953083654176776) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638241481) (lf 9002812839971183280166) (lf 15638241481) (lf 15638241481))) (node (node (lf 7748434236364146507923) (lf 900827140072210486) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 92487031319406406334308386) (lf 9371954894725486215220) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 123709085573325) (lf 8707800028486463782924) (lf 123709085573325) (lf 123709085573325)) (lf 139104664576181))) (node (node (node (lf 7158066364012550996100) (lf 3326217) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88521357582479) (lf 116557896908816) (lf 88521357582479) (lf 88521357582479)) (node (lf 1126003273486450842) (lf 138552693194836) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1007643) (lf 103365100175396) (lf 1007643) (lf 1007643))) (node (node (lf 110512261243017) (lf 3408201) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339370061861) (lf 1008898681950502940) (lf 31339370061861) (lf 31339370061861)) (node (lf 13490512007) (lf 6493884492663606050824) (lf 13490512007) (lf 13490512007)) (node (lf 1892515) (lf 1099008062188847212) (lf 1892515) (lf 1892515))) (node (node (lf 927828394254614662) (lf 3359103) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 130304812884133) (lf 98967321215016) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960662733) (lf 6493920523659648335884) (lf 130306960662733) (lf 130306960662733)) (node (lf 15772246187) (lf 936842186350592042) (lf 15772246187) (lf 15772246187))) (node (node (lf 117110136283269) (lf 109964249595968) (lf 117110136283269) (lf 117110136283269)) (node (lf 8929061901273685835922) (lf 112162400469046) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1745107) (lf 9002812826777043746830) (lf 1745107) (lf 1745107)) (lf 2023607))) (node (node (node (lf 10000375941) (lf 3424537) (lf 10000375941) (lf 10000375941)) (node (lf 303139) (lf 6641584554839210524696) (lf 303139) (lf 303139)) (node (lf 4362559519) (lf 122606285078542) (lf 4362559519) (lf 4362559519)) (node (lf 1810525) (lf 1071947981517602854) (lf 1810525) (lf 1810525))) (node (node (lf 11476787339) (lf 3424597) (lf 11476787339) (lf 11476787339)) (node (lf 97318121808009) (lf 113254932676636) (lf 97318121808009) (lf 97318121808009)) (node (lf 99135754527527676485861384) (lf 87970057486344) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852564517) (lf 792723698129174564) (lf 7852564517) (lf 7852564517))) (node (node (lf 79724190736521) (lf 878301993096364056) (lf 79724190736521) (lf 79724190736521)) (node (lf 909361) (lf 810742495222071340) (lf 909361) (lf 909361)) (node (lf 100949364644900102929465414) (lf 1062937482385784844) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135037413930401964) (lf 8560226095687728234544) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 12282175639) (lf 1135020368882270286) (lf 12282175639) (lf 12282175639)) (node (lf 99517816152213) (lf 9371846811632964010042) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406036) (lf 1098966279941685268) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114833147))) (node (node (node (lf 10134610055) (lf 3260709) (lf 10134610055) (lf 10134610055)) (node (lf 125905692598437) (lf 9297978751853001097240) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523276319) (lf 129756533358700) (lf 8523276319) (lf 8523276319)) (node (lf 1135030266232471756) (lf 1044931881311469616) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 81000834017453136196747268) (lf 3539297) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 129205167038635) (lf 94568603549726) (lf 129205167038635) (lf 129205167038635)) (node (lf 7969930299079227113608) (lf 747672308692598792) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040927463) (lf 1044925280483213348) (lf 16040927463) (lf 16040927463))) (node (node (lf 97317584773257) (lf 819744752982736926) (lf 97317584773257) (lf 97317584773257)) (node (lf 4362477609) (lf 9297978767246163886132) (lf 4362477609) (lf 4362477609)) (node (lf 8781650092566125297806) (lf 9002776796880513089548) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880243) (lf 129754989428792) (lf 16577880243) (lf 16577880243))) (node (node (lf 88520954929301) (lf 711647907975233552) (lf 88520954929301) (lf 88520954929301)) (node (lf 7986421815) (lf 1144024264971190336) (lf 7986421815) (lf 7986421815)) (node (lf 1728711) (lf 8707628896098669903892) (lf 1728711) (lf 1728711)) (lf 16980598973)))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 1204357) (lf 1204357)) (node (lf 12550660251) (lf 900799095143661584) (lf 12550660251) (lf 12550660251)) (node (lf 11511025036863824265240) (lf 9371954905720602493000) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101272265) (lf 1044938477575929876) (lf 15101272265) (lf 15101272265))) (node (node (lf 92918464454791) (lf 3408193) (lf 92918464454791) (lf 92918464454791)) (node (lf 1035927981061849222) (lf 139648178307096) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111747289221) (lf 122607492333618) (lf 117111747289221) (lf 117111747289221)) (node (lf 843877) (lf 127555966599272) (lf 843877) (lf 843877))) (node (node (lf 87420906365067) (lf 3309941) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318390292621) (lf 113260301500446) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 1062952875280138248) (lf 44535388872717) (lf 44535388872717)) (node (lf 1049465172316979368) (lf 1098969576328593446) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 29139004497941) (lf 12214255651) (lf 29139004497941) (lf 29139004497941)) (node (lf 100617462112403) (lf 7822257256844736544822) (lf 100617462112403) (lf 100617462112403)) (node (lf 123709085573265) (lf 765699907113009166) (lf 123709085573265) (lf 123709085573265)) (lf 16443547829))) (node (node (node (lf 2483101701) (lf 3293453) (lf 2483101701) (lf 2483101701)) (node (lf 999887088878010510) (lf 139647641436176) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 103916399665325) (lf 139654889193596) (lf 103916399665325) (lf 103916399665325)) (node (lf 1810635) (lf 1062939682751217700) (lf 1810635) (lf 1810635))) (node (node (lf 7379454317793297612932) (lf 3539273) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 57728185999397) (lf 11543085084) (lf 57728185999397) (lf 57728185999397)) (node (lf 8486430125394151096454) (lf 720654014831771656) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990851) (lf 846768000416923684) (lf 1990851) (lf 1990851))) (node (node (lf 44531361898509) (lf 79169333723152) (lf 44531361898509) (lf 44531361898509)) (node (lf 8707655931444491223180) (lf 9371765736944066543656) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793800333) (lf 8707529812508821061644) (lf 121509793800333) (lf 121509793800333)) (node (lf 13429788191944845590572) (lf 8707800044979138199594) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7822230218758660702340) (lf 116561319460928) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64325255864371) (lf 116560447045686) (lf 64325255864371) (lf 64325255864371)) (node (lf 1744981) (lf 8781587005880947834894) (lf 1744981) (lf 1744981)) (lf 17114783927))) (node (node (node (lf 13221666949) (lf 3391773) (lf 13221666949) (lf 13221666949)) (node (lf 1351843) (lf 7600815246673852039192) (lf 1351843) (lf 1351843)) (node (lf 8523358263) (lf 116009215361044) (lf 8523358263) (lf 8523358263)) (node (lf 6510321693) (lf 93469226237994) (lf 6510321693) (lf 6510321693))) (node (node (lf 7453250302387237781643) (lf 3408215) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 792726454291169416) (lf 138546787123228) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 114912455614601) (lf 1044923083607834632) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241477) (lf 8707655926492527198244) (lf 15638241477) (lf 15638241477))) (node (node (lf 88520417992841) (lf 13087473688) (lf 88520417992841) (lf 88520417992841)) (node (lf 7449436199) (lf 11543248940) (lf 7449436199) (lf 7449436199)) (node (lf 100949364644899552838074382) (lf 6567779557548658819084) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449927759) (lf 1062947375842525234) (lf 7449927759) (lf 7449927759))) (node (node (lf 12282224791) (lf 1144030866671910996) (lf 12282224791) (lf 12282224791)) (node (lf 134702859460773) (lf 8265096210403906191418) (lf 134702859460773) (lf 134702859460773)) (node (lf 974937) (lf 738671706507608084) (lf 974937) (lf 974937)) (lf 17114816755))) (node (node (node (lf 13356032135) (lf 3211559) (lf 13356032135) (lf 13356032135)) (node (lf 125905692565637) (lf 9297996766251510611992) (lf 125905692565637) (lf 125905692565637)) (node (lf 565315) (lf 1004400584444756004) (lf 565315) (lf 565315)) (node (lf 778271) (lf 97867272749106) (lf 778271) (lf 778271))) (node (node (lf 112711552835723) (lf 3178857) (lf 112711552835723) (lf 112711552835723)) (node (lf 1053936882281627786) (lf 100066161770526) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560262142083443753096) (lf 6494019600652427411464) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911047) (lf 1062952877159186468) (lf 16040911047) (lf 16040911047))) (node (node (lf 6493974569610265067656) (lf 10940039198) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 97318390276241) (lf 900818886352961588) (lf 97318390276241) (lf 97318390276241)) (node (lf 44535523156041) (lf 7674638245168773726220) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727329415253) (lf 1098992666072973368) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 119307280490633) (lf 1143993478645252112) (lf 119307280490633) (lf 119307280490633)) (node (lf 135252212596902) (lf 1008919572671742016) (lf 135252212596902) (lf 135252212596902)) (node (lf 1826967) (lf 792714902036152340) (lf 1826967) (lf 1826967)) (lf 16980484285)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 1279038238836817932) (lf 9664200720) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11585104749883086422042) (lf 123158993305676) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14564270233) (lf 9002893894868871446548) (lf 14564270233) (lf 14564270233))) (node (node (lf 84122371432581) (lf 3547567) (lf 84122371432581) (lf 84122371432581)) (node (lf 22542605918217) (lf 927828389891653660) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412634141899923931268) (lf 134154579509304) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892581) (lf 1044942876427747396) (lf 1892581) (lf 1892581))) (node (node (lf 113810124972175) (lf 3187075) (lf 113810124972175) (lf 113810124972175)) (node (lf 130304812884139) (lf 139648580960286) (lf 130304812884139) (lf 130304812884139)) (node (lf 100344827939107644646129676) (lf 8707800026287440527368) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040960235) (lf 6567833617236861780010) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980840614172431630340) (lf 102265520652346) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 102816619585683) (lf 918834384642506806) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085524113) (lf 882793497424855054) (lf 123709085524113) (lf 123709085524113)) (lf 9298262528114529304756))) (node (node (node (lf 4630618117) (lf 3522833) (lf 4630618117) (lf 4630618117)) (node (lf 123705863954577) (lf 819738698689249304) (lf 123705863954577) (lf 123705863954577)) (node (lf 103916332548268) (lf 116009215262728) (lf 103916332548268) (lf 103916332548268)) (node (lf 1827019) (lf 792724804620124198) (lf 1827019) (lf 1827019))) (node (node (lf 1006739467) (lf 3359055) (lf 1006739467) (lf 1006739467)) (node (lf 57727649128457) (lf 837769590141796380) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874309) (lf 666607515399782408) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315726437) (lf 6494019616045590200356) (lf 7315726437) (lf 7315726437))) (node (node (lf 26939175837705) (lf 878301992559493136) (lf 26939175837705) (lf 26939175837705)) (node (lf 3288686631) (lf 918826688061112360) (lf 3288686631) (lf 3288686631)) (node (lf 8117504253868195217548) (lf 765699906978791436) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639725) (lf 8707664940288851722288) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1677910035) (lf 139648916504640) (lf 1677910035) (lf 1677910035)) (node (lf 31339638464533) (lf 138550679928886) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762089264516544363790356) (lf 792721505279934484) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2007273))) (node (node (node (lf 1543577607) (lf 3522845) (lf 1543577607) (lf 1543577607)) (node (lf 1351717) (lf 810731500105793560) (lf 1351717) (lf 1351717)) (node (lf 483383) (lf 1062965520469164052) (lf 483383) (lf 483383)) (node (lf 8389369933) (lf 1044928582776586282) (lf 8389369933) (lf 8389369933))) (node (node (lf 15944059559941) (lf 3539291) (lf 15944059559941) (lf 15944059559941)) (node (lf 1044931881915957384) (lf 13825064988) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 114912455598217) (lf 6493992579054663139336) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676901) (lf 7231925407792333471780) (lf 15906676901) (lf 15906676901))) (node (node (lf 114909770817679) (lf 113262784528412) (lf 114909770817679) (lf 114909770817679)) (node (lf 319503) (lf 138550008840236) (lf 319503) (lf 319503)) (node (lf 131405666967751) (lf 8707601870102859120652) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773452495) (lf 9002893911361545863218) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 31337759301653) (lf 17046683683) (lf 31337759301653) (lf 31337759301653)) (node (lf 1098981675319574692) (lf 9298167921729048674362) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 581655) (lf 9002749779680795328532) (lf 581655) (lf 581655)) (lf 16846250171))) (node (node (node (lf 40133852209159) (lf 3309867) (lf 40133852209159) (lf 40133852209159)) (node (lf 8412490009117514285188) (lf 1008889885857677336) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663171) (lf 1098994318561935396) (lf 1663171) (lf 1663171)) (node (lf 1826975) (lf 1044932980823097394) (lf 1826975) (lf 1826975))) (node (node (lf 112711552835717) (lf 3342697) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131685) (lf 9371783745845017919518) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772262603) (lf 7674638242969750470664) (lf 15772262603) (lf 15772262603)) (node (lf 1621353597059760200) (lf 9002947946860493013028) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1204243) (lf 13087604776) (lf 1204243) (lf 1204243)) (node (lf 11879645328) (lf 12080119860) (lf 11879645328) (lf 11879645328)) (node (lf 44535523123217) (lf 8707664920497642422284) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727329169461) (lf 1062957276816310340) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 972865490711134356) (lf 86871082516496) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1107986125593821334) (lf 14227767360) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798002143725928598) (lf 9002803822876323872788) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 9335178535360133824700)))) (node (node (node (node (lf 1335435) (lf 3178761) (lf 1335435) (lf 1335435)) (node (lf 1279072873654419468) (lf 109960827043856) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 103916399583387) (lf 123159127523406) (lf 103916399583387) (lf 103916399583387)) (node (lf 761883) (lf 765702107344224292) (lf 761883) (lf 761883))) (node (node (lf 110511187370117) (lf 3260741) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727649128487) (lf 1134993975837704220) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302198343) (lf 1062965523690389572) (lf 5302198343) (lf 5302198343)) (node (lf 1876131) (lf 1098992669026058320) (lf 1876131) (lf 1876131))) (node (node (lf 7600770206283894702214) (lf 3416479) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 130304007577765) (lf 9371720700947792756776) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 6493893502061884063756) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846282987) (lf 9002803834970951778346) (lf 16846282987) (lf 16846282987))) (node (node (lf 117110136283283) (lf 927848738104918074) (lf 117110136283283) (lf 117110136283283)) (node (lf 6863008549520194945170) (lf 1135007169977516086) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1008921229187940496) (lf 846767998940528654) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 8523800631))) (node (node (node (lf 9463472261) (lf 3293461) (lf 9463472261) (lf 9463472261)) (node (lf 123156108132504) (lf 6198817661073102192664) (lf 123156108132504) (lf 123156108132504)) (node (lf 1135011022429913260) (lf 122604673761288) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 2056395) (lf 882796797167697958) (lf 2056395) (lf 2056395))) (node (node (lf 10403029131) (lf 3211601) (lf 10403029131) (lf 10403029131)) (node (lf 128104447402149) (lf 102258876825628) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874249) (lf 747685508200841224) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852630117) (lf 7674611236765148987428) (lf 7852630117) (lf 7852630117))) (node (node (lf 10035389073414974177288) (lf 1144021517400522768) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 401447) (lf 1144006672785080360) (lf 401447) (lf 401447)) (node (lf 8707854109071898083468) (lf 103364831576076) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307497500845) (lf 1062946276330897456) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3691241495) (lf 13691805772) (lf 3691241495) (lf 3691241495)) (node (lf 11363716797751741415444) (lf 12482773050) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 134705007206549) (lf 882793497827508244) (lf 134705007206549) (lf 134705007206549)) (lf 2056315))) (node (node (node (lf 9597689991) (lf 3522847) (lf 9597689991) (lf 9597689991)) (node (lf 88255274378863047984037892) (lf 6863008534118911098904) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1040443) (lf 122606553661476) (lf 1040443) (lf 1040443)) (node (lf 15101305037) (lf 96767761121328) (lf 15101305037) (lf 15101305037))) (node (node (lf 42334217805837) (lf 3440993) (lf 42334217805837) (lf 42334217805837)) (node (lf 3020251147) (lf 16912449564) (lf 3020251147) (lf 3020251147)) (node (lf 128107668971721) (lf 7674584199774221926408) (lf 128107668971721) (lf 128107668971721)) (node (lf 1892455) (lf 8781451909986754379812) (lf 1892455) (lf 1892455))) (node (node (lf 114908697043081) (lf 1335324) (lf 114908697043081) (lf 114908697043081)) (node (lf 1450033) (lf 7379517383576880857140) (lf 1450033) (lf 1450033)) (node (lf 131405532717199) (lf 765688906225369100) (lf 131405532717199) (lf 131405532717199)) (node (lf 139654017630414) (lf 9003083062545895768114) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 10330573011789929414664) (lf 1144052856904466556) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1499191) (lf 918844280247222336) (lf 1499191) (lf 1499191)) (node (lf 1827033) (lf 6494019607249497178132) (lf 1827033) (lf 1827033)) (lf 1711436586065756252))) (node (node (node (lf 40134926082057) (lf 3162419) (lf 40134926082057) (lf 40134926082057)) (node (lf 3691323431) (lf 109961363914776) (lf 3691323431) (lf 3691323431)) (node (lf 97926681115941660810297348) (lf 122606687027238) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457348696) (lf 107762877497400) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 918828891648401546) (lf 3309933) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 59926403964965) (lf 1008893184392560670) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772246155) (lf 9002812823478508863496) (lf 15772246155) (lf 15772246155)) (node (lf 1621353597059530792) (lf 846773498109362214) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 10403094675) (lf 1144013272338382900) (lf 10403094675) (lf 10403094675)) (node (lf 30240126951443) (lf 7822347327737772490804) (lf 30240126951443) (lf 30240126951443)) (node (lf 53331750395921) (lf 1098955282677432332) (lf 53331750395921) (lf 53331750395921)) (node (lf 13724936101521842143284) (lf 1071986466303623276) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1269787) (lf 810727102059282448) (lf 1269787) (lf 1269787)) (node (lf 35737953558569) (lf 1135030259721961536) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973385241) (lf 8707664924895688933396) (lf 5973385241) (lf 5973385241)) (lf 17114783983))))))
set_option maxRecDepth 524288 in
private def p30425 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3452388c8110e22104c1d4824f1fde34047dc8cfd1a26346c1dd89009a27093c7ee4901997201340c0827b0d360e9247cc24f1a2521b640d8900902f245c4364811849633cc802824d19fa092c7ff8cf28e230ea41388cf7049e23e438882f504ea09cc36b80491a2e0c1c6554711875223e412787110dae09d41938d0a8e2323e44088d1b102e401467987111a2e1afc1d488ff1a223e4465583251a153e4605c85131f9e0b8a47fc24f00a21b7413c482f8d7e11bc01b851309021ddc39948179022346c1d4824f04e6013465c83bb1a011c4668b83a9049e1c4438a8cf3200a3e4413948119a2e0ea412786db04ea09e4014804900a201346558d111972204438a90069023345c360851308de1cc447e88ff1022205c44e882f0902065407380b9200f40146794fcb85ea09c467b824f001a030413d8cab0dae0c1c68b48f9a00e33f447c82f51a023ee61d4824f075a0ebc65c900f1a3523e68038cfd075209c4127901119e63f2c15f8d011a2a0eb41d78d0b1972346c02686db04f60c941938cab1a2e02e435b871505c621cc40688f90e62140c2898fb91a21404668083a9049e0eb41d78d0b1972346c188900f809a1b6c13d500d88ea01ac2b086ef095d1c6e7f08cf28e331c6438d8644a01714fc6794fefa00a3fbc679500983a20fd2803cfef19e63ffc802c3111a153ffe1d4824f1ffe1a6434d8d0b08320e9400e82f09fff0ea4127827b001a003c7f083a50d520bc27fcc049195600341388cf7049e0c1c6858d1708323fe27f8c24f0db61d9413d800f07453fbe138853f867233da138c24f1fde14fc1d48271057624267ea8cea8a7f3ffc80282bb04e2242429f4fd78576093c7eb82770d2e1a647f85005857609c47f7824f049609346798cfd1fae09dc34b869905120e341764fd78016003414586a105dd242615d82711fde093c209890919e60bb41758699001a09da484c415121109c67f78fe71a22093c13a827104e514fe680853f07c224267eb8cfc8a7f14fc7f78fff05763f9c68890051fae32e468d85b30d8a33f43b1900110fe2034484877aa00b3ffc15d8fef049e1b6c13a83cf1a15400e38e82eea00305e41c24fd586963f546794fff9fde33ac7ff8cf3049e3f561ac83571fa93ffe1a58cea910f21fc48b88869ffb11cc02886dd092d3fee23980510dba12627fcc71d05e13fde09483749feb182c2e44ff391de1be241fc817107d3f5e1e08d0a9f13245c4394b498dc61be229fcfef049e013429f8d170dae09dc13d82bb05920ea41e383d319d6345467e8d1b0d723e243ec87450e2e1c7468c834f19e5220648c88808a7f2d2429f44ef849a0a8c1f184ee9f131d8c1268ff51a0114fe29f8cab009a3fbc1278273057633ac7c48fd719e53f6e33184409faf3f5c07c8fd982c233327ebc0bd1fad3e267f7824f1f1214fc6558b6181820bba29fc72b009a3fbc12780d10a7e33cc5a4827b04e63f6c34d86d10dba1b6c15d8d110a72342c2898fd91a0233ac67e83e31fe62d827fac29105760b246758d1507c61de4484880d10da21fc277c4ef000e0e227f9c7a707e617943de4ff185160054177453f860214fc5a4c3cd1a1514fe068872b009a3fbc680824f04f609cc34d86d10dba1b6c15d8d111a36144c29c8b49075e33f47c387a70f7a17941fa45398a7e18bc29c4fef8636342a7f6c8d9105d3fae489889c9fd31d941d24271809a32e40248cab00520034237824f0d321ad436b86db04e2345c68d85130b66120444c889d101a204443988fd05de33cc125871501720c04171873308261f6421f8d0a9fcf093c02886dd04ed3f9647e8fe3922621927efc727019a0bc27edcfdb19723f7c6804fe18832342a7efc3ad0776342c67e8d1b08323f7636d8765074a003c13d4fdb809a09ec34d86db1a02346c1d78d0b19fa3f6620c8181074920a6414889901ce06542404fd7869a32ca7eaccb31a323f4e0638fd18e460bba7e7c73110e6245c47c4d13873e0e84007869b04f5216632e86070d191d1e3a386990e95049649488588247048c00a812499df11bc01e848108fa33bc25b85b3197133be68d84b71a25338e7e78ce3067e33ba7e7c34b067233927e6c0c70e3a0bca455c90711553f2e6758cf7066e33ca7e4c6710b4e181c2fb4fc7853e0a4c6704fc58ce2161c27a85649f4319cc7d04fc381820c3c07c44d989b213242fb4fc18e461d6a7dfc7d70faa1aca7dec73d04623eee106802689df1b8c14044e989de17842744fb988e6170436c849a8e3f1c8438f86449f6f185c0fc4fb58c2e07ea7d9c8dd0e03247c46246ff8e021a3c37f4fb1841a033a7d7c6550b6e08647d6c8c7122a21427d5c64f043219f47d4c84f1f4f247c46e4fa589e614527d1c673094613d42c285649f43128c2b44f9f89463e76338858b0ac93e6e3e687f69f331f4c3b483a49f2f339467a82a319f11d7e39182f28ebb1d7c350875c9f2b18640fd4f938e4e19120fec8bf05e2108432241f383fa17940f948bf883e032c17844259136246445f4423884a190c211472f8e2a1cba7c8c00d05dd1cf60e4820b04611cee3aa81208e6b1cd439d86b28e6f1cdc39e86b29f1f083c1154f8d8cd217ec324867e9f17192c2bf85148cf7180c33d40c3817e030c3224f898d5a1a64026827a9f0f06041d14f85848e097a7c1c04701f5) (ReplayFast.packedGroup 6 0x644679c5a119e540fe3e187dea07b0e34213503b8c3207da81bc619196540be106810f045133de2ff85a119ed3f663248fd8924f24a449350218f4e3fde0e78fe1871a0fc27ecc1931a013f5610786771f1e109c0e481cf07453f2e0e78f8e9f73180c33f4fa7894613b248ec91f1239346e49088c70b71346646e8f8c9a2f232447289230fbd34563ef8cb91f19231e48a88c69a0316842fd85b91f663e32495c91d123e24aa67bc5b903c22316462891f108933ce2dc8cef918e2454428821a99d71f7c33f8cb99f4e2472659c1c703ed32ae1c684409883169c3c6871f0d652d8631387de968f1db43ef4b459f52086a427c91f109d2c7e0e38b1b8f5e0fc258cc7c10fbd24460e18f8e89ff13fc32248598ce22162486c49f09852426106822a84bf00f412f49018cc2120c2e248a189fa3e7a444c0c11fa12196391875890930944379891084e31e94138477f8d521ab40c283a48e37011c080453f91ca2122299c25301820c541784439829603e2208c3291f95040e38e80c106320bc205ac0b519ee040c19c8cf2881b3ee44314103820602d467b8255068e0d14480410382061c6a1aec6ed1881040e05a853e81ff03fc006810284bb18542fb40b5816a33cc2068ccd06a232cc0aa8374816b3f846858b1912120a4412e902f081a0d7405a8b45088a2d1a05acd011a2a0f1468d83c3197240bc0cc8cdf0d7a2c6c4338905121a2194489882d10c62464444840d0822066466f8cb9007210341ba80b51fb232aa208c19919be1af421e87d90efe064420840b5881a02d467980b91fee038205ac40d04aa0bac1ba80b50a650d76817825d16320a440cc8cdf1212345435e8b1b10d22364450840d04aa0d7468b8b1f19e60bf465587ef08721d1c1e283c30a0614c46774b1f8e3a0bb258dc19919be091c7ea8261005200e45b08cb89213103412a82c312112c6658c8d010332337c1578d191a2910e63f78438963310340cc8cdf19d633cc6858b1905fa32ac666816106f12c662068b191636112458f880308793f560cc8cdf048e0f141e18d1b19721b1c01c826099d7103412a82eb05da3f5400a86a1051633aa12ecd0b081a097468b87ef087934660cc8cdf081a340412a8291052a33ac3768873196634641a88cf29a330bac00a828a86bb06648108cde84bb097468a840d06ba33cc666837506e605541618cb3069a33aa1aec40d04aa0bac17680c70e4632cc1ae8d1884bb103412a819919be0974810c2ff061233cc8108caa84bb34040cc8cdf055e1b0c0ea902f048e0974431891911121046208844b081d40be680819919be0edc1dc8cb91a36204612a9036881b40ec675903d00d220442068d0a90e71bb41618fdc9023340412a819919be0a441578811051510368178cf3064232ac05c819919be00d41918d170e2a1b0c17a8d0104aa091c12f886110c6245c48c887311120b8c2098457088a40fc8208fe91a360ee420650419a020ea4206503f9a02066466f818119720edc206503da05e33cc1a88cb2a07740bc1a58cf2a073047403385f6a06f06041e58fe8a06b19742e350338f4e40c630a870d0f7940be1868d0aa05b031c177502b88de144c24050298a06038a7e5c04702023f2c2204d118c8a030c28f810099df33bc688502791b22282299c12901c1148629085330c8940960c09023808e06a2810c0c105d5407e38a8732a03b129c013501788de16cc23f500b816e04b407050058c1217da7fcc04f0b8206c2488c06f051909c637985f6833309c40cc900a9037206c48848f3922623ca67ec7170e89310e1098211004d3106034828e96c306040d4482b923220aa407c6a90eb1202e4058008833309c467b8d0108d640140cc8b4e8e9708442134711901e00220fec6d70e8906661388cf7049e0bd40cc86990dae345c18382fb19562d8467941999a160bd41388cf70a5a32e40cc8029006600ec6558d110e22345c17d81fd19e51c46298874a83fb093c6208c43018207f4080419985ea14b465c827119ee093c0cc8d17060e0bec6558cf30092030413d8101078233f41e78d1b0182093c6208c430e2216cc7fc47118a06345c35f80c10e22093c6208c431ffe20347fccd1103fb14bc28f81fd0e4a191420f82ea8937244c47e419985ea14b465c8711049e0664655804904f60f3c1e08d1b19fa126c3a585030a6234443628fff10191d2e0248c41188604043a58fcb8fea1fac061487f92162464478449b8b5e16cc68884730a62126a406c46f0d8a16cc240419985ea14b465c827119ee093c17c8cf30e3a066468d83cf1f960bba296c24f009a0f3413d41998eda0bd41388cf705f233cc127871d117e1c446208c430312066413d83c119fa2034688852d10fe1472296c47309361d247fe86630c12171a28ec52d0a3a191243fc71d049e1084176480d82f21d8c17a846f0d8a16cc7ff84810a06037c3a487d9202d06661388cf705f233cc17a8711049e00340288ff905e2344467e841308de1b142d9824d0ec605e41c5887f101a20ec44c819901be120280dc91710fd207640e884aa03318fc29d50178efa066441fc83f121d405603585f6a02711cc24d501180de17da807c6e70e1d401e482890c9fff1d8c409c89f102624343bd4fef849e012419282729fbb01a41454fb9923221ea480cd191966031c3af48118dda)) (q (ReplayFast.packedGroup 6 0x19dc7de48f78b423eba476c6691f5523ae3248d0091d3196c83b48e58cd241c212fc6c904bd02ce33b80b291b31b048154897853a3f1a126c24d20011a0e3348682871309341c44387849a0e1a1c5c24d07150e16126838485c7092c171447d88de11f223fc46f08fd120623784808a9319ac2a445b98b4216e22dac5a10b691a063348680844719bc11147fb8cda1fea2a7c66b0a9d1536335854c8a8f19ac2a3454b8cd6152a130c24704c1096e123825a9107225c441485591ca2152456c8e51159208e4898822919f2464467471192321c4246bc9191215226e48c889a90c7246443148d5923223ea459c907116520d648388349073247c41c48b1923e22c2452c929114905ee494817a911724a4445488d911a23da451c88d1145128646c84a0904b2364412483d920a20f234ac9170d29202e48b880a91a7245c481469591d21a52468c8ed0d29233e47586948c53235c31448a591a618a241cc8d50c51176e46885da9033233c2ed44a1914a12820bdc83902f5002640c800885031b8c124c24905014406301867d8cd219f2829c6090cc2414a87fc1c3045512263318488a0d319c483449098cee2422825c2552095203601d880c86bb09441ae502d84a640b27eec2511fb9222612988889f9b094c7e64fe984aa3fa2689c3c91a253fc61e48ff0a1fb1bc47e04f9984aa3e623afc2530ebd09ee127827a84f3093c13c449388e6124a24cc47309311dae2d5876a917f094c45f41878b5a061a13ac24f04e909de127827684e7093c139428d84a20a32147c251051d0bae12982ea8d1b19c4346428b84a20a2a144c25105110a1e12882868b97169c2e545c58b4e17122e4c5a70b91140623b8500892b11cc24a449788e6125a2b2c6730ac912be23a84ae85e7094c17942ed84a60bb2178c25305e10bbe12982ee8acf19cc2b345638ce6158a2b4c6730ad115ae339856a900319d44004cdf8332337a1d2c25507490e9e12a83a6874709541d1439f84aa0e7a1d0c25507413e1e12a8f86a1f7071c7ca422f8cee08ba114c677045108ae33b822a845b19dc11650e58c1e439282ec7a920b9040e129810290e709444394fdf84a63f7a7ebc30b1fad1cf633b873c846319dc11850f9894a17da87bc2230c4a152233dc6030cd2078c832867aa1eb13d429d4793807e02a2244c5a70f261222879c673094617da878c76d0f7943be1dd83bd1dc53abe1528eaea1db07dc0fd819d210d40be33b902ea1d713442fb50e9839e0fc2873c0d108f21cac29c4d1b8eee346a872c6710cbe164434650a98cd2100c854489d8402086a24dc49b1139438e32d904899e71ddc67948b59246239445a4d1b8b42196c68d50e19192248a86fc7c10cb61f7a675c66919d543760e381f89a371f7c0ca8d1a9f7319a47dc50db821e044c0134cf38cb633ca86cc1c31f1d19fe334867ea08f411c0ee50d7846a3f2a488c671046a244286ac65503224122839c24f20e53eb60c49054922b1f2c3e486b29153245445445b78b4206448248fad0b6d434e83281dca1a318140f1484b9096130c44b88aea19f239c8248857912e215a866c851108e0772865c20b1f75416633b84a30b1a41623cac60d0f2943260798026a18f16842db50c581b60872859d0b308d9430e45b8832a123196484850c1831241be305906ea17f093c1eb4cf3832a33ca85bc195043541f61eb90b707b1205600488d910291e563ca907c9fa3094c7e850bd837207822e3c5a70cc6171a85dc4f90c8942e60c4821aa16f013413b50ab8cb242aa464c8e5119120de44b8836916f24a445b503d8f9a10c481e5003807e03e20f2c253200507760f285d103b942d6313861d043542ce0f090b1908e2242837c5a720dd42be2bc864f0cd213cc8568833106a24a448388b711c215242e6867ca0a7169c82950ad81b615cc0a049018b4e2402855c0db043d42a60de9066a14f200c85345c3871a2c7a244c4890b853f4e3d78fd320b5429e5ac8453169d41be3c4906ea14b073c3d383f4a0ff17fc83f507d8b4e198c83e50a3838619dc119822903f607dc08790a29f2f3c0c15c8f96a147066c84350a186ce11b284fc191043542762d3907ca137129c0f04fd38fa6083c7e99096a133069c0cf8026a12f19dc0e7820f046142561039076a12717cc2f883f0a123036c10c43ef89ea19121f6c3ed0bea0fba847c85511ca248a846c1c70c1a07da7e5c6771f95422e2ac8122a113028c7da5087812e023401350858c2e07da442c9291109233649488cd0bb5420e3d487ad0d65171e30685c6912b225c44a48bb920e22ea840c07d03c541fe0c881e09fa73f4c2144f8f8cee3e3a83ec1a50b8d41ee2d58644a0f31bb43875077831e086a83ac07d03bd41ce3688274a0e318042c0867ca0df198c2e34fb98c9e3ee2836c611206b169c81a485f912e217a835ce7d1d260ee471350698cbe165434650678c9e180c7dc81e120cb237c423c915108d418e3d287a10d6541863e887cf0d65417e02381a9003a040282ec5ab0f9e1daa7fac5a71fe9416e33a87d31001416608b8564a0af169c33085c6a0ab169c2e350538906170a828c6cb0e89413e03981e2a09b169c2e148e391ca238a825c181073d4126103821aa08f086c253c84f108902ce0e684a70bed02c6058800b0165411603e84c2a0871e143c786b2a083) (ReplayFast.packedGroup 6 0xac414c8ce499af426c66b40af808202ba938c3dd03020e9a932d27124ca358417f8d52a4cb0c0493252719b063bbc17e8f2ca4df003400e81aaa4db002c00b81aaa4d70894062811ca22f17ec88b5269906e239a933c6db04e949961848ebc9bb70ed46ed5263908a213c10b52619f52087277ccec31df20bec768525f8e460bb292ec2ff1b89426e1528ea89ea3475484a4d77858e09ca6aecd5d1ea20bfc17e8d769ea33b741808d4e9abb3c8c75c83091ab93cde301909a9c0338047a88f3705ee3b727a8c2fb05fe3b1278bc01d036138067918f17060a3ae26fcc0c3246e03e26e6cdf91c023b841dd8dcc9c030ee41db8e009bf33d446fc83bd1da535a692e8d4f05ee35a292ec2fd05f23b1292dcd5d1e2e0c0c75c518d808e06c210fc6f12319085e10b861f043d495e2f981c9039a495c2b252598236495e08c8026a4ab012c929c0bd01f5494647a86faa49f01342e5524d809a01442e2524b8d4a1aac3ad52498d321d6a923c28f0f5a1bc44005243a09a490c82a5245a0aa41340c09243809e06a2920c6310c6610a291fc271051d48f606d857d027d48ee39e923b046223ec32084ab0ac948ee2f981cd0aca48e627e8026920318244804e478682391a91bc0470096171286dd22321b63eee911822f045a07347dd52358132023c0135233817a0482918c6250a9548be301867ea45b1a6c1d0522b911a21aa914c20f0459489e2f285f309d5489625581150ac9488e10581c9045548863bb88eaa2531924894521fa37a11f288ac20b222948760dc91d2a3c7035c8f1521b904a23d290cc8dd1f71485e0de91d2a137063c327909aa42b082c322509ba1364252909c5590b3548460de8906a41f15c4279854aa24707348914cf7832633da906c5010c89345e68b85b8a4171f4440052098e5a1f827e6c32b1f9a0cd2901d2032416482478d520b85ee0c0c6b0520985fa35b2901cec924063af2903c2f7060a3cb2902c2ff1e89480e17c8d5283a705f40e95201809a47fe36d827aa3fb47ec234845f15d547ee231845708ca2bda26fc4df099a17da375c6eb0dd217da8fcc117045147de0de81e0a1c311ec8634b19a1c22c628fac00d05dd33de3298cf683cb0c640f251f385ce1aca8f8c1bd20fd47be103865b0439347668e8caf026e36428e9c18f120d34660c791d28367213c68c41ad8366003c0d651ed8322241a8f5c8bb0a9933de0de877719ed47a6376828ea3cf0e641c68796a3cb003405551e381b6034c8f0c47d23bf228c00451dd818e009a8edc5590b3907f638e81fca3b3064432a8201168b2d147dc51d7a1c647567d48fb899ef0ff467b51d387fa07828e8c0c105dd1e4e0318792a39f11dc32251cd821a088a8e5c6490cf9472639380cd05dd40f6107903ca38f012413d51c58e2e1aca385c70b090a13928e1c38d23831f4c2135171821245c42a551bf8212088a8dec8a310d546ee3ab87550d6546e636a8496a36f083408c8228a36b12bc2fb51b38f2241528d8c7c3114946be39584790a7945d68ba8222a35b13e429e51ab913a3ea433f51a9838a02b28d3c0550011469605e80f8a347071c0fd51a18946158a8cfc8dd2243213c48e9120a33b024c0e2917ca33713cc45251998f421daa8cbc5f503ed4656320853aa327127c88251918c9217ec2bd847b224d44a689485b8a31f126436a853aa31b01a4147518ba2ae1fda8c4c7cd08621fda8c3c0a103f546160ff8230a3070e643b551818bc217cc0fc517f8e121aca8bec61903f145ee36e9012a2f317d40fd48bb917623828bbc1c303f545d62eb8548a2e715c488251718c4a088a8b7c0db228945b623c904ca2d706e41009152a2d31b9c3ad51678e9a1fea8b2c04b092d458e7e382d8a2c302f407e485d893e042442e88a90989457e45484c2a2bb1e8c404515b8ca6064c3bb85b8a2b3073c58d51578c7e14f28aac7af1001454e0838222a2a322cc429514f8e1a1c2424b514d80be02aa8a5c0ab2293005c0d45147922a19128a2c659109e22c410c86250a29450e02380f8918b23140ee51418f560e443b5513f8c461fea89ec20f046144ee02080aa923300740d448b9818e3f4242ec85d117224627d6c76d1f59157e38f855f0a0144e625185649b5f042c6d7513789f214da89ac49f0a91233e37c88cf11e144ce36987bca2631b4c3a2512f89ee1912494c1d112513ece7d985b48fd71fac322512d8c9e19fc100912b91b6049411151298e02237433f5127a18e1c0446e867ca24b05fc11451238392009a890d0b50fbd447e49087dea23b21ac44686f8a2371b6424b440d9f0a10341b651198d7a3e1288bc67d1f6616e288ac1c9030d444e378828e91a3205446851118d9e125a887c60920a9443632d903ea217053c04c88faa0130a0c804510981820402883c0510dba09ea882c4f30a8d440e42788e8a203193c88050f7871a0fb2815c70d205613b2876d04d20aa069c24b5077a09a013c24b507189ea1592833c72b0a75410630a870d09d640ae2f887bca0031c342744fff8f4e1ef27e3c041008a17127dec1d11f5f01942fb4fab891a41327c8c2a71d0534561578e5e9a03128c2734c418e561f82494c1cb004d247e3c18c40905311bc41449198cd643da48bc60d21d9244e3608f909217193468a49078cd2419a482c6552081240e1d78ffe91f7))) (q (q (ReplayFast.packedGroup 6 0x457c46f535d8c9a19fa9adc6750f5e071c82d93598aae17da9abc50b04394d5680685f6a69713cc9a553538f6243e29a8c7af20b5124e36a8492a69f071c0538fb6a69b195c9044fa58e4e140245ac5731f49145e45a8516a69715cc2a45349912211b2307c60f0946162c273501d88ea40729a3c57d208920ae4158820a68b064c68b4b5586c62d529a1c36716811eb63d68800a68313cc45b88a50ba6441299fc1750ab205ba99ec27105194cc634b9330a67302f499c533b838e0fd299cc05f023949c6026827887af49c41eb511b83020e92143c287051201b413850358c0e40d488d8c80a66f03341795335849e094c195511189aa4442999c6d704f14cc63508742a65f1c74179532d8bc617941f8532b80be02a2994d3251d094c9e36d831d25894c966e281db19a14c8e28388a4a6430fb41fa81cb07494c36168930d05b14c7e3e187c117b9177e2ef8644a63b1a6c3548742841319bc104531b8dae09ea98cc2e508514c5e36d8278a4a319cc251900488e311c49285315997240fa989c991132a009a988c4a319153ece1608063015915ee2bd847b1f6619f2987c6d324174a4c9058742a61b018c14743d5849e0f5250fc57b143d4c2e832922ea6133f1c0fa52f38016003408e52eb8c1e162c7d352a59d2248163458f7aa3630bc434c827aa32f11d42d485f681d703ac0788026a30f0e4c0c34ef99df2461c18282f71e65461e7a482ff1e3d061e0e0818692b7178c8cb4959838a01c24aac25504a20fca4a9c1c725d607ea045c95912b6009a044c95512a6009a000c0890002022a104c209236144e60e3918692d30f741ea8765074d259e4b38969004d445e2c69138a1c308bc11685e50c661a322f0c58f0d1a17842f285650c8208a2328c65121c13f961848fe4a18b19648624d19837a3462485c777121532263249116913b0eec64445a585ee4812250c64f113905ee2d2817a88e311c4250528d8cea4bca482c6d912091e4e160879280c3018495244fd89fa4a326bbc0431aed0bae06382eaa60f073c115515b8bfe456a12fc24704bd236601b88d8a60b1d9c35486a30eb61da440051278bf619248934c818c0e3202900c3d3240112263048488a6070e5482e530186f6105c16d833107820cba97ac19525e948e62b48567095648e2802c5a72009151e2ba849f0a8d156e2ad875a8abf1914064855ea5ff1ebc7f052fd99e6189c68d52fb841e19dc3e686650c894be61078228a5ef08cc0e181fb205e421a97ac6490bf646aa979c5a908ea18643d185f6a5e311ac7b152ef8c0617fc4e552ed9ece3e041dc8eeea5d7178c1f952e981421c3a68bc7771a2d4b9e303865d2099375e23b86ab08ea1a942c78dd6a5bb07a42fb4dd78eb2158a66bcdcd1c160eac6eb4897858e09da154ccd725ba225c75982a919d9489e9138fb4a5cb4b8c79483051e314b8e17b82ff1e7d4b8693e832ca5a71ebc96952df9ad635f417d8d5ea5bb335c67c8ecd052e3c0a96dc64924c2472a96cc2c9258d4b5e30585c4a5ab18642d484750f4e4b4e0e385f6a12b44047d49094a5a3073c1fa52cf885e45fe13183d69917044427e8564990319742e249058b8212623f2c70522fd1f762ff89048c3b1f7430e87e49897029c38682d8867b0cf46408c8b06aa312a966c3c7084d10ae12a82530855079606081e48f2705743c952cb80220402964c0c105d54b1e36892c5809209da8fec6ed05110e2e3b1838aa3f71b44165804304ed321616291fa98d7021461fc82510d130f6378828c987730fc61d8c6b055a30f261dc2b3054e30ea61fcc8518e60aa461f4af78cea19dc57b51fb8dda018c1464af7a3f647f457b8ba098ff1bc41444c7d80d20a1a63ac041015931a663a8c6918fe321414a82ad18f931a663a829118d631cc14d82b318d24b0461d4c7f85220a4c15382a918fe4b0461f4c7d852231d463e92c118794b0e031828a989b018c143433d867a3132960c063257f1bb414552bd80aa021295dc12b00aa02025f1c60117c50e1e430901b070d4ae633a867110114ade36c87bca56b117c58252b38582018c958c6f105152bde33a867708a611442228af6990701641244c7b897e1bea626cc8306763132624c6e10df50cf63398677067a0d0c1a48c7b189201a405e8126a55f0a0c84c52ad8ce619d43ae51fd8cea19dc8fe52ab8e721aca954c0c70ebd49e63c89278a39717ec8e552a78de23f7264ac0c700d2049a63acc75192a32141558c7299130edc7784c7598ea32241578c6a98eb0a9c15a8c74a54b07a40e952a3805e3e127f2c6c325423f9439852a1806a3e12348c4d71ff91a3e34786910e614a7e042929d9146209a94dc613047241a294cc49f0aea152294bc7650745494e01f814724a54a561db83ad1d894a4e38b8742a52301840f480aea51f182c331878920994a3608c8fb0a28f19948a3528b89ba1b3c0228498a4f318640d2905724f21722944c6010aea19f2062c17f018a009a943c6010d054a160349246a50710bc8e152818c1a025c0d181f4a4ff35b476483091e8949f617682f301820cd293dc7090f7949e63d381c724ef1ef40fc9275808a1b3c26e8496a4e7056c0b48536a13706448544ce585e60caa670cce51dce3acc1508ce099cb339414a82ad19d9339668182971e15335e66b82ab053e0adc66a4cd799ae) (ReplayFast.packedGroup 6 0x2b2054c015001a02a2a29c179032d51463b18388a89f1af4130544d87c650daa25c29504c1495692a925309cd51260e791550c8608c28fbc40123ed42063029080a88f017c9195445838607ec97b944382a651061058228a2eb1a8c1d248c5832623148ad45e1916e049410091748b1f163c2f05369838a08cc0898228a26f028c30b8661090624042c9936909ce067480e80ed226d46a60fb91a903e5407e19292c6907f0bfc80f477d82f216cc3b18197107e1df241ec197107a120202dc05b010d129625284eaa87f0f2c7c3543d802e0074090532fa65e0cd2895c20122561a02a1dc24f04a20b3aa1cd0ad24d349a40a04b47968e41b289fc7d307de13d42f4853b0ab2416a68acd15227d50de40b901b19061a4c1c4529da53a11f2999d333066209caa1acfa921c5105672784151cdd50ce0fd81f700be01040625431808650be368827886c30d8477e542d8b5a169c0d847eb8fea1faa984c60d03464c22a15c765074149c6079817487a70f4c938542980aa00ac095808498f71adc3718c7a9f9b3f34026933304f20cc434c92cd818e0bca942c579266d491e84c906c9f2300340904d539f22354a84ec20f0fa6416c45c84289eab0f3496644c5a48e4a140e6823083b318142eb81d909891c96306909c85e31c941784ef19eaa3bc41d58f68a73322dc493854c9237213448d90e3221a06249cc5427a5ae1e5a93fcec71dce0a7c756513f9c42389415a8e2c9b9f373c1da8eea9f233e4493f83031b053e4618483051ad9354e7778d5324fd345668a82ab1f21345668a8e66a18709c48da50ad8c9615fc340487189e615cc085854b218642b230fc17f0351186e2d385ab0f2d15362a6854b0baa44fa2f0c1170bc208dc31786330aca17cc11445d18af2186c46d861f0ba11c460e18235045d0356237886f10e2226c388882508fa03540425425801e003420c831105e21aa41d248298d82144c414542380561adc2899421897a11f2a0fc129283b4f4c5fe50a3a146082c97b541b8e3a40b2a0cc06305820a2aa0bc64f0cfd50560e883f0a8271b2c3de498393064f0e0e387a712a9186e45b81252785174634086830c36174299bc64d0d013eae3c6860b1f55178611b85e0830f08440c351838f56460a328c5fd0ca11c9e39393369bf3169c6fc4829806e20a27eac4231fa9244e1258912a823247c8295391a72214daa07c4f70e514c56326931526b950363c49052a81701cc38684eaa8130f248b3c7650f2d15ae24e85d522ce15aa9dfc64d1971217e33a93be8ba3174442f461f8c3e1a0242fc10910be152a8b8c1090af21a0446d8801024a22dc3a69170a80f0b0c1bb52b7a516011495b8498a50f1604943540588d2118c5d054038e06139625284e4a803101c1fe8b9ea7ff1f9416a53fd86624ccc1954d53860e354a9fdc8db0d014fe63f282d8a7ef013413d53f58da61e5a9b8d1ff26e209ea9f9c39707e14fc63ea87d70fca3efc3d287bc9b4b1f043f04d219a4204dc6d253ef8b5a16ac1d153ed8cea1f4c5f0853b0a6e1b5483d53eb821a2eaa9f4c76d11d51d6638f8758a7cf4eac5f253e58fca0dbc16c53e380f64f8a82bc60b20ad4f8e20181e2a7c3410c93d53df8c064d729eec36914094c462c69310a39f13e40674be18b52473a254c4a91229283e507857917c14f4e9e98be4a7b71bbc3ad53d98a7a14e427a859ca7af16042ba8a12a7ab071c1f853d38b02285a0c3c397030d0f5612a83d4812b02547db53d18b12159e27a8566a09f413c0b947f78e821fda9e7c7c30c9a4d7465cccb90fc120f641e889ea79b16b42d583a6a79715e45d553c980e607e21f7c67307dd4f0624785c4a2e34f048b853c78df611f49e2c89b11e145c62bc9170a78704248b893c18bae1532833c0d120cd468627a858523414efe27a875720f71acc7df907aa2eb13cc0849174a77b151c5f851ab8c9e46aa8afc57522be4a229ddc4a90bed4ee602784e6a76f3ea425051798bc645e29dac1910b714ece22e8b8ca76311cc826402383121282008c011004606a29d7c49f021a15329d6d0550b9618247fe53ab8aea2fc29d4c6d520254e9e17f8e50a74b00bc361826088f711ec4de4905809e24129d1c3091cd14e8636e8498a73f0624824539d893e4a1c46d88b722e51cd68a087350fed461e0cd9186a6d3185c0d19368a73742e482a454982de05d4082856d0a914e663b6906c91c311ac730442384aa094c21148ab915623829cbc467172d4e563d7905b07ee43f421653938daa1b4c82648bd808e06aa42fc8bd10be088a9c8c6d50e894e3e32d872d26ea423c3f050718b1241c29c6c46917cd4e2e3b685c8a71347548f753878d421d1245fc71d117d4e163568744a70723fc29e53458e564b7c18083071e31194e3299344a703164c2418536a6ff017c013537d84c60dbc167537b805e09828c3c211230d463e8c78536945b0da4516537981420dbc0fd82d9059e07148f453778b2a21629bac65901be08729b9c36902854dc624685caa17726444ca90bb26254dbe3968b4aa6db036410e411d80d204729b5d23701f54da62458fc7246e4934029536786ce2aa28c9d28305de10b22b7c56f23254d961b5846ca6c703d429c40918906182480e809109cd42ee62190ba94030da450053618b0e1a322cbc59710b14d7e24692e6a2bf)) (q (ReplayFast.packedGroup 6 0x431c32887e108f22e8c286936f085e162c5d590cf08162cb46d790310d1617d497c458b8b1622843078e0d1b02010407d470b841e201433b870b175651a47e286ef0bce1d62385c8051772201c5db87c1157a18442428a650bfe064432a94a10e1644f40da907f108a213c380891d042e431c87387e08e17083c33b848514ca26444ca840b165a36bc2bb8ba3206217a42f887a50f421c2c35993f1225d36be2a08bb90eba1d446d754a1890a29942ff8abd032215b4345859125f22e8c0da807d03be1d4408593991085433e2428a65157a213442888b7108e41fc2eb875122093e8ea588baf140a2ec47d190cf17222af42428a650322193c301867d11be211c46e8701173a091497c81b50bea41fc20594a11659433e55e848514ca06443278603219e19f2a5ec1b50bca2af42428a65209a415423c818903be45bc03e94bb974e414c5d154b98c5e18fc82a8429019a4262a5bd09920a952d63318644a96713045d154b1976228147d18abd090a299432786030cfa23744278245296248a45c854b18eda2af41039049218a062482b8ba6a95f423c86f54ad8866462aa55c449172152a62248bb88a9b041408b8bab0ea21532a53c18922f9510e0e1823325f14fb633c88089f473e8c2c08ba2890b2e7424293c988a62ee299bc619214549a64038bb6a46302740fc4fa38afe4f2c7d18ba6a10706248484485973a2af44028bb10c9e529c4c88995090a15b434088dd109e420c502823329062e44824818903e6070c119902f2886421a841c803157a20145d8864f21062e44242856d0d0223744278207043a036c5d380d12092062448e88db0cd2529c0e18bb70f8644343d186190fc21db4a57872b20aa2ebc2d088a509e214f40fc928b0f79420e09493dd2105468694b87bca107529c0e1913d020a2af44028bb10c9e12142b6868111ce20dc46e884f11b622dc3d1861920b6050c3a6855903122eac918821a890b2af44028bb10c9e52a45c884850d0223744278abd100a2ec432794a917221214a5381c3227a0414a418a0521064f7489f507b80e645f2242d4a7290628140e1913d041e26444ca858127962e8c08c811b090a15fc5d344858946185c33a84f523421cec3ff875721e618b42d6907b004e121404f84e6a27f49a43405083a94e070ca548b91227a0414a418a05041e2af44028bb10c9e19d406880db174e420c5db87a30c32416c99b874d11b6237447388b7123a20dc9f693dd0286062485a821b0fc21894395854b1756158489f862d0bed050e9e48142a7db26442c093cb174613d43aa875721e618b49f65083940a2af406d8ba701b22d2c06887d3041e26444ca84330e8219947cd8c7f084e13149ee8539227e1b6417380c70eca4f2c09090830d663d0c02f905b0dce0ddc18582d4a95352a455e8207100a2ec43278669294e070c3e187a30c3252bc99b88db11ba213c48e91ef21c61f8488680d103121cac3b69055175e168445284f10a1652b299bc99126ba4cdc7c68601175e2e8c2d390f317564f2c2b894ab140952be4028bb1294e070c33a862d0c6617dca578a05046608aaa57c49d0c6618c440082310e9a04142b08bab279647ac9425067a0ce1f82a56c53b174d52ae89b8ba6a953200c5db54a7973a114457754a5814207e2a51c13708d952860ef85b900fa1db48188ba2a93f4f7423647218e421402a4ec61521e54e060e0903a8123121c32086330b2624049c0913702fe187c07680912131121e32086330b26121c0798536a937213c824518b8cca1d048c554998c2a13b2a4bc5590eb91c460e1871087a71b6c1e95495878e412aa49c25504a20fb2a10c6bb284131fe10787d308511eb61448c7f0f591d0e3658742a92319842418534881f0ebc207548fa7de3e1c3b48644a91b029c7da548ba4060cac5a750d3a1a619faa44c59b20a616725b0cb610439521e1d58f5c8033006400f8120a90b13e409053db84aa094c21653878b560e92064c0c902414dee69c812b19852bae228844b088a2baa969c44315e5481e45188270105449633a92d2a1df07147d74eb786023ada7b4c697270d3b262678065095d1b1e363937a9d7b17dc38f93da8dd31ba437584d90c16126212ec70f0f4e09722d2cebd240e169478d4ebd9d923bbc17d8ebc9e97070c0fd92f702a24492771cf691c053b5677183af07723b52771cee307663d2a7b4d0ef1ed141ce1649072a633009c6219318a16f195485b548384664362443c6b31f7e1e141ca9198881f103c4439450a90300b435c84bd0b6611fca3fd3c50df951f618d8d76a8f7070c11a92f8a8f31e9c1f853618cbe4d82a3bd03721f601040d854758d2e1bb43cb87bca8e70b0c95f51d7831e475aa38c1b103f151be0c78b44a8db098c3f282d0a8d744bc35954698b0e159a8afc331079a0cba388c2350c26457c3884fe18f4e3f82a33c06f0515457ea19822aa06b180424f915e81ef19747e3903481df03bc07b802691c3238473e4c7580c613840588c752076071c64254659b7a3a4c1dd8e7ca8c7143425c847c902716cc4099016a8c3362c1a88e1ea8bf150c2c1545d82ca03faa2dc71505c539ae37688489037206c3bd484990920a3403685f69c8f516c7358e471b31516ea2d834906b638daa2dcd9106863632a2ccd230efa34eaa2bc0f9017e08a2a2ac015001a) (ReplayFast.packedGroup 6 0x4d7446e884f123a085c85a906681a719549da40098a7e2d9445780d300122af42428a65140a193c3018fb911ba1c049da8baf0f2206da385c8c70c4e447a29fc0d3157a12145328a05173a130e0c784070986085c428884f108e223c0ee813d08d9130e09d813903c311b485881dc81a72e740f08009157a12145328a05100e18444028bb71772196c86f8923124a215429f88ad119222544508b650e16085c10d904901ae036406d80d304062e445a58ba7085e197c47681dd08162cb41318b61174618149da81df175e175c3c8916d09852d8625885910e1a3bb47bc944f24561bfa476cb4b16ca12145328993131e01f403d807517462cb4405859104c6218412d8eec9143063c203821729460772385c611090a299455e818903222ebc32e91b28d0b433410b460f8c1641322f0c1890b171e4482b41e18b1600242428a65157a2ec432786032202237438093b5175e24744278a05173a09140f08b650bc2183c5c88207043a03645a58435207e2eda307cabd0c9e0024502842f08622d2c5db80d916c107862428a65157a440446f88470c06193c0c790951722101c0f081b51f1d1786242824500121e44749458b890a299455e8bb12202236c0928a0522d62bba2b5c03f0156005407d42198312085a004cabd090a2994502800915de06e410082190ad6162c5d8864f2202236c46e8125109e088c095821c8b1728142428a650ad601f45d1807304320024577876d0b162e9c11d90e48b172af4100848514ca036c2c58baf032217fc47b81d908f2213430785e11755162e55e80db0cb208042428a6503724b9c8368479031245bc848885b10a61a1411188b31756041428a84f11f3d15ae10c8abd00122bbc100848514ca06e43b68a050ad62ebc2c58ba70cb2036c38592e720da11e40c4916f2122216c453884510a61a1411181df11662eac08286050a2a22845d184f11f391c2e5028abd0b162e9c06d8659043200245778201090a29945d892612201162e502800915de08642b58baf090a29940dc876d20a62e8c302858b03be0624385458b940a00245778abd0402121453281b9108604948a9456b957a08042428a65037219540c885ff03be210c4228847024a213c38088df237e076484890c722022eac0688ba708f22ec427a865f0b0e14da10ccabd00122bbc100848514ca06e43b68a05043215ac5d781910bfe077c4218845024a213c111812f03b115ae502876d001215b424281b71762181c32e823b0d19086655e8201090a29940dc807d027204cc5d1822310b6213c0ec8baf036e414c5d88ba7210641b20ecc65503220862004c76d140a121453281d90ada0024039807d00f62e8c5968615205500265ce81d90ada12145328009175e17fc55e81910caa1db4502856b176e162c5d8858126ba2e8c86988dd081623b45968bb9121b1e8c81848ed957a121453285ff032219544278701123a085c8638da501a2036c23c872b0a722e9a2b5c48514ca00245d78abd032219542b58b912092213c46e88071f722ec22b5c1d9157a12145328009175e06442b58a05100e2ec4122857f27962e9c08c811b09ea4bec2d68c4f186e010498941d983b222be5d88891973a162e40293c883b312145328009175e17fc55e81910caa15ac0828a051326263c8e5912711ba239c362884f106e07642c58b9d26e601f403a91e30406086a2c5c13f11da01e403e8075040608148f041d9957a12145328a0500122ebc8e588dd109e064485540098ad604143b68abd090a2994502858b1762180c0db910111be239c5ce88a9108e20dc9ee80090282036c5d341b78b0215fca5d40098b5e1db455e848514ca264c4c7850320a61c2c5d1818900fa04fc0ee81df01ae034c2eb81b70376076400484c30d72228c240470b8eda415a2c5c76d25ce41b40c484790ad62af42428a65140a26444ca858b042e213c342888f1756046408d924716ca2e74203949e8b171db4836818925ce11e42b58abd090a29945028991132a036c5d39053174601f42c588510d0a211c5d581dd0232046c9238b650c47101c5ce458b8eda162c3118b908b172e7450286770cba1db4973906d041e12145328abd01b62e9c8298ba326be03645a5804f0312181c2d3856b132226542c5840708162d94596819f04c64b3c9f883950c8a42ec27b805f00d24ffa2c5ca05090a299403e81dd108e2244a4f456b8eda3e8c2c5856b17222e7440294a88c472af4836818921c649a22b5d06d03124b9c23c865d157a12145328a0513222654107856b042e036c5d390530e162e8c5d5860500fa15dc24f84c3114e22bc40e94bd227915ae10792e720da013c23c865d0b4e19dc5028991132a21344288853124e22a4459868517561c2c5d3856b0ada48ea2b5cabd01b619642428a650a2a188c27886451f3e1f4c5d18bb90c0a01f42b584c291431214532849d09462e8c30293468e1719742d3935f28d20fbc7e286ef1f7d1a1642988b310a222a42428a65157a1a145d390531746181403e857712191a1632c80db1169162e7d18a05175e162c402865f174e18bc55e848514ca064406d821710a2231c3288ba31f3e2eac2b986851b5d162e7d18baf173a1db4402880717722edc3bb8b65295628144028bb9100e2edc3e08abd090a29942ff81910caa1c2c5d380db042e214442b88c7124a)))) (q (q (q (ReplayFast.packedGroup 6 0x3e42818529003a06c40d485af0c1a12040fd904d204e071c434929704c20eac7264d8184ae2b4c156872b10ce2d8401782ff061234dc1828e4b0d860bd41d493a510d2409ca318e5502ca0dd2633c2c320f1318628180fe989f04a40a581651b1e395402a929f28c5219e39582ff1b02313c4338ba303b6393a1c5c1790715219e3958b9105fe0c2469b8d81189e012c01780730d86095c706826110c2219c8038ad318c2396c1e88dae98c3406c0ea8c670786393463085af035605dc1f0945098cf07540d681a90b5e06047268c618ec61dea627c2ff061234dc025802f00e60c1472586c30e560bd46338db518c238341308869104a313c0404e0d875236bc5d783b91c9d36be02585c1120a06c40d681c11f69319e17f83091a6e0c1472586c318ce0ea45dc4c67809600bc17a8c6704c136061568e4e98cf21a44128c4f01023186094804b01fe46942928d8f02663952627c0551b1e10e605e84389773095c5dc4c37810e000402a8129234a363a5dccad303b60edc0c4807303e629725b0cba71c512b4e71282ff1c9d264e17a926724021b6c8ff91c7052200a4028804315a6230c5b0907305762ee472c8dc51d32264c75093291c8a092c05c846f0dc60164043881f102e202c641817907be3fc473c4bb9860236d47298e571c9e38d425e942303b601645dbc8a3104e021a569c29105ea348c4578d471a82329483982bb0d82351469a8d3d097a1b8c02c81db15a52ec6413888d0df51fd63fa8d3e975f396c17f8ea69757318417f8c66974f3a6417f8e52974749746da4b9d9cae0bfc7504b91a74e3a425b2c5af0ef523666da8e4d1c9e16cc48188d896c333441808cc0912f010c44b4b4b9446037c4f64b2d88361dfa50ec50f02722872577ce5105fa389a569c6fd2436021a55ec2f50a5a0f3435a86d705ea41cc015804d04e60a4415d8a6506023a8474c89931c8a1b8c02c86fd11e223d444d882508fa03740424a659cb2395c7298e35284612f4371947e940b0bd41ba49939d4212f474c47f59d220c04728479785ea1d1a2ddc991131e0bd47258e610b761fd43a347498776397a389d3c50dfd16ee69c82fd1c421b5c73082f50e261fcc2dd86a90e911c4e17a86d70a5a36dc389931b0782397472f87972026443c7fe47979cda36dc73185cb13251c4e736871300a2398c2d98a2701b2037456945bb8a5a0f3c4648797284e16ec92649938b661b144818a2701ba20324c8c2f501fd263e17a88c301fe22ba476c41d07821da63b483a491930f3c8ff48c391860c1c1808e4a9187396417c8e68915f34e46a382fb1a6d22b60508f949143101c8e94891846e3f2a3bad08f21c51dce327820701b24984340476fa37a097a14bce371c420a5c661474f80d2048203bc0770ca11c4e028924e8c474c1c32191548ba70914120856f838644f209fc07d0aee04fa2a6d1230bed151e2268459177d14fe3e4914089cf196c90444858322431a004cb9d00124f220dbd1d520910336251858d004718542734009900600242428a65157a264c4c78bb70cb6008c5d781910bfe22445d880cd0ee61dbc9ae88db11ba237c45b884f0e02247442390b50436085c86387e10c4a080c10280d1006e11e43958513174e14e42c4859317562e8c2a392990e2606dc3a788d0836f01540dd81de819b008c5d78abd090a29940c885ff112244a45d84077918622dc2b7402391222edc5d88023090a2994301935d11be22a446e891d109e236c3308ba70c6619a403b80cd17722e742288aef157a19845d3860b0f22127c5a587a30f7a1bd43308ba70c6218bc55e865b001226444ca88010e9a1b9c0db8b91040e1f0c8f787e10a22144c2859341114a2eac2e99059296506de98181b6893f4dd4313934c836f18cc217924105ce0b9435988ad0d9e1722066c453173901de2428a65157a180c9ae88dd123a213c46d8927116e196c0048b65031e475c10b90b509421f845c88aef0a2201dc5dc854d046206d431191d280ef00242428a65157a1e8c82d8b9d0e9a101c8e981b50bae08c488281171755008e2428a65157a2ec45db860326ba237448e884f0c16008c5c890e31f5a4432011c60b090a299455e8bb1176e180c9ae88dd109e01dc577820111d22d943c8802320a901de5d88bb700ee169c33b820f0a7e083c30580091322265431f81b70f2241544568015019a52e41e1842c836f18fc107848514ca2af4301935d11ba2474427865b00122d940c790b50fbe1db49229055209a013c0d4801d02fa10b47d28117046101de2428a651762180c55e8bb70cb6264c4c781b709e213d45d588a116ca063c45788db11ba237c45b884f123a22a44748217216a080c102860b0fbe1f843b687750ee2414c8268ba308f215d424f8547206a1304389807700561b8446848af890a29947dc8abc914306dc27a84f90c8212145328bb10c062af445788a115dd22be0048991132a162c456c1a72132448c0898230914306e49f5912c836f06dc2f08abd176e196c2428a651762180c9ae88dd109e169c871821b09422e440ff8aef0cee14fe32287d3101106de5db848514ca2af45b2818f1762169c32d8009036e15b42c48593220242545d58ba311b623745c888b7109e23a425081ff0c4a2bbc2a386770c8a1f4c3a88bb8836f12145328abd16ca063c5d886030cb6) (ReplayFast.packedGroup 6 0x2a425880051c3e1cac17a82590a5e396c728834104e609d402680430da236d466092271cae0eec15c81db148d14be17a89930db60d0413b80490fe909667288291017e394c36080a90962001470f872b05ea0d0412c899320e651f415d8e5b1cae330471a86e314ca1bf4a408d3711e236d4024881a84b3001470f80bf1ca61b0405484b106820a4439582f5118622bc02488c91cb6471c3688e570dfe23c444d84ef1b6a096466080a5014e263c82981ac89df00ec80b434186820f3401d8db4817f02a425880051c3e0bd436e80511fce09ec14883a91c9e02fc66091fb057a395c71a86b70dc61bec72888ef11920f0440b901b1cb639343b184ee817f393c0028e1f00a20bd436e8fe7052202a4258872b017e38d415d82bf1186395c4578e510dfe14b447a8db5104a00b40ed8c36817f001470f805105ea1b7413d83a91fce0a4405484b100b202fc6da802d03b6021c40f84db1c9a0f0472844db82f2513205fc0051c3e0bd436e88668153001470f82f50152330405f84db05220aec71a8e4f0a5e394c36e884110cf14b4728484180a20bd436e827b1082126482b8ffc90830ea402886dd093216bc48283c91b6a393401681db02f2514ca26883a8a5f02fc0028e1f09b60b2472b82bb1c6a1b8c05486b705221cac7288cc1097a00c423c82f50682264c72d852f009a2af437e8d3711e2206e44d825886830f341e78db51cb60d0480b44db817e001470f872b05ea3f9c72986c109b6395c3689073258e09dc3fa8d37009a0f3c2898db51cb60d0440644db800a387c17a84db009a09cc1e68e5089b702a466080051c3e0bd47f38e53097a00c436080bf0e5636d426d87f51a6e508c1a092670a5e396a3b4c0590dc60a94124452f9b6a330472781f303b60eec52c4341879e396c2d9834089b73f9c72986c100924c9c1398e5b0b66405c7288341878239344818e4e817f02a466080051c3e1cac17a88c31c9622bc0248e51017e407c7f382731cae394c1e684bd056e36d472781f303b6293205fc2f5000a387c39588c3115e012472888c91cb61afc0548cc1052202fc29683cd0da21b7472b8e53097a1c4c12cc031097a11fca1085af0a0606c400e871a817f0bd40028e1f0e56230c45780491ca2232472d86bf015233046da802d017e394c7fe93a10a5e16bc9b883a90782393472781790ec6076c0cb881b108102fe016829105ea001470f872b118622bc0248e511192396c35f85b3017e228c4138e4f03b6240c61b8e4d097a0f0472b86d1238d02fe01682f5000a387c39588c3115e012472888c91cb61afc80b880d097a1cb472b86d104f6393c1d483c103b61df472640a9800a387c39582f5008647ec72b86b70152230c72588af1ca202fc15e8e350682363c12bc147234902fe17a80431192396c46188af23f6395c7f382731ca60ea41e083cd1c9a36d47278763007616cc4818813101a12dc2818e5502be263a054c0051c3e0bd48fd8e570d6e010c3958d77112e0b1c36d86dd1cb6394c01c87f51a6e0f041e688d8807305745b04005860a0bfc72583091a6e219c660815d007e318c3958bab1722095c17a8ad30ed20ea40548005007a00e412c8ba71b6a0f441e180ff01f22ebc7268015003a1d8c05f8b9d174612c482984db0dfe06ac47781d503d2029c40b901b081e13bc1ef933d1c692e8e00a945501560b040ea8e3509c70f8c20740bf859a1374a2a40a98ed20c1417f8e4b061234dc4338cc102ba00fc3958b9105ea02a46da83c301fe03e427c80bf09c6395c166945509ba138429a86310cca10b421e44e38e562e443b482ff015236d41e88baf078639343b183091a6e219c660803f05ea0c14725815d01f20ea412b8ad30d860abc130886110d6205c80d888d09de38d416086ff09625152054c7690752095c56982ff10ce33041848d37060a392c361872b05ea0624271886110d6205c44680a9173a0abc62784b117461bea627cc4f058238d40ae803f01f202f46c7805d05030f941404c4f82ba00fc5b0d45501f102a636182ff060a392c1848d3710ce330412b8ad30ed20ea42718869204e057401f872b059a02a45b0861923512d8617f886719821b0c12b872b096213742708b611caa143423e40a9807e0bd405880a90962137407e8b611773140c23e44e382ba00fc130944b05220abc71a8e57190a018c3c981c7015a138c0fb476984ae1da45694ba38dbe1b8ca0c8e348ed31cac36182ff060a392c1848d3710ce33045dc876902ba00fc6318bab17220bd407f80f9174614bc06187e708812e8e17f83091a6e0bd41828e4b10ce33040ae80ff007e03e427c872b172214d433284408ed32e8c0ae803f18c62eac5c8825705ea313c5d780ff01f2140c2928529003a030c5b085b3101a240c726841d0ed1313e0ae803f18c62eac5c882f501fe03e42948c4f01852ee618282ff1c960c2469b88671982057401f8c630e562eac5c882f501fe03e400e81b10352198430680c3177214948268c4f8fd211025dcc2ff061234dc4338cc1007e0bd41828e4b02ba1cac07c80ff234a363c27c949128aa0b041ab8e3490cf0bfc1848d37060a392c361872b04ae0bd4039802f10ce2d8456982ad1b022ee46da80471b5e3954a3184b9204e313c43480ff01f2098400e84f9077206c429a85bf1cb536be023816501fe)) (q (ReplayFast.packedGroup 6 0x15c01880730072096436080a906020bec17a80fd1cce3514741804911923a8c0af852d079a1a6c7f782910576390c0bd8e77075e0f8c0c581ad20be06a42d7850302ee1204a1b88988317390c7418e7707c63a8c1d7807308f2489c4a98b5f09723a740b280ff01f214a400e80bf036105ee0c08f87035245e499d415f85ea01244648ea31d0600c403984791b8607cc0ed83bb0b66057c73b83c114b63f6c2e5415f8b661b040af40fd80ae00c412c86c101520c0417d872b05ea1b44296817b115e34f4691907303b60ea41e783c11a9234ec2d9945902f203f20bdc2f50da214b401886c100924b1c8e388c905920ea41e08e5f1b6e39b472e81db0b66057e0bc877d01fb1cb441e405780720964054830105f60bd402b80fd1986329496c8cce81fb0bd48fd80431cce351474188c928fa057475183cd0782370c0bd8e7680af001465e8005007238b417a80a905f638841808d33059a05741bc403984b211e4054830105f6001417a8057096212f425b803902be38846998cbd01fa011c07c91a528aa362c1a6847082bf013490083cd031634e46618e6502be03fc07c8529002a007405581b103de41320c5c3cd24020134a3e8ca5199a03f40a2c0ff01f214a400e81b1035202fe306904c8073015c25e84b101520c0417d8005007236c465a8d231b6e0b1c021815d031500ee80d847107c60b741264039800a02a401c8057096e12f41808d3305ea0bec71080fd06e900e602b84b3097612dc25e82590d8211e4054830105f61cac17a8039132600ec2d980bf1a72330c7328fef02be0a4415e898f1c6e140c371880d204e23d437c40bf807651f465281f3198e30e461a8fef01fa471c1dd80bf03ae0a345138257028a49ec419879911990a362e5866101fd095e3058b82817f3fd452d403b9cda51f4669403980ae12f4258825901520c0417d82f5079e00ec7368cd30072352201dc057097a12c4054830105f60bd401d8cc71cbe34f401cc2c7008600e201dc5b304b20f041d4803b00ae12dc25e84b10d8202a418080bf04ae32946a18d3b058e05ac48180b109020754396945884af012407e817b198a0b1c0c5c0ad0162071481d417b8b6600ec36082f51206318424040fd82ba059466640bf8b6600ec02b84b7097a1b04054830105f61cac69c8cc31cca39740af8903131e140c240405784b202a418082fb000a0bd402b80bf1c4234e40248fef11920ea41e68e6d0a5e36da05fc05700b5018e0ae80630f260a3405681c72109016e17a837280af02a4180800505ea015c014803100b611c405f8d33197a05748d2834d1b1502fe02d847106020bec163834d0705016e18082fb1c42330c15e8257069a38da02bc25901520c0417d800505ea015c34986e300b6388469c8e3700920af44648e5f198639b405f83a907760ebc8e38db71cba1a6c0c08f8707d606c40d4860d03f5016e02b86e30d2609640548301000a0bd416f847100b60aec71d8d350092232472480bf07520eec1d791c71b6638e434d81811f0e06c40d4860d2345016e00280a905f60c0412c805700b61b8c238805501761a4c14886c104960bd46998ad301fa11f4a3181418a06517471540fd88de2264451880b104e05dc04381d503b636c402381a907520f4405f8e3280b71b8437182910d82016c23880fd1a66362c70e8e31029601a491985591c561c4ca3140fd8dc60bd415d8d350316363202dc6e30d260bd47108d391b22095c71b824f009202f403483831192397c73680bf07520eec1d791c71b6e397434e8181004d015e14882590d8202a418082fb000a0bd41a080571c4234e412b80490706232473694810dfa36dc47883cd1035015e1a0817b05221b04054830105ea015c15d8d351b1a1bf402480bd029623c407e889b1771015e002834102f611c414886c101520c0438a82fb049634cc6c58e1d029601a45699233278e15046998d8b017a316c62e86c108de0bd4281850d0e3638ac37d8db10ab223bc47888f503b638c4469869511362094000805b0ea611fc04381410f3616c402b88cd10650d0614886c101520c0400282f5069a0d0447888f51136209423e85030b4611c402a80850252176c15d80ff1a65176e07f8d348b470a4405482fb000a388471b85bb057a04a495e8cc286830a441a0447185be32fc15d8cbc85bf0b041638e1c84af0bd47108d391b22010c12b417b85221b0405483010e2a0bec125800505ea0b7c1a6834f02f60e0c37d88f1113611f4281850d08e216ec69c815f1cc911c61638d331b1600fc0ae916087070bd465e8cc3194a32bc0c5c049087105ee360846f00b20d0447788f111ea205c34a880b1136209464185a328c6508423f8087010a06f41c1879d0a0e17fc0c58141106620d445b817b0a96188423885da86831b0437e42598d8202a417d80050e560bd471387f51cc2012412c8291058e0b2415d8cc91d1e38f401884bd0dc60d346ca80bd029603f4281947f2841096639580051c4e1fd402480a905f6398417a8273258e4c9c74782591b7a3a4c1d482f5068214be01d86c109de204c813869311ea1bda12cc2fb1cc24c9c74982f500924b1c747827307520f1c73e8e7104b20d0625884bd0072332212cc76305f6398405f8cc902ba0dda05fc6c100620ae4389847d0e5a1de443f86fe8153393c05f8e530d82) (ReplayFast.packedGroup 6 0x254e0e78949848a08ba2bdc5fb0af5243e6f68de1066e376242ec85d1b9a0ebc1d98dce92073b5477848c9876e39ba045c08b12ba196c32a88c88117193404548ef888a26d246cc23720d1235e40289dc8d2b08cc34a408b8c9e192404548d388e6273c94789de919311cc4e9928f1395022e2398013004a008400d808b251e258a461c4730026009464092e7113f1e440d4487f90fe227c40289c890831e9c42048678f9a219a329c5ff0ca522be30587a7232d21fe43f89c9113f114c4d5487f938a21fc4cf88978f46492c82d487f8f4621fc4a489ab0c06225c4b68803138e4d7422188dd1312213c419860b138643544ab4897888e26aa440c1c3251921fe43f8989135622044b681c3251a113c4e4488190fe262422689aa8bb71e442ed487f8c3226ac2d484750f4e449441989c908aa25b2433c677041e2f822edc60d0bb521766e68cd7075a0ec477548418ce218448cb483d859650c241dc7a7106719dc0e791969037062481b48138bfa33ca3facd511abe0bfc6be479d8c9e42523cdc44717b9096618d82588f33198c8264471837211c23c9c71920a11b1e02683cd04e51ae61dc86c689df1ae425e84ee8f0f3ee40c7919e8efb1b6ca04477b86220f0420c91b0825b04b465247798362002c7c847539ad6354417b8d5e8e2742fc83e46ffa45a09e237bc6eb0f791a7616791e905b11a560e188ac83c3063c0f04693852a3cf229fc7870a7d138e84b820f26a21f4c27144c989923ff2348c7ab07320fc21c1c3832159188606d90ad1f52085a2edc1a50b91172e0c4903a8b77013c88845b1820e44b22d1c1a50b1514be3c8906c89c73f4c45c8cab0859136e0e190888977157c82d44b3880e064c85e44a78c0a41d2238c60500fa2172207c655213d0f1e80890c2871708043ee43898b5a48521c1cfa921890dc67c9842c86830b1496042df9e1e3ab41d98f0485931d94a1f428d9c860abc70e4259879e499a12bc2571e763c241498ee484af095c765829b1d61095e14a82a71e01093625381de849333d4673829319b5075e1d283f0832f01048a5418b817a3e0a0bdc3f91cf905e686a815f894e41fa0a2c03128410506050824081fb3c2c1558efc817700340ba816f0ab2049a054c07f21a1020e0de93e280c7036c93190808077213c86a40398d7612dc23e93c50ded00b60258d10800b12fc15c86fe800300140548301000234cc01c8e2900960bec71082f508725182000c03901520c0417d82f5017600047318d411cfe01244648e9b005a3a540b2803b1b7e018c1e08e7302f2020c1bc8291058e103c0ed8cca81070f8c71f82bb06e1018e73f82f50092232474d8165007636fc1dd947d199607cc0ed8a5c8077012446483cd028900b617a82fb1cc60c046a08049005a0f3421c8fef1b2e0aec1a68e3e805b0bd417d8e630602350496c8e970092232474d8e7f0d7e36fc1dd802d1fde09dc1e086971ce61d8c0bc803b1996018c71f86e30546050201dc2b901f900b673f82f50602350402488c91d3636fc1dd856d05f6398c96c8e9705220b1c15d8ccb03e613a471f84bf03b629641e08082800302ec054830105f6001417a86dd00a23f9c296827b11920a441d483c1007634e472f8e6d1b6e397435f876302f20004732815f1cce0b2c15f8cc31c6e076c01684db00b2207c41d8087032e12c42d793a082bf05e43b186bf052203f466182bd1c6e1b8c0a0c3e30df20e2444088f081fb1d8c25f86ff11de23c480d88d707161de420987d90879000602882f50dba09ec1d48fe7052214947fe917b0d2216ec25885af198604a43bd81db00022094487403b80a20bd436e827b07823f9c14888c90a5a0c0444b82bb0076050402b8ca51a7a35246918d3b01fa34d20a0ce811cea3a7c66f8dc101fa390201dc2f51fce0aec16486dd112e014413d83c105222324296803b1b863a8c73b8ccf1d06390c07ec1db02f2138a01dc2f51fce0aec36e889700a209ec1e083a905222324296803b08e236cc7248e391c76076c0bc83e1081d00ee35b82910dc6020c6638cb5198a00ec7f940838dc612fc02c8c7b11de23d440b901b104a092416e808307c636ec1c58e88810739bc0418db8817700e405482fb0e560bd43fa8e8b1cc239f436e8fe7112e471c14882c9057633247478e3d0dc6016402b8e8d097e31ec47788f5102e209412483e31ce20f1c6de808383b600b4043405782ca149407f403980ae00e4054830105f6001417a80fd1c4234cc5698e2d010636c40ed80bb1c3a0b0c4398d8b028238ac0b283788283015401886c10972518c0999206817736c40ed83011a660bec71080310d82016415080bb1c5612e45db94628177059450240838072001407e8e2d01520c0469982fb1c42015c12c82f502820f0c1e88e3307520bd417d8e21060234cc02384391b16015405d8e230ec6020c1bc82c3069a3872041c04700621b0409481651c5612e4a31889f1146401c413808303aa2d940d54141808e10e46c580550176317c01886c108f2057c0ea81b10b5e18340a088a3104e1104331904d0fd237e40948165010612e4715414180621b04a318141090102ee01886c108de092c00e817701f2052c0b28d8b1c5602ec02a91df28c5057e023803108de092c0d6905f035216bc281801d02ee120407c88a30296362c05d91a681fb))) (q (q (ReplayFast.packedGroup 6 0x169c316918f0929177e01f85a90b5a02f49bf45838bba177a212c47d084a160a41fc1330a1a20fa4cccf451ada0c0478d4995a68a4b7c17c8f28931b4d1479f498b93160c0c18382f91d81262e4c58d5705ee35924c5c2fb060a352a4c3c3b9290d186e369861a823b02f408e49858b0230224c0c617014e3e9a4bec4b91439157633985e70aba191244ecee3113a37441dc8e1292ef2f942be8a1691834f642cf4087987e021a41fc83f09723fac460945e92e70da45144683a77e1a0a3a9c75312e63b1c17c8eba92e70c0c17e8f18927b38842358e248e9f083c8e0447f897a11fa0a6c0bd029a15643a7403d807a24f2489c02b2575174e2fd85d2890b17fc24240f78c0e03da41fc6c128c51dee361883e8af7192c2bd46c98602244a240c6c9090107f618981fc8d730ab435c43c187821dea4b5c71720a1259e0a3933881a717fc06943c1878250924b2cdd7003522fe18b88be92bb19847d5436586d20d945a7485f8eaa217a39ac6650e69254689c9378929f1f4c9ca494d8cd64d02489c7151225252e30190bc928f0f3402681a8835f06041e181ae890300f424049458afe50e24a1c0db0cae213c48e90c5042e189c0c48b46928300fc8d2493f8faa460a49ec6c9243e097a49dc6c31f0924de596871e854b3b9c1528eac8d2733dc004429d860a0c1c6994297852e09243498e1c84930a7414d8248855719849e0429f855624dc765829f1de524de14c82931e8d0aae78a8f0105563ac2349c2a71c750ade34982b71f2e0ad41598cec856f1a4c6738efd056e3c2a349c693126e0a7414f8d02926f1a4c67a82a51e791a4e14d82a3054233e207ec0fd0d2649fc14d82a31d9903f649b80fd054e0abc78149379d5a3aa415a8eb28d270a4c14c8692926719dc32285eb045524b62b88a2491df3d6470c83ad1edd23666838cbb075a33fa46bcd2b1a620ebc69448c98d864a8a44bc3b1119121fe7c785f520b51d8611b859521c11aae0d88027038a245a352c64f0f0d174e0c89128867b198c433408b8ba648a2044c7d3071a1aac0109192803724b400d808b067a23bc4d089b501122634227889713a911ee20091f7108e4d2219ec9b508f6235a045c9b5067a022c23dc6111076113c4ca408b811623bc00d89370679022e00d833d046e24cc11b801b12ba08cc4a688ef134221fc19e808b0a061fe423980130d560094352883b2042182c30a897d03521d844dd818f0ea211ec70a408b88ee16a446c8237046626844de894d113e022c4ae92fb25de272c4e981910f82345c227897d2042263246cc8d9126f26847e58933889e263246cc61120d226fa2eac61111b1006e00d833d867a225c4ee401b90fe006c496893311de175449b87510ae2113c4c0883b0c2a4e744cd493791de26622eac01b125a24cc43f85710c961d4422984650baa041449ad39927f5175684b89848b9f15c432585cf0baa19f445d9104926723bc4ce8933112e2702499c453135124b6496897111de268c4da924b26a224c62268008925b25cc4b841e581463eda084c20111d1022633b8fcb25aa091200dc01b03ca022449984511275022619e81e5127611dc2d492fb011224b4301893d08e64d7446e88df0e02211c0848937037a47dc200818913be289c83f8930821319dc0e788af144e40848ad8934811319dc44092d5127e24ec22789368037079433c81091282090400d81e50042250408f887f00260094352810b188e4b541478d8d128606d4044896707ca364a044c87f021615e4231867900260094010801b011644ac044494390fe2504085801b03ca008408f86a5188e4b541478d8d0d564a343b083591b31250619e8881138d08f697d93ec8213079433c894f0212091419e81e50042006c0909228821321fc2bc889f1296472c46d8125002600940d58941067a079433c80210036047c4a1823d021208046c491bf032a06d40df89451fc2251a4a7c95103ca006c19e894f004226ac43f889f03ca004c01281ab003602ac33c802112ca261c044898b00fa06441228cb492cb180c2bc8679011619f446f884712c206f43018965032226e48408401135d25960de84a723ee269a4a8c94f0c0621fc2bc867908e611d430a883b0116227c33e88df108e25840048951037a4f8c0ef940b12ed25460c889cc929f21fc4b886030af219e4045867d11b604940dc91bf040225820f2c1e5067b23bc4d141e5912e29644b2896b129e079496a862b038e18642398477206e49cc0fc41e592d61e9c4e7889714b2253c30c92d512a21a9435587610042006c093862b08e611dc52d85370a6a079419e4a5b831219e4045856d276e1a024a8c62b038e11cc23b8951227205b40b0853692a31a9400d828b07e9253e43f889714b2296c4a788db024a11a44a84a5b912e29644b2c46912c925464e1895094b3273c4b84a4788ce00224b5c96b112e25ce23489dc92d7225c4e78013004a008400d897312ce113c4b5489f88e6004c012860b0cc2413444f89df8cc24b5a4e7c6ab0d4a271c3d1875b20b5272620091ec938f19e423b85a925f620224a7cfb9129d271688188dc938706e410091cc9357048484b499f8c9e427a4c9c1890eda1dd226dc23309b51dd63ba910c931f475486a447b88f6272a4c4c07d208d25b62d484750c1a44924b1c23726ed255e640920125cd) (ReplayFast.packedGroup 6 0x1cce3998c6306123ada631cd4d05fe356a62fd2e518bd31866ac82f91d85317e75d82fb1dd1317661b82fb1ba90ec662e8c5f1bde0ec479a4c5f876e0eac6f64c5d9d8e4a546e540f9803a003c07c4c5b801a3c5a38dc0c10e35315e1d78c6c98ab07b4627c041035114b6368852c988f010c1394c3f85fe37ca61cd2e31e3130de6f38ddf060a372261ac35f027a04c46904bd796a62372146cbd7051a38ea5ebcbd71d060a547164bd785320a8c7124bb9904a244a5d7cbaf07d92ede87b9351071a2ebe378828884f32edc13c906b10222eba13cc279176f39f473883ab075e0eb47498e2707a636f2407c6a3101d2ece1a88d92975f39f471383b71b792eae3e687f78cca1fda18ec6410c660c749c1492381a221564918855042d2e9e32082111ff214f2144c28905161ebca0a4b2d9c563a041d58e7484f309e4a328fe9001e2cb213cc04d22361a6c13c4095838a02525d1c3950ed5183e330860e973b1d0433293d89723056c81d4b75831206cc8714b6f892e17223bcd43d0ef12d963058ffe96c345f40f981c304812c6e3e9842c8e67262c7678f1d05fa35c2360c3c707e5126e3608b1b09361cca176c2ef23920bb4109864495d72bac5b0845708c62bc25b0d3b315d92d7e3fa830106123aea5abcb5716be3ce41d58ed096bf0ee41d78ec496af3d0476383b31e692d4e32d912096a308d40e1903a969b017c2ac815316112cb61e4931696371b0401b847c9613031c0904af59cca333409b8d4295a7114c2288b08957b1af41588f84955b315c2888c548f031e043b54a6f829648ca52dc0011a8e396417e8e2e94b319841f74a578c1617da4efc66121e927567978d8705fa3bd24e9d2430359271e303924292f3469400592328c87002c8a4417b93be115c4bc86430c321e8c3e387d3087627544e389df040e196c0bd87cf0c7619d44c18009038e4b5489289d3264207e4379889d20c21db43c6903f1246215485b8bf692f7180498a497982f62dda321c80502f6296c5378b5d12f225ec52b87c70fa610ec4ea89c713be081c32d87cf0fa22dd43018a59035a2dcc0c887dd133e36f43b68851109e190c81988c711ba1f945b790c7239612dc7074a5994de05ec5ba8a5713aa271c4ef820714b129be0bd8a6f14f129d62fd8cf294df20144ea89c713be05ec8eb8bfc94cb0a141fa4a5b88ae277a52cc60b14ab26f490c4a418366267a50ec195031e29d248cc00d12311a1603e868493bf05ec3e98bbe8cfb32e433e49d582f62b32321c7c70fa610ec0bd87d10c8608fc12281cf22b208c47cc8149259a055400793332915273e374870e8327064c56449c782f61f1c60148138d9e1b3482647bf8c9e3d4236dc00f015918fe32788e482f71f4c0bd837d888a2daa179c60b035907d68248af283af421c0fa417b8f8e1f4c21d864313961b6c0bd930708a2111452084071cf905ee36d89cb0f5e05ec3e387d308761f3c3e886430c7e1efc31881d7139e073c1188955259a4c841f882851f32446c012880520c21f9412289c702ae05540a4814f066214ec9fc8d13275a1ef42fc82f31216346c56d42f395b2308c5e891d71511075e36d87c70fa610ec3e881d710263e6400e800f06fa1cf4402824505e605540a4933327fa480c2228aac90271b6c4e5915906f9075e22881d71026273e36d837c9027201432189cb039e08c436d87c70fa610ec3e787d1048a4b340aa8b1b2236379419c8df083af1b6c4e587af0f8e1f4c21d87cf0fa2190c0c78813039e08c44028245259a05540a481d726664ff4901844514a9204e3e9844514811b6e3e987cf13961ebc4e789d3038e25540bd87c708761f44321863b0cea186496a89d5264207e411882710d66271c44e878d0db64b0c9a782c1259a4b842d28aaf16a22d4c5a68207102522763de883d113927563e987cf0f5e274c0e3863b0cea1864402932103f2090413880a12585274e0e3911b07e1273e4e587cf0fa640dc88d8b1e939b1e3493d49cb889600224dec65b0f7e18c4427891d04363eb43ef417b8fa61f1c0bd8451088a2bd21bec805047d05ee3e987c708761f3c3e8864302f60df43d781cf046226f433c92cd1396091408b814902aa006c4e789cd2666075e00781d6939b1f1c3d787cf0fa21f4c4e649cf8656480c5ab49cd92aa0fd41f8828522361acc4e3833116ae2664235899493971f4c3e8837d0c86073c11892cd0f5e25543e3843b0f9e27341fa83f1050a3e6488d80250d66271c8be89af0582272a4e6c7af0c7619d41fa80690516186413849cb865a16945ab49c78dae1b4c44e49c1a7221d1a4dec37d039e1ebc0bd89bd0fa61f1c21d87cf088a2f5c11a8a6f080e063c1f8911b1c050df61be89bf888600221bec7d30f8e2f6a0bdc7d30f8e10ec321930706fa05ec5c9437d8fa61f3c3219307074226f43e3843b137e39c41be822b036a070c53384071e6d26fe3e987cf0c864c1c1d087c7087639c41be8805176526f63e38ade937716b49c349b9878e0fd22eec5e90bd60fc2276cc57194216cc64f44938b4e179c2ee93a90926011427649af857a4b0a14dc29b07c62ca24d5d1fb0f7926a636d87bc934f05648ed45a98dce16ac2d486cb2389268e38b875a9343015409880848d1f1a3c37c499d8d16167a4cdc2c125811fce023942c8c371fcc30d44958c72)) (q (ReplayFast.packedGroup 6 0xfe45924d27838618643d1867507ea25cc0a18d1b90224554a24863b164f09c47ee481183861bc4953828b046201bc31e912482871e8c0e183f52786220430c8285028645543e893e120c1050e9e186191102050c58f83910f46070c1fa85c30cea2c9c3c783c5102246ec8be934f078e0b046434b278f460fd458f86190f7a0d04819940707864034643912492eb00ec6948975164e335e40185fb08a2349a593c6951006520c119843b19ba002413c8e7d07fe2c9a4bac03b1a62346c30c86950466220485191770d3e1a9c128824f19ae25d2699c44515e534c62e189ca9a5300ec24994831a5d2b9e0c493e8939318f41144179832a488201dc80502f234a40bc803b048a272c7e58a5c82f300ec0bc81910bfe195440189c91a5e3ee48ec88dd162a27dc42792fd088a086c10b8ae915e607fc06c928315cd34be2288b12939305e449889c882f3064412286551a5e05e498381ff0436213c46e8fb909252f56090806907e905e600481bd080205e48f68bd49a5f09147e58f8f036a06442ff8009080247dc8f6884712e64d2201dc805007534ae354875a98a7110c53640bb86de51b201dc03b017531467dc88df108e2f868fb8008807700ec4e5426f822e41c201dc03b04de29762228a6c84df00ec2d790210d06065452e403b900616bc0c8826f0d062f842498fb918a2237401d8bda98a319547dc88dd0e02121423c891d109e06440e790b5133e085c3f081ff01a21cac9838231188b055c29c4be1982e263c5e4468390061e8c0e789550cea408410787d3227a3e3c82d84e3035a052408b81550226043c0ab801b129e0e5c01386830abe2ab43ad8fc10e2e0cbc0288538955b1bc41fa455f8cce157a341cc5108d6314a137c1910bfe200c32a85af0a06199c13784931f722374427870121aa12145ed86830a1e085a249c44517a909be28188030f46073c4aa86752042083c3e9913d1f1e416c27181ad17c20524089814f021e055c2af85ad188a2ab4013920b0e2e1d0c249826f00a502ee40180bb1a53114452240bb900a114405d89c9962600240de89c8817711442ff80bb1a4f2c5497e8ae8817708fc22881910b5e2c4c7dc85d311ba1db442790d515e61e8c9a88fe1071a43dc5db85e503960744819927b0f7a0afc1628c6707b6085c0d580d101751a0e85a82170a261a0a68dc44508a22bca5c7d1b70236009a038c11300e12dfe103821c8a9f3ee446d88b7241e153c5bf498193022e3a68bc0c90bed34462438c429a0f13ec39447ab8f560fc20fdc1c503f5341622d8008928b036c4a24d03831e188224fc91d109e127a67cc38f246933d6103937499db09ac16c467d8c9a1f0c33e4cdd83861ebc4aa823319ba339e11781170035337e33b93c325aa4cda1a0c6190f7a07e41a083f499bb08cc86d809721f5335e664828c96c3029c5b04b1d87860fc2356c6ad004d095e12b8b1c9993028c9744c27a6020f6a60ec1371cbd302e103936c820f041c2228bf6930311145cc4107820e2b6240dc67904421284120881a820f041c5e841438f5e40240e1823111f618f404e81a123024492083c10719ba33245fb814320422c420a1ccd70f4e18640e3864f0cf22c447e5909721d220ec11983f5072e0e64513947510120da466f9351184e260451381050f4e4f0c30c81c711ba239c41b8c1d269e050c2c08c0a983b06243bc8b5323761db493d4bab88662eaa4c0d2870d024a14605856d183a1c344c049a98da226a266fc28b2586002ca384cdd88a22fda667c0d9227d041e56c810717a1153e7dc88dd109e236c45b864f031e101c8e9854f0435041e5448cc90cf2335c0838fcb212e091408b8bf7212e0414810845318524d443a68c2717063ee446e884f11b622dc0c7840711d2241c2a7c6250bae153c60e41098c4a0d1c2a7410799922a2460a810916e63ee446d8125071a180c57e81b9225a424c08289c3020e333c5f641099512335c7dc88dd109e04245b9c451162104265fc8b7302122bf266bc8031852114c5fb4ccfa0e2289a666c7a3100133266648008999703b48644cc988962fda2f8c5f3227912ee3e9820f0be617c42f384bb227933169f9947699870a646734cc1a592354a65fd24d22c51dbe32f83ee819301ac2f386450aba0322240c76f09012c76901832b163928767578cdc832728740c98a3899770c046824b5f9bb63c12524cb5f080e0fe45244b5f96520ff452547f59bde3d041da8f3485fb2d7c79487f505fa3ba25f0c01b0ce62f8265ccca5231932d66a78ec5060e3b72630cd6924b51d4e3a98b5707560ebc6304caf801600540804cab8c5e18cc067456388ea11dc2b1801a8e970e4c3a54b81a3ea09da0afc2010372057c0ec4999831e2e0200fc01f25950bee4cc82fb19560be46c14cab9e5a0bee18382fb1ac1329600e800f0201317662e8dca98bf0eec71946b18b4e52d21cdc6b10f56009c1cd876a9873317c61c4ca183de50b496e4c9f802e002c0d84c3998723b1a641c04700922172000c001193e320c7344c9f80023962641c2f71c5d0a76641829d1c5e0c0c6a34c839c424e8c69c498b807e2504a2b473393161cca63dc0cb045131b66368de31e560ed47904c6d98da37ac1d68f2498db0eec1d78de098c73c7c6b383071e6526564ca82f9060237ca4cacd2705f634ba4c6c9951319) (q (ReplayFast.packedGroup 6 0x6240088009080225cc3c185c10d661b7c2c9847b06be4d0c5aa87e501ea0cc428c8d7b1ec63d847b280370071164e2c9940292e719842d386450e4e183c829851d0a3e11ec1af833116a9067e330895d0c16169c3d1858b0f220624307905312e607fc1068999033e193c5a2419f833e069c0c4860b0b4e19dc004847b13a20d7c9a18b552246426413192350bee01bc16749998b4e19dc0e7895518564264141807692e706243d1867712e626643018c50933306243d1800908f60d7c9a18b5501ea1ef438289d120c2191428e872722bd25ce33b81cf185608c408b83c688f711ec3028c0c926300ec4b94683878e30aa2f8c01b0cee094489183c6891f123c40444eb8e321d12247c20f0a0619dc01d87a30fa6416c9ed85f100361a0c40e85a70c161984498871f120e1d6c35186e70de21bbc2fb81cf22463f1c24782ab249a413427581890eda0b249f2874f12ea0c3415b8a5114a62934527864d17ae4a2240ec107150d1a0e2f8850300762694341860b12e51a0e40e85f10036083c3e993db0f46416c28186772506073c4a783970d0619849218aad123d1a0e08389990d05207640e890781ea043c27c82e51f61207648385f10036083c3e993db0f46416c33b89d70b4e198440e871f0c061d6c37386ef0bee448c7e3848f09d630324ebc50312e5241e3e9820f0a0619dc30289730b4e198432284f9103b1e8c33b85a720b617c410786610e3e1d6c37785f7039207340da86e70d461f4c262801b27b6448c7e3848f05564934826818921324a5c9f2874f12ea0c34154881d120e10042038b20903b20749a190b28be3045c2f8826e934b140c01d893112e7041c61149318f46416c3e9820f0cee169c33086450e3e47243ad8c7f12ea1b9c22083c51243182c3de48cb820e3092462c479118919ae335919a918b13c429a4141a06e050486e48838c325294120903a903b2c94595840516c506ee0e18677236e2e3c0dd8026902b112c2228b948fc7112c5b443ff87fe4d923eec407242d01d687885d2807701d4403803a8213345c84b403b807601d422981088f03045ca2143bf92e61a549a141098f020efc3c08b8b185a04240ca85fb13b2277432a85af1f1a23ac46e876d109e1c048248217218e2f740688479089600242dc8a2f0c4203643ee41098f0204245c547dd96b252b460d4109951e101c6168cef1f1a474c10788db11ba239c0da85d7045608c445b884f112a09140828117133e11b40848c208f0334e42228bdd207a272a2dcc1c30cee186411992f70b72082c8fc470b8f4e4f52360c7a7038e0d02328c07707e516de04c869c877f30b458b92f5171508163e687a1072a1e02101c43522fd01d603a803b088a114c5ee41bb939243ba03dd0d71a6d01d603a8d350076114c4888d3880f3408469b40778bee09c4a33407580ee00ec4e5807508a630ba03ac4530caa2a3c51789db13ae06442ff81bb17161ddc8ad840719e6232c46388c50c4e220c42b8075124201ec03c83bf042e21a43f180d9127506ee8108d3881a7195406940d7a0c61ef2069c7dd0e16034a03ac81d10ae086c10b82050406035c40a81bb00ea077a03bc0771a6a2c6401d8651089216dc22a8af28ca300ec58c80771a6a16dc11c929b0caa1b040e390372112062432846c180762c6403b8d350b6e24c458b45b7847219c42d7858f0b7234dc2d786710472163c2dc8965137e16da2dcc1c30c321e9c66f903728ee136c2d681810d8116de34a89a5266e10ec13c8b6c80ef16dc2248b191a6a16dc5ed803b00ee11245364077889219542ff81910b721db422a844f0c220024579858f046e2f34834875d0ea22f2403b8e87178a102c8198b328b6f00ec6178d350c222c6401d86550b422f74547931f040e111c86a85ff162e213442b85b70b1e08dc4928c2120d21f843359323183534ee2ca936299df2f74616898f151d194658b8c1b182208046778650998b071c3d38fe119892c662298d3a8b732c642dc4d3b9a6a272c448803b1a73114458b4d37889e002269ac03b10111cfe39f92aa9a6306849184d2b839e4bfa67cc95507e233e416c4d2982ce05449144d278e7a0e8a66bc155048931ee1618c2b8f5e4b42516c42f18fd28060a4832e92eb083c216481b9b523c241a68f268ebf1d7c9548c7a9023146c29486448bfb22246a9403b900a00ea0fac6a31a5500ee01d89750bfa07d44088cd683eb25d401d85fd102209042fd86551a6219fc46e884f1402002481b881b031207d2500c44d25a520460a18811100617ec32a867f11ba213c1be819502f241245ed4811828617ec401808b140220444e54a01945a4bf45004143985618643d18369089600240a18b409a3706240688c278e56309a615cae7141711145054ae7a042272a408c17b041e4f6c40184e30f46416c0e186190b5e2d041fa88110582501c0fc8ae70f792d060e186751a360fd22fec975007634bc24989731a4e2e140ca86190f4616bc401905b011630ac97e87770bfa2d4c606888f08da0fe4202800916822c7c819934f072e1c3405387791ff215842754d279a5e349c4e54811963e0e641cb90d90f4618640e183f51022402440193c3110234a420c8d35068243749a791e70efa4034369832f0bbe449269acc5b03da06c439d826527f134a663f8c8721fa15848924b2587fe) (ReplayFast.packedGroup 6 0x70c244844b113e21c440187cd067a198c27d8780913f083c33b8109140d21c606d8f8b22a2085a27dc60b0b4e083c33b89d91836257406488150bed12264018c2c82131e9c084428fa51e41bc02786770b4e1f3410786630c8a081419e88030c160914008891903523f2c891801725f2048406484fb0bee1e943da9063051e122436e828d229a0b542258b2e80d701ac2b08b08877f00ec01c844b077d217e13886f28f03425c00443bf8d5a0efc40446f38b4e257433086599f7e51aa1dfc60b0b4e19dc3d1808b20b604143a683bf0de600240e78fcb0bee09142b0900d0cb230ac310807703122d82379c3bf0f46416c3a687d3041e4f6c04581050c16169c33b86f3038622042fb849d0ac2403437786f70f02288a379c2451f9600221dfc7a320b61d34045860b0b4e19dc3798009039e3f2c2fb82450ac228a460f83bf10e11bce3d1905b0fa6083c9ed808b0c16169c33b86f3038622042fb900d0dde1bdc60b46f3811609143798fcb1749207608590ae902b1e948318fbf225d196632c8a250e4f15c4393920e8fc70fbc3eb8fbf20c64eea3c0cc1918264a142bc91ea8e33122c2e446f39f1e073410787d327b61e8c82d889f0de51bde33094108de72574330893310be5212356c44b144e002484b81051846041c1b489448d071e4487688131ffd19ae4488d368b2f10cc853453f8c6607fc9cd4501a51e41bc3c486630c16169c33b87a7039e14fc7ff86eb12aa1b3c26c89150d661c3c876873509ee0f0c8a383f3041a4aba1bec7a70c16169c81989b8840b0cf421882048073114c01c42058f22083c2d386770f9a0814331928f0a3a3e6a01cc03906fa201c2c78237100a140460d86590d06165c21d8c65185e2f74103891b0f8619ac610459780720df42cb85008d0722444e54597846e19742cb858f003618443c890ed20da1a7c0d390da8a0300ec1be8487900a30a21bec03900760df434187d911a630b461485a70cc641bc947804f0de6070c119819d205e140424388148a03070c119902f0cee083c3e6878126d2191435685008de71bcc13cd06f251e013c0c487890c16169c33b82790f4e073c3de86eb09b21b3c8a7870e84f309e454746f3a0de06243c486630c16081492287190de61f8c37b8a688fc7067c54742058f9a083c218842b04091c663d390e8840b19dc331820f0b4e41bc947804f0f12182c102918923721c649c990630d661c0c3de47dda7864b5448b473984f24124538472791761a0237bcfb90c06236c46f88e7116e211c44a87e3080e228468c846d036a175c1a3913d22e6045c5d646f396fa2a143ee8ba887c723741f146df88164282341c37d1011153e5be8bcb0f7e2a121bec80300721e8c2a7860b0d061b7c0bd89cb19ba45543a684930de6297433b85a7039e17dc24e8fb911b622dc8b9837d17121efc5ed437d9f72237442781cf0dee475c1be46f796d62f34474811723091bce5418b7b0f7e2f2236fc60b0b4e1e8c33b87911396073c45789550bee30ac1f887bd0de601bc03b8391121a1c2483084af23764552341c54f13961f4c10793db0f46416c30585a70cee073c7e5909709c62ab42fb810f022e05540a4875b1f8240344a78717065e0e5c80e826500ee30aa2f8c5650035153e01c803b0a9e11145e8454f982a1e8ca41905b0e9a123c61189cb212e041408b854f1511123e69589ca8073175401c4487a786245a23dc9011326414a13cc64f1f72067c46e949b1729067e20092108073140c01d80390c32070c119819f0fb2200c46588d320de4a040ce8279102a4f0c97b4279838608cc817820f26d22764013419f901208cc34a81c30c32140c33b87a3290633740cf85a70b4601dc21d8e3d04f226fc5ad827f1645067e66e9483020e2f3c22189808073140c01d803908f6121c40e906f281a200c0c48a8d033e29c2243c48720de06244018c2d0c9e3ee446e884f20922f72243c5031006232a23dc6650a0619dc401820f0f9a219c46585a70f1241bc947940d0c16257497d83ef0a3a13dc8c492430022005c0be90630bee1bdc25743e38c9e3ee433f8601150100e624788090a0619dc3d189310b4e182c44f895d00722a2c23d817b07c6073c4aa91550bee17c43c1848723761a0a2f8c66120a6490c806873c87c7182c1f1876d0f06121c6298a6714be25ec53144878cc2257444f860b0b4e2404241859300221acc048912e87c719841f1905488f7162c3c883e38312414c536819f8c9e412442788dd0cfe180453f40398a0624c4330889f0c161e8c0cf803907c6082c9218fe9089643a400443e382f6198430585a70f4619dc1f7864509ee0f8c7dc88df108e237448e86030c9e11ec3b68487031e112c5b3910d16b5121e427904923ee2d4c5c9447b8c06198482a818917c100e62818931113e067c330860b0f4600e4106820b24863fa4874843b0c1611ec36f80090802380a23dc641087619840c4861f0b82002491b8487249a11ec29e835f16aa13e639c8ce48073140c498889f033e05ec33085a70f4619dc1f7864509ee00e41f1c1cf22aa2ab43ad40398cee140c49886610b4e227c0cf817b0c8a13e41f7860b0f4600e448082ab20ae17c41f186df831e2e121f1d42b087637746fd800907c6380a01cc6770a0624c433085a7113e067c0bd864509ee1c9c21d895d0c16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x445cd846518011ca639480110e721e06008877f9a0a2efa39ccba108ae2f0a394c01116022444374471b80223012374c01114f11ab63d88a648d0b198429e444989ea162491284488337066c1c79114813f4a9c04f88fa8cab2ee4434463fa012073c67c82d9221640ba214d1f30851176e0cb80f68ac7158c91c45d78f1e49ea01cd0d7007112ee33a84ba8b9b00c441f45a38292469223fc6bb08fd15de0ac92128ac31f4c4ba455b862a1c6a2a7c02f157915263ea8ba28a2f051c4a044858caa1212280c1592115035601580d489ff1a8ca3a44fb8d2e1ba2272d43b27f10b161628c74898708cca2244118fe61042238c57708e104c633890e526c20f1a096cd1d26f604c409644c192020f4482944a98e3e156a244d10712ad121e0d382aa8893332c0b9419d833a061a10cc65b109e247410c8b46888715e43a8893483af070c119902f03ad00ee82b8b6e8023004401d83e388a20f8a044c93f20da4b9c02787a70c2219c43de87050112453a084c93f0f4e169c7ff8813088611243878fbf0d6613640e881091251112637690f68887453c38287a7071a24fc04481d105060fca1ffc44915e50f8e402807883773efc1b886b28213310c27f408998861bca01dc03b00220222064c4d9139d0226228880300f3114c58b403b9396004403c803b01120324404845116222c5430585a70cea1e9c12089f7021240dc87d90ef037634ca084c64f15d229143c38d030eda042458541bb834619d496a93c3038e1e9c9a88c43163e2ab41cc81ba86fb289c1c18106834b18643c881a50b46176c0f9895b0d590cf6394940f0c5e41dc82a4289803619cc45741e18e5a037c9c784e70c4a145a0cfc601235501e60088079033e1144404897112de112c0048d3303bb182c2d39125038e1e8c33a935107e20fd4556839900de01dc05090dd0346310c0ddc1bb0b7e247a0ddc60b0f460fd42d3867500ee49ec8dd837c833f2024044801108a234bc58a819f15e62ba43df8a44833f193c11f8ae9148a063c20388a10c063ee40cf90d30bae236c46e88e7001201cc45b884f112a4d44474821708da1894068835f0a924cfc58741098c16198482b9243248a05f4a3c40899012004403c84511a661e8c3c8860b2606272c7ff838d25fe4d441f6949303a21bc4144927b057e0f6c0d380890c664ec46214089a6a20e343e98089085a46ec7e040c988a20044589407980762dcc008c0c9100e004201cc23503861974984885900f2169c30886770f4e21049e1903721f63f240ce81bb099e0f1c764917507e50046064803b0072004403dc453088a20145ee40119222004203cc1a516a1018ea1e873c8023004403180791a6e1e9c0e78955118619742d386110cee0424a3c92450f1a3efc13883f480c7018c03d801080c7289c0088063089e00243458fca80c72a242278009204206b45c1818f080e130c703401192222014547848715ce07844028c2f041e201433b806300222e2c0c7840703ba306c00480db0f4e073c84b8217200a4944082884d093a308445b934a83bb306c60880db0d09004633b8805041e018c32e88c30c22004419e85a712ba0f8c32d820f0cee00244ec8c111716073c84b807d09861f8c08281dd208e30844218625116e44d21f1c20f0cee101c5b4897f0f4e073c147c7e31371018e200828f1716063c0318c1b01b6085c4268851109e22dc423888f03ba47dc23683ff00e604c42e68b4326961c349758c2080c706f42008c1b00c63042147c8c3051e0046480801104f10a3e147833d831e2e2a147c1bd051e1db45a98845094e3042147c95d037a100432e88c30b4e184483692e7138e004423c817d102a17dc24e8c11171601f430290810986212a13cc6110b22120c82987830f6e139437941e1900a28ba0dbc60b0f2252da084c20f0cee0422064c453007219dc01d828f067a158440180c9038612240db864f251e11e48378189145e13ec0f09049109e23744728c1b281a30420f0d28f08f21e2430585a7172a2f2c3d3940d0bee1ef45e3849d0dea18042c0863f115613020dbc44317b903260f081b7048a200c837928f009e11e423987890cc6182c2d3867704f21e9c0e785010bee490c008861f09f608a42a780c9287a257425442798c9e200c83781890e7209e4427940d07c506de327880320de062450681b713c907864018bd9151a28ac122906f251e013c23987890cc6182c2d3867708862ed43d381cf0a0217dc921861f170e08a4203943d06d2128c0f0807d181d15865138803119630945e982070705155e8568621070613ec46e81890c4e11e448e938b0fbd13ee06d90ad0706237431288b11f150cf6147833d101200e4249844b09f6282c22287a303860efc0bd860b0b4e19dc2fb88810c9e0da40048955163e45546158b41050615845e480db0afe2074310913f179a062408285572476027486e44fb89f6272a2b0c60b0b4e19dc0e185f70dde25541df895d0cc21dfc3ad86b30ac21e0c47d81a306811dfe3bf871e877f182c3c881a5077e176a356d2750f7913ee30585a70cee1e8c0e785f7048a188c11789090ac22f521dfc5a324ed0cf6147803b0072289c19e810701b6193c85688dd109e2dfc5e8433d8076308a147c03900761ab41df86770b4e1f3410786630c8a13c4947847920de0624401860b051e) (ReplayFast.packedGroup 6 0x196c100821b10a2215c463892518820aaa11ac235133126fe4288857118e0aaa4dcc2010f824e3c9cb49af826a04ec65149a58272347a0afc0d902bd24064808ca89333184c8bb4901997633c22a7c4bf18d6153a2f8c9010be1264e0088ad093172074514447f806211fa4c2c73d047d26060a3944692ff060c1cf45f19ef2342c25e8f7288ef0724a20447588ea11dc2f8497b802a479227dc00f073d125626e80450e1e125494884fa92f30afc368825da3fa1bb495f806f04b925de2928f7692eb0bd4177497382aa3a424b8c16d1d2125be0b08e9092c71b9c314495b911e27b245ac043262d0196032854c90cb016445a4565a3921d7443288b90ac9255e30586151ff525163189018928718c48ab4941802228f2499c8a115a924c63199194925b070c118492b967a0044554492397fa004456d425d80da097248fc6d1201d159637785649237153481c491787ae0e82488c06914dd24064808f75097e3422480c4b7097234321a8c3511b3e0d2c6d0435186ae0d4477d48e58dc61af437c922b2541234e35e82b1223a153a465c5a714ad2316391916883e3128c92a41eb83e207ac2fb48c3a6ce2b3245dcffd13be3fea2a6c6770a99143689182308903143424048af85a21bc498640e98092014429e40e581ca000c074411f823e22bc80a48b580560212459cbe917ee2f948c88bfc816302b4058861921dd22be033811e86d30da44f648a782d60dda44fc30b0e462e02438c723061e474242cc4d51ff91e063c088558afe261240ec92d144520665d894288f370c2c45c4781943e288a3a2c6d522c91c7606e8ad486d30da4566468da71a2be2259c5ff096518a62ac8fc08c0f1854059437985ea0de2299c4a7157e115c55c4523888a114c56144a7888a112c55b43ff87fe129c3cd8c0487ff2c041ff8b16894f11543c3448988c211545e0404b9fbe14d429d804b09321a6429943e78d361aa43a2430398ba30dc17b8c3e858b11e4039840307ce2cfc40c9001096a2f9a155c5a1090a231431441978cbe1a343d38fff058a0fca080c5a10cb621344288857114a231c49284f1090a46bc3f04083837a020c0ef84a7167e01cc8208be681f7004400f880717f9007e00f80fb0e52202441f8011020222d4601410185ea063c0ea80110202075c3a3887120be360c06f8be88203065c08081d505ea122432e8671002225742ca871b0556148c1818c028a47181c17a84890cba49144814303831e1db43c0892321bd0aae303906912ba19742d38671002241b43b68c03031e374417a87c1115e0c0c0ff8df109d6058442a410185ea12240c781d5020208ec42c82ab1232450c17a8e271a7e0c245778e910e3a44c483541978a460bd4008871b113e00440808c03032e20723c0c5a70eda170445788a70a71148e0ea8781035a063c00888711166148c5fd87b1180d22ce2ea88b290e30bd40eb88709167063c00888b301b2085c4288847116a2e7ca0091f117f122d600887b117ed22ce0088a190f62289a42acdd11c220c2469647818e3622cc42a878091671c6c291c011148e2c02155c6071902148c15548558e36063c0ea82f50022215444fc9630b1e075c3a387510eba3dfa42ac20f05ea1224303865d0b4e19c4080895d09d60aac48c9143113d0aae6e88e1105560c1418482ff1be234b47e18de48ca71f0432943038cb60c1418188550fc122bea5788e88e5303ec39482f5100e1102455cc6900ed229e0ff84ea803f007c39444e79256139a00fc71b08d2007a448ceef07563d4a080c2f50022224201cc1812319007e38d80fb0dd2201c01c801116020bd422086110022040494d89650e8e075c45080df003e360a450c01117d1040617a844100220404448c0ff10be1d1c6c181d798061cb45f4410185ea110411a81c30c2200449b0888f1122036487d898b03ad00e6403801116020bd422084890cba070c11a803926122164450929b0d2a40bc3a3810106e6354a450c2f5088222442c3874701fe227e1ba8d5291230bd4220888f01b21e04008947b12f2075a447c011142d21c63a38e1083af1d440eb485f8022217a0ebc75d1b09007e00f8ca51972075a42fc0d901be2842425d433045d03ee07d884388d21c6a420c01117e11e1e2308bbe81f71e1c07d47518ea22fc2214cfbf085116de00582650b6d0a3e2d3885e81f703ec4048011160200441478b76907f00445bb428f851e1dd438d87c10ca61f7e0088bf6851f0a3c3bac01118050a3e38d8813051e004450b8605912211ee22f8bbe851f073c3d38fc90f82063c0cb8129093a196c0088be91286036c453821710a6215c45989250fbe1db49738479116a2fc42518be512ee18148224197839e075446185a70c2219c400889b1032e11ec9a99053177e1e0c10786f2832f00444d881290cb60754461865d031e18445f2807d051e10ec5df82070eea411c3b683af20da49140cb8cfa903b00444b18a1690271c6c3f1c46500111ec62ff92fc851f25743d381cf0cba169c3088671041e0a3a07dc0fb0f0f201c394c01117f903ee00880fb169d04c60088b4e81f71ca440487870dd2004407d92b515e103ee11a843b038e184c33880110f4e4b549e1803921f640dc2dc94770082316c2d6818107e6194427f8131058226bc07d932f29151e1e37490d70e73004458047298e52)) (q (ReplayFast.packedGroup 6 0xf8c9e98065048a1ef4103864f04c610bc16e83e111ba0b3442789bd21c614fc5758189100208b482b83db242602d474081db14f10f8e3c887a32062098c1b783e1840e1f0c32782dd11b62374445884f123a47bc8718d1b0fc10b767dc935d0c0229ca162c45d01a502563d781c30cea185c9a7809500ee0a2c31d86f122a909e62c0857f17bd0936304871884770b741038457082e00241bd91588473116400442198f86081c45241e195be28f43498ab4836f425c693413f827e28d41fc8a36827f10042038ab082031e9c0e383f281ef300c06fc01115bd034e5818011153d02ae81b800881132fac22d8b9680fb40fc5df407b879e26aa032c0d30112004403e880515c202ac03d866b0022201c56f8611147a25844af844f0012073c3d39021212e2ad402f865315b2169c03280f70bb62464879812080f701ec04440d381560224008896112be1c42055c3e301132624566823914f219e440280fb0cb6022460280d30f8204045f480ab17ee1974973852f08f200240f0845b0ca102ae5f4808900fa01cc2ff8191027e40842178009169e06f406f80aa827f16845f487c10cda196c0448bbf13b2081c8718a17109a215c06d88a5124a23dc2838da4820326d44d8808900fa17540808bf7036e01943bf41018112175450b807d00e60404810842f00122d3c0de80d9015504060c885a10cbe1f04336865b0fb201f4039843d177e081c10c8a0b21c604042c885870bb2213442980d117ca2fc449388a5106a04fc2a287fa847302240cbc9b1136a1c42084c4630011022633c8805159a03ec084807d032e08ec40280730ce226c458089b5180a08041ff81b90c221e9c5f482c501a61ef42ca906917ee41b4973935f02b6169c23084951f7a02245df4109832e08ec53c86130472042211dc8050499065e0cb81d5047620141268a1716020ffc30887a701a62fa43de90e526c21bd45f2847117e1065e402824d160229e460289db032e2fa2126d405160106de32e86110ce206dc29784c112f502ae2ff8191049a085a032c65d0c223f1c2d3820f0ce2257413c881512f6019405541b78f4e073c4aa883b0b4e3ef40db43cd972e100c59b42c58bfe103c0c8824c81ef19c464080f7099640120cbc1c700fa065c0f682c4832f071c309807d19660f0c1e88196870f14d41948536858b1e9c38583c5068108d657e801115310746504801113d1057e4f9801113cd04263d389bf196501f64eb8acd100e01f207fcccb0a7101f6402807d070e08dc34386890d1608d40af89d7079a042407f8c028213300c580865b0cf203ec21789650ce211a44db81d117f61e4424392e7021250120e8c9b70372080433785a10bfe064410d8851109e211c46381df090a11e41628ba10f4e0e347f085dd0396074466585370a72190427543cd80fa0e1c11b89d716021e1c22e8bc2870f08d403e815f13ae19e440288070c2203ec8348489082610bc5a7874703ae4c941e683c307a20e1c2c7875d1d4a1d4460243878c2241a45a781d70e8e19e407d83a9070e0f844228c06870f0f7c73c8e2f19a23a9c3b183870d710f860eb8b011cf226e41f08ba08913201c4eb8c0300fa122430890690cf2201427380fa8913201c40289d71602122430890690cf220144ee80fa846b01f44eb8235046e266453c423580fa275c11a823914f108d603e880713ae300c402861120d203fe33c80fb13ba1ce203ec9d7159a275c50b8679100a03ec40389d7141a10bc5a780d900fa03fc3a381d71a8e32b43458d87027a0dd46b8407d9422275c33c880501f628342178b4f01b2281c1079021046a1844403815f0ce2197c4da89b1180600242018b3d1432034c81888bd00fa2f92069c76d0f22034c5fb4a19841e17a43d088150d3209ac1ba84e4917b26c44da85d70f7a152438286f30cb22fdc2d68c31032222f46194a1193ae281c11a8a78941b20144eb8bbf08be3012505c5ff032209348714a0793ae20144f2cc05138f11a458049bf838e2c723c9ccc7183a34f2244c489180d13ae3c9913309d521164228b0289131224581415f93ae2b340af8679100a1ca20afc9d702be26264038c02908b119c5cf46058b2a49c2155c3391c9d0866103865b0322438c4df83290201057e4eb8acd0c0a197c33888050c2226d44d88c050cda1f0410c8b0102be285c94d859514f2271c5fb84670f22118424392e7001204245df415f93ae201460287c10cda184423380090f4e057c53c81c7163a43720afc2010cb60aac4c48b4f02be2fda10cc9d7100a30143e0866d159a18143ec85d5046a285c53c82ab169e10f406c9021001206f44f28bf7098208645f28845210127960c8926320fd0aae32d865f085e2efc103898917ee064410d904710a2215c080807d118e0ca45f28591055526262c584c1031226245f249bf937e427a302c60513ae2b344eec9d7100a0ffc5f449db8f8208049c784610ca32d3c2178bbe87ff30143e0820104424e3c5a7842f07fd18164eb8acd16021944273c58f13ae20145f48c050f821814004879f13b210bc3a88b4f09ce1fea4ecc6050efd19464eb8acd0fb2275c4028b0117d2285c60280db0ca234145df842f169e1d1c07f872d1af91946810847a8a5f073c3d386110ce2169c29786830f220f0c818865093af20144e8c011139f114c57049c78322) (ReplayFast.packedGroup 6 0x236c3c586190b42199410384610c9e19a43e2845b114a0f0c278903721ba3ffc945927287e73ee47d483f288c300042308431177d118623d820708c200043ca864f086a2d3c1be8f8d11ba213c605895a88f70004230879509b60a7411982070386193c33f88dd109e172c10d43f3840e193c67a821b21820fca231c5a10322121446684b503bd1186000843108c20f844018bc287c311840008803040e193c53d8fb911ba213c1f0821b21822fea230c001086211ea21ec9b513624cda217c80300010ffe0e1884b21fd0f8e2328b8c87b72bfc0088a9a87a3250453c43cfa86a4d72000c001078b019440443c388c22bb21c3c16d126208c2165c4510283004454e4001800200440a08451153908662238ac0828300040a0848f08790506217800100222b04222800180020b2c10c81410596000430c87af0f7a0f1458f41418282071c3d78b1d038e01948be903b0482023495f83f48283071c3d78065163a18640a0436183ca09021a0c46316510b2e10c83e2858b3e34083429d8bf62f8a10cc001043245641e281c30f5e2c741a042198002220410c82e9266e0b143d181c305960ddc14e8b3c85970004440821905d24cdc16287a303860ddc16583c3177e10bc82d913d11721582165c2190002070c3d1861922fa2efc217905b227a2d3c45c896b00f6145c39942c58002086430c81c31a621e8c44082cb0f7a0f441e2919d222a0b141b042cb8002086417486190f46175c440870520c220043db82cb078641743f2872306c315845df42cb8e1a1c1430c81c31a621e8c2eb917d2076467416582cd06c10ba612a825305d10d8644087a3038619d483088fb100240340f585ad0bbe16a4162832f0e662d3a174c561132d0866032821917f90a7630c87bd07a20f3c8be8c4d01f9086660182e9000222040e187a3077e0a742fd8413087a0d841ff83770a662dd433a80010f460f6c244856d0bf60d8438386490cd216841df917d20764a2c26881eb0c5a18e41c387b724163e3427688db043214145f44489840e17ec1b086490cd216841df91cb25b6236c46e80d10432213c871867d03121cac285917d09c24a2c29c8be887b7081c3d185fb06c21f0c32486690b420efc9e991cb25b6236c46e88df01a2222c10c884f1152438c33e81890e56142c8be930100e64a2c98a81890dea1db42d983db098e247c5ef894310010ffe99b84db0d3e1a9c38742e9980600043d186951102070c1df829d0bf6104c21e83610e1a4f4c8e588dd109e2b3417490e3059a529a1b0c6190f7a1db498a42e9840e1f0c30c81c31a621a5413185fb18964f4c8e592db11b62374068888b109e438c0c4919d0cfa1cac1979301222a0b1612991dd11f50a760328bf5159226b4103933706f90006032800117f902d63268cea80030d8405a8001176e2efa05ac489058a29e41b080010912104c21e80b5082a0ffa05ac6030c9a1ebc33a85a70f22182c207867f11ba213c1ff90e323de081c29f818901a229542e480b520aa0a7423986cf0c5e1254381824d09b21acc49481b505d2033c082912d16011256367900f22a912261b08001185619d43d781cf00ee122453c40778b4e182c03b436180ca2ff41f18a79180613541b08acd0f460004265849489ab29e41b087a30912132e3c8892086c30d8453c44959f722374200842f169e127c0838191167a42a40044401971a2cc484d8bbc86c3100400091fd177e2cf4004842f080609fc5a7837306c1100653c800118061004244cacd082b3ee446e884f07c22fda200cacd0f46182c3c882071f724e2452a88dd01a2213c87181890b1641542e4862f016a0b7693a86cf08e606248fe85a70cea2004373900f09b2135412681c90826448c92b8fc10eb63ec43548227021e0e9c1bb841503b6338a05ac255049e0f6a000c06517fa100405a800105ba29e420787af09120e34217932d169e1ef43b68acd1f72174c46e8bf9093e041a244cbbd157e4764578440f8f222d9216ec413087a103c1318603058a4d7446e884f123a0ffc886820705ba0f843b6836f1ffe182c1be4401816a1ebc7fb8401177d11c647d8027021e09144844401800202d48ac83c51ffe182c2fc890d14f21004567898f17f1100603284010a0622cc566819117ed10069ae88dd109e2b341f9c3e1020d0a763c2914080030fcc05a8065047e10041c6842f26a22d3c4b583ed05860afc0008889053910061f98400889f29ac207c45d148510065df83ff08ba1ce21ffc45d15250fce05a9159072230ac15f9493039e1ab463d87af1fee19d438687090f7620cc83087e522aa1c5c3aa8723078e18f4983823100ca10f45008244816b019405a8bfc87c3081c4cf40b5980629e405a843d07c20f3c1f183758fa61e8c107905b0f6e131445782d51a520dd21f0c0b5087a2d3c1f083e38012118c58043e18c064d7446e884f11b622dc3d1903126061f4c33a8065041e416c26293db0e9a0f841f18709159a2f945fb89b5133e46ec31293bc87c71ef42f28f8f227a09140aa814f05ad0f8630587bd0e0a2b344da849f0de62fa216ec7c3040e193c7dc88db11ba222c427891d21c647bc88687e1031203443b68c26816b2b3421780b5173e115c5e040b5885e2efc05a82dd08ae298216ec2071f722374427840f08ae2e6205ac42f177e1e8c3c890310c16))) (q (q (ReplayFast.packedGroup 6 0x4140aa81170eba1d445f8920f126a2fa49f3940d0022004c5bb87bf177e063c5fb81ad0ba637d462c876d06724bec5d591c91bd1004e00988030192004c374807d00ea40f400882050f162eac03f8bf708ca00440418a1a80ff00445018b99172e06443104075819201f4009903d0dd20814101903d0011004e03e80c900024fb463f82e50e9e0e543e98d2b041e1314209801105d21ba433b867900260914045887f1f1e019c584806b0bca06d42f58559001201d410b879100fe17244da909880ff11cc8918491237501d67dc88df108e237438086030022064424291ed03be11e4039802327a60f947204013819201f400093ed18fe0b9c3a783950fa634ac10784c50826004417486e9001201d406b807f04c60dbc05d82cf0026006c0b4814f09fd01fe00880010e9e0dec3d1905b0e9a2cf43058791037a3ee446f884711b6221430180112152100c0c481e30b16415403f862f04fe0fa45f48be50b9e41645f840d780fa032437493ed002234ac3e9820f098a00245fb81bd1f72237c4238603032242a40ef807326fa004459e40758826004417487d3041e000463f86790f46416c33b8f8f245217942f581171f82006c37390db00ea085c3c880d7034e09342cc93e71d19085e33c855f0a06041a041cfb911be211c46e87010c0600442e98191090a1db423c8082840711940de8fb911be211c301801117f6174c0c8876d2152077c59f807304c60dbc34e926d07b9035e30587910b4e083c33b890720ae2574330848704d6426426084ad0a99032603e821701921ba406b81d980222efa06bc78b000200440ec906f251e182c4018189034e11cc68289b7174242a459f82630406035c1eb87670fee1a6c818849683b31e2c00082831006081c7dc88df108e2374380884f0c0600441158ba10322076424281bd2152077c0688479167e01cc8c59041011246445f340c9842e19dc00881cf01920b6c5df40c98f4e169c837928f081e0a240d386cf01910b6e03e88030dd21e2c0008011180a0a0e0088bf70f8a3ee446e8701109e081c3278669002216840ec84851072034423c850923162fa2115c0111732116c5fd421780222efc37482170eea081c7dc88dd123a236c445860300fa000432780110f864e2488683cf0fc203443b6841503121cac30589bd0b1641542e4862f27da1e8c115825506f6105c16d833304c60b743de422b8c060f3c0c48fb911ba2474886876d07b1085e0088c03039e1ba433b867900220bbc9f68283177a3ee446e87010c9e064430190c708f2213c85a891d0cf20044520821703fe1f840688513045608c43958bbb188a0912141cc2b0f4e073c33b828300ed0bbe3d38fb911ba24743018011221a0f3c20a876d0312182c20788cb0b920f742c584c884d71e442d3866112ba13042a48658847701dc1fa40d78f161f243e583d70fca09ac06b407d84760bbc40182050f16408403e866900221ba43018fb911b6237446f8701108e30140048bf7037a1e7c0c8848503be118c23c807320822f92177c23b00fa00449f69021082600043a78c7f0f46427482d82e9227a1c8c2f282ef00420b143c8877d06e908ee0088b4f0dd20dcc0088b4f0dd23ee446d888b27da300c5df87c304750a263c590330f4e2554331928f0512103c1e1848d0e0a245423d4283a2b20e3c61582830f4e073c4aa8289081e1e4423882bf034e0f7203ec3cd00fa200c81e8812879b1ba403e8011169e0dce00883f3177d01f60088c030dd2004433c8001169e0dcc301935d11ba202424f853f079a01f43d1909d01161e8c82d909d18fe1c8c89e888905de17cc006826f1f821a5c7b482771aa501f6000860326ba237448e80110c9e01f43b684010c162574243854504ee13b43de8767122d0f365a781d7079a1d1c7b345458c1600044ae9053090e1c3c13b84ed0d46245a200c011082a100229fc677039e00443d38fe107ea01dc20a8bbe87230e443d5453584d20f72297c29911c907764b681dc8a47000449b43d780020f5a28bc00112d1141e03292a48a0b019490244ff88ea48ea276c0010e2510460008410827f004409f44eb80021ca21afc6150b2509261af824889cf00048e143d980020f621eec00107b910fe000843e888300042204437800210da21dc00108751386298874489ab000430d44d180021fca265c00128f90f5600083d4898f1aac0d444c18bd2205219ec699067912d63d28aac8937023c88544958c662e9a247c3a9113912261198f4a88f7000439a41dda7860772230c1c70fb910d69e185b88863010465043718fae0dc2217c7a509fd0f8632587268787182c341439b8d5e0e6a18ec31f063909f6289849a849309f412442c58a921f943de407b8b0a43d2000c0650002248a025c5fb0c0628ea000c42f0002012c00884310a45012e566800108622efc103864f0096000421a8b4f00f6217c10e884f11ba3e347dc87ed0fe20df439283d080f7140c025864f000210d45a7895b18161dcc42793d311ba1304162404b800210c45df804b00020f843ca8435169e2fa45fb81b319e9012e00083e10f2a140c08381b307c2000421a8b4f040e193c10e80d104360624025880308c20f0c58284591741012e30c80010cca1e5421a8431038e40dc3d390dd03ca1fbc0b3816900f6012c39943c380021e5428181071f1a) (ReplayFast.packedGroup 6 0xa0c12991dc85b712ac08a895883230a0c00a8190853b0bec144c33102610a0e4da801112c109fe18c910884f30ccc932813084d71e3c4d483dc826304c4557425787fa4872126c2a3169108f60e38361206d08ee2228ac0845726c4008895e8453094c8f9421d95c60044548421782da267207dc01301f5018e0318dba84170ecc712420782d2053c23a9234840b33042d242038bfa16920fdc5a70cc20fbc291875a83ef06044a341cba48649140e583f0817f198405f41df89060d7a0ecc4f9066907460e887811451074642a8c0d0afa305a0dec2d1085e4c320d9cfbf1886009c213839d0851024e04981fa8037185400d41a1834230aa0d3d35d0c0628f20d0d351254e425a085c10b15b5067627d86fe832b33dc550411b8d360e8a08cd30b129500860108015001a0074064410b95ae2a742e889ec81b71e9c11d40c988464c6204fce23075a389204bc603037216c204ac9c51f7101ee00b86da80eb00043a54063877236c2012c1a10a69004e064820f00f604a400986190386009433b8679002201d4031928d10061e8c04582e920b6232c80686ef0dee300c04a8be880eb032403d8129004a004c33c801100c6200c04582e900ea1e8c82d81c3251a00048c3874f18fe42741ca809724b246ec0d0826d0f1e0f7204bc6191f822c24373805f0f7a0f2c8be406380c61c6a03fc07f0956432a03dc013004a07640089483142d018e03d80630022025c08c809f281a2fa204fc013215a15fc06d810b11b901ee3ef807b00c60324009801102362ddc0ca809f0fc5046e0648119207a1f8a03dc64f012e01ec42040638192083c00986770c9e004404b8063023618340ce82790d02237445881190f9a198c35884f1034e036c28a84790b8a062431041a782360324031819d1141042e3c4810a833b169c3fc84f5047905e60ca919082370324009856f012e004c08d810502f2193c008829d0cfe239c41b81c30fbe2fa48c8923d031241ea0bcc01117c9046e008809700c60324009811902f2140c083829d038644f43e6820f0cca0fbc2d684f50b06219c327867f11ba1c0400981c3020a046c5d5874108661db464485b508f210ac0c4853d24b200fc0fc41798cf2507a08dc64f00222d3c1b28cce80c7004404b812900c6032400981c30236041489e411b80221d44327868111b64e645f841198ff24fb2085c60d0b8e1e640c484792289032601281d8813f18640e190970f4e0fd408d88eb0eda40c495f87bc812f223c04b94830025025e00980250022074406b83e2812b193c2ab40898cee4b5430c81c30cee425c3d3819d023604641fa802700ee068c918407b8216110a03acbf716ee05e46014063a7ae283a012c097004a018c22b800880c7004c0e1928d0f4618642098b1f278630ac03a817b13762004892806f00c643cc03d9305223501ee0e1934f013e07e203ac013038630ac3d18207077e018c0ef809480c7004c103864f00224f4c34088dd109e247485c88030d821db488680f6804b025c103864f002200949f6807b011201d4837940d0312018c10d40898c9e00449e9868111ba213c03a939f20dd01d61038011011201d41be408996f2116c5ae407ba7da004c30c8207038619dc3d3807b011206240d985a70f124a3c26c87bc81134fb48378207002206cc1be819516ed01ee327801127a61a0446e884f273e1e9c00993ed0c32070c83781f9256e193c00893d30d02237442782070cf206cc10e837d01a206544ff8c0b07062d3c5ce8b70804b025c01293ec80c7213c46e81bd215a0222012c0130f2a069c064820703be1e2c00986190826070c33b917d07b24f340f186770026070c30c84130f160f649e6801b07aa1e543de87a1074e009403182070c9e00441be8f8d11ba213c0de821d18160e0c0688b4f01121cdc332807a83c71ed487541a78026081c93c93ed034e077e0c481b38c9e086c0d9837c834f1e2c36040c98026104c0e186770c9e00449e9868111ba213c06493ed0f1606f40ef877303122d3c1ee8263034d077e103864f043506f650d845b1405069e30c917d07ba0f6402180ad002e0e9c2d587a121dd032633c864f00224f4c34088dd1012213c009878b040e193c85c86c0812f032440180130022025c4db845b1305025e0648013002210f430c8233038645dc0fb809707fe0094239928f0361035e0e18233205e19dc23092d50869032600889b10026070c119867910123374456861901ae339c20993370876004c11981c30022136c8bb81f725ee130c244820b0452045c0a393e71f9a0bac06441918016005c26340d78cee31f44e48286819310fc623825680371e9487c4013802619e400d82451f960322041c7151f9e0b8a03fc5a714b101d60ca864f0366412200dc01b0027004c37486031f72237c423807e8037032484b811700363f2c0aa814f0292044c0ab81050cf2083c009807502f645540e787af12aa020c33b8803129e138c1cb84710dd2035c30588cb096a40343ad8fc109161c5c63f832f09d2251c3db85c881af1d3406b83e1020e1ec407b40d780222fcc3d88bec8193020c00886e90f7e2efa05dc5711299020e009883e80eb1ba430180131f72237c423807500ff00445bb8d19001101f6332826f0bce0fba03ac6e91f72236c45b80130c9e00449f68b77180a1efc5df90971f96)) (q (ReplayFast.packedGroup 6 0x43ec1e290f303462734056418792462b3432682e904561864110890b244217ec7c687770f86062422688dd15820024380891d038e40dc11e81870b6a18740fc824115a211e43958169011a15ec07f8ad4832f065c04441fb80224bd45fb419790862b3422a8ae082434a5c1d1869b0d461e8438783c28113008404481211602050e0098922824300840cb8b0081132b34010c01108a62b8454e80210892050a010c8030892256c07b81c300220ba41b58aa9100a0da422b83f9001208ec0e186ad0f4640240bd9155163e2b6c17480f70cea257c04584e3072e0084044843d15b20274a53922080430414107874d15ae04843ad83e100421a6456a81fb23ce1de4360436b90060ba4224895b01ee070c1b5840508af004440287a315b611b444988e3250a4a1c7c68ad715a2494456c444999ba272a222c15d200503ce07983d486eb0dd475c8ec3075e3aea130cc6b04c1110e32180ae887f1c8c11342838f4e0fa41fa4229850608a20d9c283036501fe141807e81df0a0c077443d85064962064c28301910b1614182c4886b0a0c48d443385061532217c2830a190a3e141828e88570a0c31f4429850611220ddc2830375109e141873e882f0a0c379441585063442207c2831995100e141849a88030a0c83143ff850648d2048c28301210fee141912287ef0a0ca3643f38506221a1f7c28327e10fb614184e481d70a0c07543e9850624a21eec2830fc90f661419146818b0a0c06243d58506436a1e5c2831f750f1614191ba87630a0c821435d8506421a194c28320c10c8e1418fbe862f0a0c47d422785061aca013c283004d084634f938481ff0a0c07f404f835206b40278798840f1fbc02941eb9002154c98241e39fa209e20d8ca4907f610142048a60832b2bec0088a94813f4f9c5fe40538506027c369805308820c9c191822b0f06065438b86b30dce0f2a0cac43b078a05e63d1905a81670a0c2fb854d044e3ec204fc0530362019482b860b0b921b541ea40538362110418b843b000208ac03283c5032a19d4029809f21b21584a4181c307d2022c0fc87a30f7a416c2d481e3201a07aa04fc28300a60f140ca800102f606c42208327064610ec11580650166106c1f487a30f7a200436586e70e2e4a4c359893f013e03f6120806380c603f41db8c5e81fb3a241de8e24813f0a0c37387170d961acc2d48cc9013e07e2059c28300a60f1433a8195036211041938317064610ec000822b00ca217426a93f50d464c743d0809b04822c6c58f821304221edc84382d903f221240e280fd1a2205e45518a91089a2a8204fc1c507b1026e1038897013d014e0d88441064e0c8c0328053047e026c10380b30325081e6dc8dbb075636c2059c3b1127a11ac44b8dba813711041938323000201941f4825680a70a0c0ca83c503621104193831708760004115856107d21e8c3de905b0d961b9c38b86b3127e014c04d813f1d1238941de80628137064c031405388820c5c21d8561000205ec1938323065208ac03282450cea1e8c82d82830e2e083c3de86cb0dce1d0c2d486b30a3a241c49f839d040e1c3c05980270136014a103c283041e081c02982cf06ba14320cac283036211041938323087608ac03285e50c321ee43dd819505b2095c7c7849b0489095e11f8063032624f41de83b71d11018e0318dc6832b10ec2208327036201943dc885d08360f142f1800102f620043dd86190bca0c8c0ca80fd254e08c411f8d14832b0f1421d80650c2a18640ca81a1155205e6032801107ba2cec59c8179166906560ca801114962cec594801304ae2b8a0cacaa51556065451943e98da6459a0d8c00107d206b430c806522ba0a0c00083e9035a327c0d8818908820c9c18b8323087608ac03283c502f61ef43b686d327ea459c98e85610a06200458d8b1f1886010416c8c3d01fa0f7455288eb154d0f76032801107ba2cea1f4c1b100ca4574141860b08820c9c191822b00ca1ef43c18809261e1cfc000817b10020f2e37880fd05a224aa142c3ed050a2eba0d8c28307961b9c38b81b104561b2c40786b283630a0c1e586e7000208ac36587170d664a4c21d8fbf255a16a4220832706461edc49f905d083606043dd851d0c1e327c0d8804107b10f8e1f18aa307f62ae21f1c40507f22a821ecd2ad0a3a1b9c36581f50d3a0fbc38785271a010f2e1e5843b00ca20243ea87a910010f2e1418441064e0c5c191843b000208ac03283cb1f0e0f6439f86ed0f6e2d5c1e788090cea15843dd87050dd60184495824905be0a9c1598cd487bb004408392f515c50f66365806507ab20243d1920a879f0f346388c97076632321e6c3cd18ae31da1e6c3ab077232421e5c43b00ca4d4440443c38c321ef21c1d2231f960e8c2b0437d95ba11a454d437b86f635fc1d98d7486f70eac1dc8d7886eb0dd479583ab1e490dd61dc83b31e410dce569868c835706ac28b436586ca0dcc7a783b51ee10dce1b283bb075a3d721b2ce1b1bfe0ebc704436187763be21afc2c304b90cf61968b2c86673b6477b83af1dc90cc63a98c6081b32d2c06c871c865b0cb44c585730af2305a196cc1f103a15fc609431980824ee212acf8d20ca12ca128c7af04a209540e783f685f7094c1279335240604c2177c32d0b4a04c2175c69724910ba65bb801115690b8e38f833c85bb) (q (ReplayFast.packedGroup 6 0x38aa0c2c001083606141cf429f853e374c77b83bb1dc90a7e14f8e190772381a14fc3b7077a3dba0a9c29f02a60aa2144c63b27de10b2135cac708a22a5a11bc9f70b022c1a119c06515ca114459d422d8f06414a106c065013e11444918b070aea2c3a0fec065161a11445f741dd80ca27d42288a14839701d4190410f953a114456640db838e1e9c1fa86191ffe036c3608c9f257d03ce3ec843a80fb019411f4075803e200c1fc4071900610ea02dc00105d1012661a8d21025635ba021c01f00ea010c038807d06e20e24079873d00b6072c63f810f0ffe1ff400981dd089210dc1d2900903ea0e6c2c4804883bb31fc8ac853280fb01d411b83f880e3118c232846d227a0f642f5874f25f60fe2021c01f0ffe1ff403a824f0002010c231872312ea119489e820d0e9e3d542f283c90f7a09ac37383f28087000403a824f021e010c02d826907aa077438b838900fa1d6c37386ef0de201c439e815505ad0776127801f0002016c134810f07f631fc3ff81cb002603cc18b90090a65016e03a810f0086093c02d81dd01e60a7439e84ab08520baa0eec01f10060e22021c24f00860fec1ea840302ce056c13b86d7053901c61fd8071004d01d607a807506160c7c18d81fd04da093c08783fb01e60e1c1ea410f821e07720fec07506d60c7c07a88ff063a14e40b6815904590296415886480eb01d413280f50396004c00f824f046615b4144857515a22b340fe80a5089612740b9800902260c4c8ac4289849e01d413281cb0026007c19382888467093c0e5801300ea099400f823307fa0a26299820f093a0a2421743fd80260c9e0e787af20120c5c144c11715ad08ce1b8807504ca03d400f824f0a8207d411981cf0f5e1ab48ac90091f82109c18b8289021e10ec189c397004d08ce12781cb002601d413283d50466007c131817b0a6604fc107849d098a10bc0ab8f09067e3cea0f0c1e115b107f611d8acc827f04fc51c8ab307fa2ae203ac37101ea007c1278401041e127403a83130a7216240fa832706221d3c0fe83d904da10ba193c58903ea126c2b0838302ae0f62189c327062631fa03ac7d3041e093c02888ff085e01d424d811305b910060e58013159a072c009823a8397072c032892287b3425c89e873d0be60e8c13781f486e3200c00f42378fde007c03e81f50cca00040bd867706de11e410782370e7a425c89e83a30bd61584176c37105d908de2318383029231120e5c01f1006072c087823708c20e24079c0f301ff05240aa829c81e7044c12780f307aa488c028829d02b203fa11bc24f07b2014402182371246130c18f860487b30f5411bc237124507f607a810f0226007c3ff87fd049e19dc63f81fd1f821bbc1ec83d5004e0fec0ab85ad0bee255c29c43d98226093c007805104da03fc0ab8fd483971d844914049849e014402480ff0dae131c18f407d89ea1624912801f0cca1f1c03e820d03950e2636b84c685eb318c7a483011ae508f635084f707b107ee20088ca83bb03b410691ce809301240218172839719dc1c4824f004e103c0288536832f4c141c1418788122cf200fc9d103ba2b340cb801f13a22b340c38013138d065e4e88acd030e065c004823d0026119c5804197847a1e9c4e881dd159a065c0098b0103f6198c3c4860b039507ee56681fb16ed07764e889e513a2061c22f81dc82170bd4085444585ea11120f1c2f503c5131e17a8cfc84230bd4108420585ea0812098c5b7026108a6114813083b30764098420385ea080a0d9c1b30261130e69d813081df03bc09840c9819204c2260c2f51ed112b617a856489570bd496243e785ea0f9a250c2f527ed127e17a9142893b241c0984427884e04c224dca2d0261125e17a8cae89230bd4296431d863a04c2176c2f505d9123e5ce813081f30bd407c448d85ea4142244c2f50b45121e17a89c0890b0bd4363448385ea506a23dc2f512d510e617a843880af0bd402b402d85ea00b223cc2f5220d11d617a907288e70bd48e343f787ee04c2238c2f521390bc617a82f088db0bd48e4446992a204c2075c0eb0261119617a925e88c70bd445c446185ea3f4222dc2f52401115e17a902c88ab0bd4444444985ea344a220c2f51fe110de17a88f8864f0c9c098431f863e04c2132c265026109b6136813084f70bd413d431b863604c2192c32502610c5618a813086430c840984313862604c2188c31102610c2e1858130861f0c3c09842e785ce04c2186c30d0261098e131813084eb0bd413a427785ea09da139c2f504e50cd619a8130865f0cbc098426784ce04c2195c32b02610fe617a844086df0bd421b436b86de04c2078c0f102610b961728130847b201c49141dd977e40843f141a38fbe2b6207ac0f50261061e602801115c1042e8a184d118b6198406140ad815a19e44038805003e273c56640ad8112065c4018109015a004449180f705d2080453a8bf70b4e19343d1817b0456186411081c7224a1274085860117ca08f4879818917e212848b8884d12b6200445b91370e9a45cc5f4410b838e004449180f7040229d45fb87a30c320884a0b88dd109e12840c4908d03f209040ee8bbf08764c543b6848e815b03dc1158221159a061c56c810b001202b410c410b889a2b32056c5a70f4618640e3935103ba449434883f50e9a0904037810b206e) (ReplayFast.packedGroup 6 0x140108003018a32d400289030fde0fe2062c16d1c450086115802102ca058c0c880c50ab6104470040c582ca03b4294851b0a56103c700817f0c8a10841784021893e264462d89190a4a02fa002c00501a6240c18a837506420ce45ab400580063b8448180c506ea038476d80051dbe1b840dc83131dba1c5412586bf0df223c446a872f0ee2233c01089b2800b000c77080e11db6240c1898edd018a0dd438a80d1065e1afc42e83a901e6367408183330a221cc447e88f3000a093466c92b31d55040e0328159020503ce1898edd069a3aac9598cd9057202e409581871226207c4108f8911aa03ca0c3c1d5080e061c1b58a1682071564a44877881c3000c48183131dba0384062837501721c54068832f079a08ac081945b031e104c76f81bb00421b9c068831317d224c429c801f0d9e10ec82e823d044d06ee001890306263b7406283750e2a019405c81031246516c1d4856d00422b343ce812481c32174281851301c1040e77086bf10ba21d443c8feb10da1cc44178102831f0d541a78d9d10e63aaa062c00312060c345ab80c5068e3b7a081c50301c3144476b85bb06650316481830d16ae000c77083131dba1afc0708edb056a040c1998021167a0b645a680c48207144409d810306da0044072882d106223cc436868e820721f443d88f311aa1a3a070c6e70e46240c1868b5700060c4c76e822b01c20ccc288810300431144203802107a1040e0688be90a721b3c113905d003d03864b180c5868a3672001c00301a6240c0818313130e1b0c1d583b910ba0f340628f39061a0dd405c80e11b4e063c0dd8cff055a2324430886b1f1221b4079d45b0e5e104c07941bb87560ee40dd82cd05820e6c2978f068377054402083ab07724cac0f481ef164e3c1c14a89fc831f0eac1dc80650252063c1228e7a831f39ec38a81ed19fe0ab409c8fe51eb20d4c28185771ebd03861dc83ab0626261c0628f3900ca0384094812b031d0386070836b125606e61d48409024b02b41e840e181c2101450b40e1817200d436192a110d23fb444780e0818b03140928065026e063e73d83f319fd049636182a7006a11ac20640c58d860a9c95088691fda00d4094840d002203948058e7b0a22369c0ab8f588007240c08183ab07722174190831516ae0dd400180c50676369c0a48e7a818b062c19d8da68007240c0818313130e0c541ba832116ae0a9c641885d0d860eac1dc83cd0456140c001843b0fb219943bd88fd1fc60cec12f92a31b4e3d5c67f805f0a3e03143f386448007240c2818313130e0c541ba871506422d5c15386c308261cc404188fd00063f8c49d410387560ee41e68903024a320c0c78b57060a0bdc7ae8f2504fe22fc08184210a41063e1dc83ab120621740928c830872369c1e683f906de1f34061898705fe3c943f880c1083e156c438802d088a191428d8f5f1eae33fc2e68f58824b0eac1dc80d30612030c7ae410f821e0ee41d58c92821f31e41d78c6e81a70dec1ec40c38626240a04ecc99076631ca049c2010c9e51bc02d401b8626000411580650802034c30c809300361fb421d8419083a043c3d381c7234632cc1cb83f5198a109c04e85bf1012009c16082bd0cea030c197410fa52e0b249c040d3859601943b6822b00b61fb43d9843b1012006c3b2905b01a628e45658acf1526180c7ec864d245e06e405a8ac911b6189c3c68125078a088c086826a81a701943b6822b00b6034c1ed8a7717fe0e2c0c78bf516a61e3442d83c5138607f2069c76d07a2016c352818f1f724edc06940a7864608a4216401b8802000400d831104ca02b43b6805b00ca029c0be906f0376016c1e8818f021d06ee6dd892307a203dc3528407159905f611a83d103462b341c58b00814f000403281ad0c3e1e2421d8b1b1011006e3db8401000208ac02d80650136029c21289190c86169c3c1860b0f121e342df843b101219d400d836b05b20b4465f83ff0c3e05f40dd923e803700041158401014e10943c4843b00ca1edc40486750f66016c04d85bf0f1a1e0c3218313037a006c0e09351078a166c19e41c18c16169c02d809b00ca074c465923f05aa44ec2679251067906ee33a9351050a06ea00dc5c10b7e182c3c185a70c86246411593d9092a105c00d84a503a601041f441bd8c16000448c822b0642011c9b582d10352187c0be828e814f016c200809b0f6e000411580650c32024c0538469046e2cb42cf859d037a19cc27a84d101de14a40bf864502f61fa440440a7a91a029c0e08ff9244d06f6200861900b6026c3db83130002019448293d9091e250c29c862d0c6616fc21d859d10124d6c0de830d085908d602d80650022114454d8a311fb208d2213c6350bce17ac81d84311f29109602d8001035a026a200c065047e0ff600080ac80f3114403c43fb839e25fa1eccd4f075e356201bc4b7006e1aec1ec43f383da09121ecc50f08490c7618e8123025902be05792911f5d0e6e1d583b91eb501be037923e870f04d40978ca6809304cc02443419a4204f44d2431d863a27c211bc065283a114411b83da864f0c7c008834115c50c7e548845115450c7622889f88627081c02d4187830e0f42121c05b00ca090c031420b9d12082c73740e7806e20342d988a31062039c083c011020e2fd216bc67326b10aa674f8e810772))))) (q (q (q (ReplayFast.packedGroup 6 0x1b2c36686cf015e1eec3da820d01ae06ec02d806501f21c2c0584101800210ec88d928f035a327c145810081af1a6c06b819586e210ea06bc0d7063e016c06988c316ad03e611f800281a703e420c81c707ea038426880d281af016c00080650372202494781ad032a035c1b48b56841b08340dc801e841b0004105c0ad023106ee00080fb037306840384003841606e471983ab021e000a07cc00101f2446a0cad11b00721064070411980b6019411f806281f3106481280e08163016c36686d100021a6c0588f87015e2d5c34b87bb0f6a1c2438380c101f20464495409d813a323a08cc3cf16ae0a4c16f8c85187639aa07cc05b16ae03041e7800118e6212416f892b049202b422140c1879e06e4087800307c621241d5801105363ad2058c69b0da21b34000805b10ba0e849f783a3016202bc365841901c2060c36787bb0f6a1c247fa80c1172207e2060c05b10ba1064070800127de03042cb81b118710306007801d07f208ac02d806501ea095c4048667097610ca058c0af0da21b2c02d86cd10ba10640708183001e019407c8597101219d40bc87bb0f6a1c2438380b103f217dc121900d129102be1fe8001015e1a6c02d80c10e1206c40dd87a7039e21cc1f8873d227a0e92060c001015e1b3436586d10d361a6402d811907f20dbc06087e7032a2174216891912e906561b7800100ca10640db82fd029603e41228fcb0745046600080af0d9a1b4434d805b00ca0c3408c81ad10ba06540db85971012335c1c141958d9a1b4434d805b000221741d083a50f4e4c84439873c823302bc3678119251e10ea08cc30d0d9e1b3434d800100ca165c40485610e123fd40d08f86815f0004032805b0d9a1b4411f8063035a1b3c057928f07f102be000806500b61b34368823f00c6190ca3980650d961b3436787070002016c368823f00c606b4057832102320c34139411982b252242cf85550d0902be000806500b61b34368823f0e0e018c0d685a70b5e190c36786cb02320aa410686730f761ed4384928f015e06c4404843b07f24d4418692b1032a09ac66983b9197909ae13583b9055a120474d41959d4e0ee4717411980ca08fc36686d100b6018c1058065047e1b3c36686cb0da2016c00081890302409462785390f760aa469e8e851cfe331c4e98511124612e43238195023229f2139c2731c9e364c1a68e3a84e709ac1dc8e5b1b360d34724426b9c3a0d2c70f4259845624fc1fa82270bd6148a073c51301cd09368aa84c483730ee41d781b88497092c1dd83ad1e71092e6fb83af1bd908f617a83bb132a377a11ac2351af20eb46bf423587760ed46ba402186720314010805b18c634941dd898c8043016c17c8307004103764ea82350612037206ac36f04f100861d48f33047a379c250869b09223cc406a83af1e463e1c0c084910042251a11ec3bb1e5108d66aa8d8705fe358a030c0612939074e0e989ee845b2cec0088aa6810f00bc04392a28447093c12982ee840f114c4f74205997a0ae471641fd83a6286a0ddd0a50361063615182b919a9046e50e82b1053233a206ecebf0602355206ac98d05fa3ca46be824b01723d9c02d84cb037624047b584bd005611bc35d80dd1ee2096422d8291057638247868059023621bc06a889b031a11fa08dc0590dc6092c3b483df05c211047a7837f0702234206ecf6703763dac35d805b00021db406e848504ea09cc70483650d2e002c277811b11320f7c40b876905163c3206ec4bd05220aec78686e30dfa12f447888f5113620940a280dd10c903ce07981ef8e461c5c17741e993c600444f041df80be009a0e9c7f9003d070649c8011125d06f615d83768377000423c831a83733b4c637800283330194275837c83230f7416a418fa44610f41e5418789821c5c4d184f5090d059615c8f6682c71e5c13c411b84e609d4007811a8153102c054415b8132100c1ea413184560fba085d493050500ee305803a82070dac09840f3a4fa0bba076c2a30501014e029805a817f094c05f408d811a0b6a070c733065d0366901832a81a70a4445540c39aa60cd203dcfa100f6158a024c0490332030c1c38cb0809301241a040d1859a05441bb40c3818630d40cc40c58fda0fe2061cc35135d0306107836e817f1b9c21f409183be08b40488416806349940a5820480431e9c1e140058aa61c82001c00310ba0ea400280210062030405f815b1c45030606083a90062008400280031206019442e8331196a388c241898518a90306001802110ba07b471140318006008401881671c4500c6010800312062174711806507e50086018800300420ccc66c800510ba240c1d483f906de1f3406086650186042c6ae846d0a7503064c880d302722d2a018c0c30062000c7118161120600141fc8d5d0fe20014481836f07f21f341e680d08063000c010833319b20014770885d079a240c5ab80c1018a320c0188e010ab60fe41b786650f9a034620f82ec8063104415985030a623b5c3628031097211f44518827134236742448e22818b0cc465a848302e50306002885d0752031405fc49f1322316c48c80c120a602fc2708e00818b00140018903040e32d2010c3a912060f3442e80050042034c06280d9018a001450283a912060f3442e80050042000c1988cb5117e14643f58052818b0ea448183cd10ba) (ReplayFast.packedGroup 6 0x4c4014905d0ac20f74019823f048207b41b582cf078e0f14683403b8f6e016c002885d002e1c143dd80af0002019401d802b0c621fc48cc843b07f22024114856080771edc02d800510ba019401981e7047d00ce001805a802f005c0ca402d80b62174000897f07f6071c08c4017802e007a015c1c90386274a010c00109a200e4016928e802f1ed482d88030f6a1eec3db8005015e019400b81b90286403c107800107f21b9c01482890c0e1584029805b07c60084015832106ee520c69480332446055439e4033841e000411583a303ea13f408b80cd085e122c0f0402b8ada1584000822b00ca0cbc01580eb01de022c0f8832c805708ac00e839d0e7a089c011873a8043083c00082890ac219d402d8021065e00ac0c0818309be0a7a015c22b00b6019407580ef0116484c0c5829e805308a420c905c8047045c7e081f5065e05241c14021841e19d4000830d0ac20a2473583770042055408b8196804348a40b6881a802f02bc80786e71006014c1fc87b50f761edc0028017004600040bd83770f5a008482e839d03ea082c98884a30b1a08ac18c81a9011a009a010c00110060fe4115805b00422174053863302fe02b44e94023861a000433a822b00b6019449f83c501b6046411f864312324ac40938272802f19d40008017127e02fc19780db00462eba00bd00f000205ec02d80650f5a005c120806300063e1c9f7832703ea018414b4017a01e0004115801708324fbc1978021073a07d4075949d038a008e8128118804300041d18f870306079408c40178dce0004115805b10ba2d5c8cc80c105be02fc0538327065e05fc109824906ba408a002c00100ca20f4010802b002e23fca17800f009a00143dd81f903e6071c0e1819d074609042cb812100662022002c00500ca00a411f8001002e23fca17800f0056008441e80af00ca008c0ce83a30b2e1a8c404870f0067033498240238cee1ed43dd802b0002005ca17800f11da003447f802106360c94189883d015e01940e781b910121fc42cb89bb074a17dc37586a90e1e13340b98225004500a63db8001002e23fca17804d1fea0014094802900420c6c1928311107a0c4c02d8065006636ec7278d3d1d0a39fc74480b901cd00ce0198dc719a639b40c982b303b6004451940338776348c6da8dc51b7e02e438a851301c620b44188feb10da20ba002c001002e50bc02688ff0056008418d832506260c4441e80af0456016c0328245000a1edc4018ff5087605e480784b1006606c40d08399078a4bcc18e82cb025a10244f140338f26393c69e8e851cfe3a2451387150eee09f2002c065048a000400b88ff285e1ed43dd800f0056008418d8325062620f4057806510121fc42cb819d13760e94351870f000a19dc0e781bb09be52740e98539065a2bd2002c00f00020e9435489bb11da003441e8065042a008c00280e90b0a18dc08f812d059607f2002c59b0ce6527432283eb000a155472340238a72008c2f684a32419005e015802106360c941898001107a016c03282bf04ca00cc38680170f6e1eec3da88090fe200ec99d823f248a06b47fd8049046e23046e08e8107763a7a024c06510121fc4386817502de042c08891ad0b3100ee15f92d0802f000401593ef030a00cc010831b064a20f403287bb0f6a1c1440487f10fce165ca4a897f073e45f400b803b095e2bdc2fb403b80ca19cc32285f70aba15440b98949009100ce0108265057e00ac18d83250622000441e80af045600cc37387ff0f6e1eec401870d0876106c02c807127de02041ce81f505ae15642a980cf004e07144a3803b085e016c032823f02de04b451381e902be285c12a81dc81034fbc33a822b078a0e8c00b8183236901c638682bf00b601941cb8c2b07ea071c4a3823f00760b2c0c980679b6e0ce46da40598cea08ac032805900ce0e64615810b04b2071c1e28cab047e05d40914067830617cc2f5800104560e8c033843309fa07d2033c5f304560124033802700e2322c0fa407180ca08dc1208e6515ea3a042358a1680b300041fa93ef0bee403489e804982e601240af8451142d00ce0bc807080570004015804d285e0dc495c843b015e0084188822b0f6e1eec3da870d02621dac1ee80330c6610b2019c00102620c4c056942d0c3e0b8c0d6402b832a008420987b706360c941898311000220f402d80b106ca31b405c871528b621d443b88791f123fac4118fed10da00cc02c8cb71c1637bc0158137105e038c70285030a222164703405980b60c4c1b2831118da1c5419280b101720c6c000883d049601641d7882f1bfa23fc15f890e80b32364015813701c6140c288851311de216470b403380b60c446368325016202e418983650636000441e88290066031412583bb075a33fc7ab82b3026e076c47f8081057e016478340c580b60c94058803306260d941888c6d01720c6c000883d018a23647a08f6d026e038c281851110b223ba062c31b0002016c1da8f351e9a23fc15f833716bd0086057805b000211d41fc849104f611cc06287ef001a00841e0836501620c1c12587f48043031402d898d004208f2069c361060502c611a88d6813b043c04e40af816202bc36786cd0d961b4434d869700ca1eec3da87090e0e08340c480d7002206ec080824301a608b459a819f15c5090e05887090da2)) (q (ReplayFast.packedGroup 6 0x3a1469e8e4f0d9239fa019cb65036100c6032823f0826000447f8311064a0c4c02d8ff5006239b43a48db68063019411f80331b6a00c4691403380b6064c0088367063d00c66e286c91b7d00b6119831f00620872015ce5b077a36d2010c075063600741fe8371000a0194015836b10121e8c000801b00420bcc3de402b805600b41fe805b036201d418d801d06e20014000806506ee05ac404816d00724d440198029040a4ac415783b70c86370a01cc05b00721014204844e805b00741fe807d00ca0dc403a802b06ee20241fe805b03620c6c190801d000a00b201cc05b007211442038a3e80732cc422e8ae2805b019421d9351005a0a34019c21d045a0c7c018c4510126292a016d2a7256605c2015c37700ea0c34015816d02b22ecc727402b86e201d41868321003a0ff4002802b00ca10ec11f84131a7a3a0c7278e810d6e02e4288808280570c4c032823f1d0900a667082af0319008e20c832e803b00c40158023003a01941b888090f460ff4000822b000a10ec1fc817b20b6425c89e873d245204fc2f281b5039a03ac016803302d200e461e82b7005100e689e85f30bd617949148313212e1e8c33b8001045600e42b0832f036e09940f580b28073083c18884c505a500ce1b8806507fa05cc03983d1124603dc326867a806300ac011801d00ca0dc440483fd0456016c2b683d11246180c21d83f9159a03dc84b840726ba44f439e88df0bca06d40e680eb108e413c016c7a3000a000418691a10ac100ae011837100ca022c21d40299546112c5504023804600a40e789ca805300745664023803a01941b888090f4619dc1fe805b000210ec1fc820f20b63e3c1898245022e008c014892301be012c02d935d11ba1c041e8915b034500a63a6810500ca0dc440487a307fa169c3058ebd0cc2248c01481a701ed00a646d88b715ae483c56a40238f46416c7c78245022e0bac0a481550e9a041433b822b00522b3c5658ac70c0619341f0867f158a23740218701065e008c8ad82e70dde07ec564401d80ca050a00ac7ff26a9003e000800f04d2098c401801508ca00e412783d5071203fa00ac263049e00043d1820f08e21d3c63f823107921c8c2f282c4801f0004007836b03de0054129801d20421d3c457839507b90076966801c802b0dac0008c7f065600740a48032801f000434a88030092005435487230e2e1d5463f802b04f200c400783d702c21e4423b81aa802b01244018001002a31fc115802b001e00ec08b8030801f0004005800f0132444c28b82d5008e11ec13c402b900a200c115800118fe1a54016802b02c2058a01dc001002a0124401803b009e059c1ea404f85aa1bc41ea875b02da13fa01dc70508f61d6c13c8161031d0056024800104a6115c2308465002a00343a78d2900760e540c84049900600040f7820307ce1304246821107da268c168808f0132045c01d401d807200043d1836b01e60074401800103de4a4c3a193310d3e10ac986401d807200041b581ef0d2a03d417d80d903b20054006801d007630ac16883f70a2e23143e7926f00fe09ba01cc263100609a40008465008600e412782bb0076125c3cb829c8077444c0e783168073098c232800106a100ce01692a9043e045c019824f04d20f52019c00100620b3c0a380d8806300041b5814b05d6200c2638278805b09444019159039e0f5421d86ad2446056c3af822f022e4c144d183a504d200b4018836a805745641c781cf07221e8c804843b048a103c0ad802b008600b41b5846502da055406a82310c66061a016c1ef07d900ae0e7815b07221ab48aa94490fa20ca40aa83dd19d900a651c801314ed008602d806501f9005e02d806501f100163dd87b7000a016c0008017005200cc01c87ef0fe21f9c401802d0b2e106401081c3039e03ec015813f009e072c17e4021805a106c20c8597030617cc386805b0002019401d81c70746008402782cd03e60124120404f81a630e2024c16102da055440780dd0ad201e40cc93ab06e500862f7802103ce296a01dc001009e0462016c183000200b44bf81c7009d00e601480330306005c38687bb0f6e0014057806508760fe402988090262106420d8039007617bc2f5822b01c2012402c80eb011e01b4167405980b6019412080588093016c03280f51022090411b82a8807700143db80170e1a00a4019843b07f2014c0328809007205e420c80af00b6319c1b58241046e0aa42808272807305e420c8183000208ac02d80650386073c0e683a3260a00e4190836b0116091401d8559035a277c0e882a88073038434e80eb01de15aa019c029002e1c3438287b50f761edc00280af000208ac032837108760fe495c8053101210640bc8033227a40342fb85ab27de0f148048c7b004648cc0704033887605e4029870d045600cc024862d007224fc1fa83c5078d00e61fc843b02f218b4019818100b6000403283a300c600e41b59305048208dc16b82a8807310ec20c80530002038401c90250cc20182031c06f0bed018602d8065059e07b40508059846e167c154404988361c14000804927de523c25485f680931064382822b127e09641ee82c30a461344070403b80b6019412280628067019444181188053005c3da87bb0f6e0014057803b06e2016c04e83cf10ba1c34382822b00ca10ec1fc880900a6) (ReplayFast.packedGroup 6 0x840768031000e3ddc1c280451ea60b741c982e8806f005c01b402d800200fc0198d8300563c4c00b805d0256343c0168037858e0dda016c0011b06005c7778035005e0ddc1668f7d1ece00b4430881701d900ce000801d1efe21c4796802b06963c4a018c6bd096e1bea017c017006500ae000801d1efe005c9598d0f007e00ac0de802f1b5a04ac6c18e91000200747bf92b31a1e005c0de802f1b5a015477794071efa1af41bb8291006209140ea8087096212f44bb859e806315b4282402f80021bc40a6862904f100ae000801d1efe4acc68786f1002e326c64e8f7b027204cc6c18dad1d22244408e806910e6087c9358221039e00ac97586890d0e00543ac402b802e0224122401d800200ac00e802f007e0c2a017c001003a3cb401b82bb00610076000801d00570d1c7a2401d803a00bc01f802a805f000437286e1007100ae000801d005600bc7be402b800200ac68788d31ddd01062b685068057000400b8377058200aa01ccf7d10e63c4a018c34f1e250086000805f1dde22441db822b1c2201040c082dd004209e2016c0011ece3bbc12f911904b63ddc7be92ed076e1374016402f90e600ae1ac8f12803b00046d6801d06923d1200ec001003a36b4018802a803b00040178d0f005636b400e82c1007100be000802b1b5a3bbc00b804306f226441488503008e00bc02b8f7d1eee1af437084bd28fe0512023c0011b5a1d3400b8f7b0ace04cc2a18a13002227aa021c00100630c3c018403f802e2812017c001058600e2015c0011b5a3bbc0618279005600bc0008017280e00e2017c0010186005c017803385220dda017c001005e3ddc7be86e11dde1af46c180331a1e12f440c40338002030c00b803305820dda01bc01706ed00ce0008038805f00047778f7d1b0600d405b80c3002e3d9c157802f1a1e04ac02a81c1006e384401f8085096200cc4828f80807f00047778f67055e360c01a8247103e2084405886302ee513c1d48ff925d900de1578035076e076c32a944e806700040958f67006a02dc00b86b910d23fb47488217140a40a2017c001002e011426b8fb3007100b64828e10805700041298dad1b061d3400b8f7b025e150c0158d0f005a3df401b8f77008a3d9c157835b1e260b0403d89fa805b00040158d0f1b5a266c01c402b800236b47bd85431b061d340158f7d005a00046d68d831ef604bc00b8f770a7225f42878fa1144100b636780011b5a326c64e835b06be3c4a015c6bd0dc20ac425f8818802f00040158dad006600fc6c180471dde010c7be86bd009200b4687802f02da3dec25f9429104e223400b8c491efd005e000802d1a1e00bc019804900863df40238eef005636b402a812902da3dec00b803f04f211b46c180350d7a01447bb84bf04c2326c64e81e308ca12b400680cb0fa619140258f1321fa4bb488b86d90b7a1262025c0010095012600080431efa011c777803305620122021c001008e3bbc0268d0f00860ab47b340438002013c019802b007e011c0268d0f0d9e3ddc35a8d831dde00d46d6804300a312e4287929d28510136000802b1b5a00cc4cd804c809f0004019802b1b5a326c64e835f009b0d5c7894047808e00cc02682bb125501360008f13009700ac1ab8dac805b00040168032808f00040198047009300b46874047800200cc0238f2d1fae3c4c1508f66808f00040238f7d005636b41488049069a3c4a024c0010da2326c64e825c808f00040b2404392e23dea01fc00112de00ca01cc35b1e2500ce0008f4500560d146d6402b800200cc000802f0292360c015814f0a7200e40618f4500023dec7bb850f1a1e12e40948c9b193a30245f484e900220d8c1b3897901ca0294789402b800200e47a2802b068e3dfa015c001007e00e4017814901861b74028829d018e053c1118463255200ac08a84a303661b9ca4c402b800200e40a4829d00563d1201fc001007200bc0a4829d01863d1445d803f1efe00ae87e802a807f000401c802f02920a740618ffd1262251445d8f450e9a0d0c7898c95049a007a01dc805003d00e600089728067055c748403186aa3cb2017c0011d2100b60b38e9080570cfc78940298fb2075c396801115a9009e1108088804700a467080231986336a011c2b10549008601f80bd03bd00760ae83788037248c0098acc802f00bc2a74005874e0e8c172826d004d000ea4e8639222d000603283fd003a08fc1b883f90002000c010805b0622001403380170e9239b200bc01707760aaa00bce6d0672396a000c00307fa07dc000800308b60016011801d003500060018371002e0dc421d800306e20fe40118267009a0ff400081ad0c3e0014011401787f20c42002c60b026210b2001c02b00ea008c010801d07fa001416c80410036016c00080170006412c5b281ae80570dc402d843b0056106404d402b805a01d4015802100b636dc1db8e5e80570ce4011801d00b6006c015402d80423884016819508320ce470f402d8136016a011c371087600c40118075004200741fe80050002019411f802d1a2a0c4447f83d3116a0adc3dc87b325ae18ac31886330b4e01dc14383eb085900c6011876d003a0ff40be402380ea008400e83fd06e200140188195002f0c4c0008119002e409401140318876000447f8311064a0c4c02d8065082608fc01881ad0066))) (q (q (ReplayFast.packedGroup 5 0x5454e4019a6ba015200ac011003e113422e800926a22b02007c92300a6180400f8001159a2c0489681bf001211749a88bbe801b2014000c01b0002002e008823a800b0044253400180021e8c40280550022014c02180392906416c00580050e7a44f40da85f3001a15b40278c8b09fe11840788a3d002a05cc1ff800e802b00441b5800f925602a442388df27be112c55d400d800a48a400587a320b60114021800100aa004400a90fd001a34a40b693051f820bac0db86e7001e00b4495889f009100363d1905b008643f43e980190fb21e8c82d80430e4601149828fc105d625d422a81b7098200340078277007d005689e85f32452083c3e987d904de131400a80190f2e00a40034019a27a073439e80470032040c461401980320d5c013401582da00cc1ab801c800b002c0008805022e013c3d1905b0086045c7e086e7008a4c1410f8113008200e43e98015244600d4002800f1256008c0a88152802b05540ab80370041002e3d1905b008600040e79097022e12d47e04001802227b44e58057100a014c000824512a6188c01e89a709261604005400184a2073c3d180110cea186461580ad033600540348001199a18ec3e883c704e20ec421e8025051500063d18619185600540e783bf100a19d4029900d254e17dc1b485d71a6200c424c8fb3134e31ec000401584a2073c33a892d289218f41e38051002a34c49584057939620147e58d2b015a091202ac80301ed005633a801505ae13fa029c99317c901460e29010809f027c0088ad115ae15d4491404d80222b5a025c5e50bea0b12000c0010be10126000811a808f0004064404580021d3a021c00118fd01060008470807f0004061403d8002238201cc001084500de00092f0806b00047ea4033800236aa018c001190d00be0008c64805b00047bc402b80023a4a013c0011dfd00860008f42803b000478840198002368a00bc0890a8e0022005c0011d19001e00c8007002e201450b8011040d001e0008e91001601040008019000e3d147bd813b1b0604d46d6813d1a1e3a44929801f12ce000400e8f7f193608943fe876f130100660008e910017005c12280270481001e000802d1b5a002c68780d1000e3df2005c001005e00747bf802d1b5a00fc0198d830056005c64d8c9d02723dec7488559292e0064010879b018e01ac5848eef0d161ffc00589a70aee10d4258850309a600f47bb402180023c4c1a58f2c800f00040168dad006600747bf8007169a229c1638278800f00040168dad00be00ac78986e3005e00747bf803f0066360c7bd80371dde09e401a9119255221844358413102e406c4468f6707ca) (ReplayFast.packedGroup 4 0x1e443d19413241500565668201003e20145208922801f236c46e88a5109e4d5a004c1411601000600f8805000100160268bf08003140c0028acd0002003c08340018012000400f867504560242007c009000a2b3400d8b0104020004491822b003e17ec1b880f719e60ba40078108801300145df8005159a006c58080011246140c11580090c2e028c89b81070bf646ac0c490dd04710026566801b1602080449183d10c061efc52091ab05d217840d140058002248c00f801100120054560880301ee1f0c04483d1000a180c9ef80b511ce1db444a86df206624aa00ac9230022002454e801f29060f44301820f000219d411588030122005407b8ad911ba1c048ad82e909ce272a004c0110002007c33a822b088e2b0400480910345002600884471582248c0008f8d11be211c2268009003e08ac00782e9015a12cc1e8400f9fc2139c87b806d08290006007801f00020b2a00ac9230032007a007c01f00022c04084800f159a248c0298601003e0004580941711b622dc00a801d17e2027c9d7401d959a248ca0b88dd109e0804115801f0eaa1d5c22e8bbf100603dc00e8fe1071a0ec40258bae803b0ba405688e907a1003e00f8001160200740074015803e00043a680151602003c3a6801d820a04349e88bf0802b1d3400f80010022)) (q (ReplayFast.packedGroup 3 0x236c45b80011266007c0078003020a045c00284f30ae2152c3a6862302aa055c1a380208007001c00481cf003e02241e880f712464f7c46d87a30026003400089330cae425c001823128922b0400281ff0e9a1f0c05d400f800e00244e5801a800f003c00383d1003e005400bc5c3021100562288acd003e2014491800707a2003c000893301ee195c5df8015034616847c685fb11b623749e78209109e142c8f74015a4f2005a007c125000f114407b801f159a080400382e9100a02544914007802a068c5668001040207543378221126603dc32b801f100a1e4400c8923047e001c917802f00561f6c00740198c16) (q (ReplayFast.packedGroup 2 0x1e1658002800b04a41224003959a00ec001803b028600ec00083d10012025c4914003815a000c044801f1006248c601864d000204a41108241159a069410081a31f1a23744278017177e086c22c81890155000e044801f002202b400b82188003256c00f8803003e2014003808907a2002407b892327be) (ReplayFast.packedGroup 0 0x6000401d80070442022400280091f96272a004c00b0005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30425 : (runProg 6 (evenMask 217) (s30425,get4 s30425 0) p30425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 15] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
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
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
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
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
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
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h31 h56 h64 h78 h87 h92 h96 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u95 := (R u31 Z1572 31)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30425 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3263 u95 95),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u45 Z622 45),(R (R Z4834 u56 56) u120 120),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1419,(R Z5782 u96 96),Z1419,Z1419⟩,⟨(R u43 Z2247 43),Z7246,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z162,Z3555,Z162,Z162⟩,⟨Z960,Z5028,Z960,Z960⟩,⟨Z1756,Z6404,Z1756,Z1756⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7356 u16 16) u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z298 u78 78),Z3817,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1105,(R (R (R Z5273 u56 56) u96 96) u120 120),Z1105,Z1105⟩,⟨Z1939,(R Z6842 u92 92),Z1939,Z1939⟩,⟨(R (R Z2654 u56 56) u60 60),Z7506,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4472,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1258,Z5638,Z1258,Z1258⟩,⟨Z2067,(R Z7003 u30 30),Z2067,Z2067⟩,⟨(R u124 Z2973 124),(R Z7792 u30 30),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3352,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z724,Z4876,Z724,Z724⟩,⟨Z1501,(R (R Z5849 u56 56) u120 120),Z1501,Z1501⟩,⟨(R u45 Z2305 45),(R Z7295 u16 16),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z184,Z3639,Z184,Z184⟩,⟨Z997,(R Z5076 u78 78),Z997,Z997⟩,⟨Z1807,Z6694,Z1807,Z1807⟩,⟨(R u113 Z2511 113),(R Z7388 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3876,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1135,Z5340,Z1135,Z1135⟩,⟨Z1979,Z6895,Z1979,Z1979⟩,⟨(R u113 Z2719 113),(R Z7578 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z499,Z4536,Z499,Z499⟩,⟨Z1302,(R Z5671 u96 96),Z1302,Z1302⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7098 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3420,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z827 u78 78) u96 96),Z4926,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R (R Z1571 u78 78) u96 96),Z6006,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u109 Z2326 109),(R Z7314 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3691,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1021,(R (R (R Z5144 u56 56) u78 78) u120 120),Z1021,Z1021⟩,⟨Z1858,(R Z6766 u16 16),Z1858,Z1858⟩,⟨(R u49 Z2528 49),Z7419,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4052 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u23 Z1154 23),(R (R Z5408 u56 56) u120 120),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1996,(R Z6925 u16 16),Z1996,Z1996⟩,⟨Z2780,(R Z7650 u92 92),Z2780,Z2780⟩⟩,⟨⟨(R u107 Z542 107),Z4648,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1338,(R Z5715 u96 96),Z1338,Z1338⟩,⟨Z2201,(R Z7182 u16 16),Z2201,Z2201⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3488,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z907,(R Z4992 u96 96),Z907,Z907⟩,⟨(R u31 Z1588 31),(R Z6242 u16 16),(R u31 Z1588 31),(R u31 Z1588 31)⟩,⟨(R u109 Z2360 109),(R (R Z7334 u16 16) u30 30),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z268,Z3761,Z268,Z268⟩,⟨(R u23 Z1046 23),(R (R (R Z5189 u56 56) u78 78) u120 120),(R u23 Z1046 23),(R u23 Z1046 23)⟩,⟨Z1882,Z6788,Z1882,Z1882⟩,⟨(R u49 Z2576 49),Z7442,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z393,(R (R (R Z4176 u56 56) u78 78) u120 120),Z393,Z393⟩,⟨(R u23 Z1202 23),Z5590,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2041,(R Z6962 u30 30),Z2041,Z2041⟩,⟨(R Z2839 u87 87),(R (R Z7734 u30 30) u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4733 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u31 Z1361 31),(R Z5754 u96 96),(R u31 Z1361 31),(R u31 Z1361 31)⟩,⟨(R u107 Z2228 107),Z7216,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 (R (R Z3314 u96 96) u120 120) 128),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u45 Z634 45),(R Z4849 u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1427,(R (R Z5792 u56 56) u120 120),Z1427,Z1427⟩,⟨(R u107 Z2270 107),(R Z7253 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z166,Z3582,Z166,Z166⟩,⟨(R Z984 u87 87),(R (R Z5043 u56 56) u120 120),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1771,Z6476,Z1771,Z1771⟩,⟨(R u128 Z2480 128),(R (R Z7360 u16 16) u92 92),(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z309,Z3842,Z309,Z309⟩,⟨Z1114,Z5284,Z1114,Z1114⟩,⟨Z1950,(R Z6849 u30 30),Z1950,Z1950⟩,⟨(R u124 Z2669 124),(R Z7525 u92 92),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z459,Z4488,Z459,Z459⟩,⟨Z1278,(R (R Z5648 u56 56) u120 120),Z1278,Z1278⟩,⟨Z2079,(R Z7037 u16 16),Z2079,Z2079⟩,(R u124 Z2984 124)⟩⟩,⟨⟨⟨Z35,Z3372,Z35,Z35⟩,⟨Z772,(R (R Z4894 u56 56) u120 120),Z772,Z772⟩,⟨(R Z1516 u95 95),(R (R Z5859 u56 56) u120 120),(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨(R u45 Z2312 45),(R Z7300 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z188,Z3654,Z188,Z188⟩,⟨Z1001,(R (R (R Z5084 u56 56) u78 78) u120 120),Z1001,Z1001⟩,⟨(R u107 Z1827 107),(R Z6721 u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2515 113),Z7399,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z353,Z3881,Z353,Z353⟩,⟨Z1141,(R Z5353 u96 96),Z1141,Z1141⟩,⟨Z1984,Z6906,Z1984,Z1984⟩,⟨Z2731,(R Z7593 u92 92),Z2731,Z2731⟩⟩,⟨⟨(R Z506 u78 78),(R Z4560 u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1307,Z5686,Z1307,Z1307⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7131 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u107 Z3037 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3437,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4940,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u31 Z1576 31),Z6120,(R u31 Z1576 31),(R u31 Z1576 31)⟩,⟨(R u45 Z2330 45),(R Z7318 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3713,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1028,(R (R Z5151 u78 78) u96 96),Z1028,Z1028⟩,⟨Z1866,(R (R Z6770 u16 16) u30 30),Z1866,Z1866⟩,⟨(R u49 Z2532 49),(R Z7425 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z381,Z4096,Z381,Z381⟩,⟨(R u23 Z1158 23),Z5435,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2018,(R Z6930 u16 16),Z2018,Z2018⟩,⟨Z2785,Z7683,Z2785,Z2785⟩⟩,⟨⟨(R u107 Z551 107),Z4672,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1342,(R (R Z5728 u56 56) u120 120),Z1342,Z1342⟩,⟨Z2205,Z7189,Z2205,Z2205⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3495,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z923,Z5001,Z923,Z923⟩,⟨(R u31 (R u23 Z1592 23) 31),Z6296,(R u31 (R u23 Z1592 23) 31),(R u31 (R u23 Z1592 23) 31)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7339 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z273,Z3765,Z273,Z273⟩,⟨Z1078,(R (R Z5243 u56 56) u120 120),Z1078,Z1078⟩,⟨Z1886,(R Z6797 u30 30),Z1886,Z1886⟩,⟨(R u113 Z2603 113),(R Z7449 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z397,Z4208,Z397,Z397⟩,⟨(R u23 Z1209 23),Z5597,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2047,Z6971,Z2047,Z2047⟩,⟨(R u113 Z2937 113),(R (R Z7739 u30 30) u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z593,(R Z4757 u78 78),Z593,Z593⟩,⟨Z1384,(R (R (R Z5764 u56 56) u96 96) u120 120),Z1384,Z1384⟩,⟨(R u107 Z2233 107),Z7224,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3191⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3322,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u109 Z663 109),(R Z4860 u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1439 u60 60),(R (R Z5813 u56 56) u120 120),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7261 u30 30),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩⟩,⟨⟨Z174,Z3616,Z174,Z174⟩,⟨Z989,(R Z5057 u78 78),Z989,Z989⟩,⟨Z1777,Z6526,Z1777,Z1777⟩,⟨(R u49 Z2495 49),(R (R Z7366 u16 16) u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z330,Z3849,Z330,Z330⟩,⟨Z1126,(R (R Z5299 u56 56) u120 120),Z1126,Z1126⟩,⟨Z1959,Z6863,Z1959,Z1959⟩,⟨Z2681,(R Z7533 u30 30),Z2681,Z2681⟩⟩,⟨⟨Z472,(R (R Z4498 u56 56) u120 120),Z472,Z472⟩,⟨Z1284,(R (R Z5659 u56 56) u120 120),Z1284,Z1284⟩,⟨Z2086,(R Z7056 u16 16),Z2086,Z2086⟩,(R u124 Z2988 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3380,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z776 u95 95),(R Z4904 u78 78),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1552,Z5954,Z1552,Z1552⟩,⟨(R u109 Z2316 109),(R Z7304 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z192,Z3672,Z192,Z192⟩,⟨Z1005,(R Z5115 u78 78),Z1005,Z1005⟩,⟨Z1837,Z6736,Z1837,Z1837⟩,⟨(R u113 Z2519 113),Z7405,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z359,(R Z3980 u78 78),Z359,Z359⟩,⟨Z1145,(R Z5363 u96 96),Z1145,Z1145⟩,⟨Z1988,Z6915,Z1988,Z1988⟩,⟨(R Z2757 u56 56),Z7623,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4574 u56 56) u96 96) u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1315,(R (R Z5698 u56 56) u120 120),Z1315,Z1315⟩,⟨Z2170,(R Z7173 u16 16),Z2170,Z2170⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3454,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4947,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u31 (R u23 Z1580 23) 31),Z6186,(R u31 (R u23 Z1580 23) 31),(R u31 (R u23 Z1580 23) 31)⟩,⟨(R u45 Z2334 45),(R (R Z7323 u16 16) u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z247,Z3721,Z247,Z247⟩,⟨(R Z1037 u92 92),(R (R (R Z5161 u56 56) u78 78) u120 120),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1873,(R Z6775 u16 16),Z1873,Z1873⟩,⟨(R u113 Z2552 113),Z7432,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z385,Z4120,Z385,Z385⟩,⟨(R u31 (R u23 Z1162 23) 31),(R (R Z5477 u56 56) u120 120),(R u31 (R u23 Z1162 23) 31),(R u31 (R u23 Z1162 23) 31)⟩,⟨Z2023,(R Z6936 u92 92),Z2023,Z2023⟩,⟨(R u23 Z2807 23),(R Z7695 u92 92),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4694 u56 56) u120 120),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1352,(R (R Z5739 u56 56) u120 120),Z1352,Z1352⟩,⟨(R u43 Z2214 43),(R Z7193 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨Z139,Z3505,Z139,Z139⟩,⟨Z929,Z5011,Z929,Z929⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6310 u92 92),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7344 u16 16) u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z285,Z3794,Z285,Z285⟩,⟨Z1093,(R Z5258 u96 96),Z1093,Z1093⟩,⟨Z1890,(R Z6808 u92 92),Z1890,Z1890⟩,⟨(R u113 Z2614 113),(R Z7459 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z401,(R (R Z4240 u56 56) u120 120),Z401,Z401⟩,⟨(R (R Z1248 u87 87) u96 96),(R Z5609 u96 96),(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨Z2051,Z6978,Z2051,Z2051⟩,⟨Z2953,(R Z7764 u92 92),Z2953,Z2953⟩⟩,⟨⟨Z609,Z4768,Z609,Z609⟩,⟨(R (R Z1409 u92 92) u95 95),(R (R (R Z5770 u56 56) u96 96) u120 120),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨(R u107 Z2238 107),(R Z7229 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3327,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z693 u16 16),(R Z4866 u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1497,(R (R Z5833 u56 56) u120 120),Z1497,Z1497⟩,⟨(R u124 (R u107 Z2278 107) 124),Z7281,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩⟩,⟨⟨Z179,Z3632,Z179,Z179⟩,⟨Z993,(R Z5067 u78 78),Z993,Z993⟩,⟨Z1781,(R Z6564 u92 92),Z1781,Z1781⟩,⟨(R u113 Z2507 113),(R Z7379 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z341,Z3868,Z341,Z341⟩,⟨Z1131,Z5316,Z1131,Z1131⟩,⟨Z1972,Z6871,Z1972,Z1972⟩,⟨(R u113 Z2712 113),(R Z7568 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z484,(R Z4516 u96 96),Z484,Z484⟩,⟨Z1293,(R Z5666 u96 96),Z1293,Z1293⟩,⟨(R Z2096 u120 120),(R Z7065 u16 16),(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z2999⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3401,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z821,(R (R Z4911 u78 78) u96 96),Z821,Z821⟩,⟨(R Z1567 u96 96),(R Z5967 u16 16),(R Z1567 u96 96),(R Z1567 u96 96)⟩,⟨(R u109 Z2322 109),(R Z7309 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3683,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1009,(R (R Z5128 u78 78) u96 96),Z1009,Z1009⟩,⟨Z1850,Z6758,Z1850,Z1850⟩,⟨(R u49 Z2524 49),Z7412,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z366,(R Z4011 u96 96),Z366,Z366⟩,⟨(R u31 (R u23 Z1150 23) 31),(R Z5376 u96 96),(R u31 (R u23 Z1150 23) 31),(R u31 (R u23 Z1150 23) 31)⟩,⟨Z1992,(R Z6920 u16 16),Z1992,Z1992⟩,⟨Z2770,Z7641,Z2770,Z2770⟩⟩,⟨⟨(R u43 Z519 43),Z4600,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1322,(R (R Z5704 u56 56) u120 120),Z1322,Z1322⟩,⟨Z2178,(R Z7177 u16 16),Z2178,Z2178⟩,(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3460,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z895,Z4982,Z895,Z895⟩,⟨(R u31 Z1584 31),Z6222,(R u31 Z1584 31),(R u31 Z1584 31)⟩,⟨(R u45 Z2338 45),(R Z7328 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z261,Z3756,Z261,Z261⟩,⟨(R Z1041 u92 92),(R (R (R Z5179 u56 56) u78 78) u120 120),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1877,Z6782,Z1877,Z1877⟩,⟨(R u113 Z2556 113),Z7438,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z389,(R Z4166 u78 78),Z389,Z389⟩,⟨(R u31 (R u23 Z1166 23) 31),(R (R Z5505 u56 56) u120 120),(R u31 (R u23 Z1166 23) 31),(R u31 (R u23 Z1166 23) 31)⟩,⟨Z2032,Z6944,Z2032,Z2032⟩,⟨(R (R Z2835 u87 87) u120 120),Z7721,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z573,(R (R Z4718 u56 56) u120 120),Z573,Z573⟩,⟨(R Z1356 u92 92),Z5746,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2224 43),Z7204,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3158⟩⟩,⟨⟨⟨Z152,Z3525,Z152,Z152⟩,⟨Z933,(R (R (R Z5017 u56 56) u96 96) u120 120),Z933,Z933⟩,⟨Z1731,Z6344,Z1731,Z1731⟩,⟨Z2435,(R Z7349 u16 16),Z2435,Z2435⟩⟩,⟨⟨(R Z294 u78 78),Z3810,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1098,(R Z5268 u96 96),Z1098,Z1098⟩,⟨(R u109 Z1925 109),Z6824,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2650 u56 56) u60 60),Z7484,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4430 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1253 u96 96) u120 120),(R Z5616 u96 96),(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨Z2058,Z6990,Z2058,Z2058⟩,⟨(R Z2968 u60 60),(R Z7782 u30 30),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4789 u96 96),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1414,(R Z5777 u96 96),Z1414,Z1414⟩,⟨Z2242,(R Z7238 u92 92),Z2242,Z2242⟩,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 (R u124 Z3291 124) 128),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u45 Z625 45),(R Z4839 u96 96),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1421,(R (R (R Z5784 u56 56) u96 96) u120 120),Z1421,Z1421⟩,⟨(R u43 Z2249 43),(R (R Z7248 u30 30) u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z163,Z3570,Z163,Z163⟩,⟨Z970,(R (R Z5032 u56 56) u120 120),Z970,Z970⟩,⟨Z1768,Z6440,Z1768,Z1768⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7357 u16 16) u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z299 u78 78),Z3818,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1107,(R Z5275 u96 96),Z1107,Z1107⟩,⟨Z1943,(R Z6843 u92 92),Z1943,Z1943⟩,⟨(R u124 Z2662 124),Z7507,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4474 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1270,(R (R Z5639 u56 56) u120 120),Z1270,Z1270⟩,⟨(R Z2072 u56 56),(R Z7005 u30 30),(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R u124 Z2975 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3353,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z746 u16 16),(R (R Z4879 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1513 u95 95),(R (R Z5853 u56 56) u120 120),(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨(R u45 Z2309 45),(R Z7296 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z185,Z3641,Z185,Z185⟩,⟨Z998,(R (R Z5078 u78 78) u96 96),Z998,Z998⟩,⟨(R u107 Z1815 107),Z6713,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2512 113),(R Z7390 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3878,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1136,Z5341,Z1136,Z1136⟩,⟨Z1981,(R Z6901 u16 16),Z1981,Z1981⟩,⟨(R u113 Z2720 113),Z7584,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z500,(R (R Z4540 u56 56) u120 120),Z500,Z500⟩,⟨Z1304,(R (R Z5676 u56 56) u120 120),Z1304,Z1304⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7109 u30 30),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3432,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z828 u96 96),(R Z4927 u96 96),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R u31 Z1573 31),Z6008,(R u31 Z1573 31),(R u31 Z1573 31)⟩,⟨(R u109 Z2327 109),(R Z7315 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3707,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1022,(R Z5147 u78 78),Z1022,Z1022⟩,⟨Z1859,(R Z6767 u16 16),Z1859,Z1859⟩,⟨(R u49 Z2529 49),Z7421,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z378 u16 16),Z4056,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u23 Z1155 23),(R (R Z5414 u56 56) u120 120),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2006,(R Z6926 u16 16),Z2006,Z2006⟩,⟨(R Z2781 u120 120),(R Z7654 u30 30),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u107 Z545 107),Z4652,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1339,(R Z5716 u96 96),Z1339,Z1339⟩,⟨Z2202,(R Z7183 u16 16),Z2202,Z2202⟩,(R u45 Z3115 45)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3489,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z920,Z4993,Z920,Z920⟩,⟨(R u31 (R u23 Z1589 23) 31),(R Z6244 u16 16),(R u31 (R u23 Z1589 23) 31),(R u31 (R u23 Z1589 23) 31)⟩,⟨(R u109 Z2361 109),(R Z7336 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z270,Z3762,Z270,Z270⟩,⟨Z1067,(R Z5198 u96 96),Z1067,Z1067⟩,⟨Z1883,Z6793,Z1883,Z1883⟩,⟨(R u49 Z2579 49),(R (R Z7444 u30 30) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z394,(R Z4184 u78 78),Z394,Z394⟩,⟨(R u23 Z1203 23),Z5593,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2043,Z6965,Z2043,Z2043⟩,⟨(R u49 Z2902 49),(R (R Z7735 u30 30) u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4741 u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1362,(R Z5755 u96 96),Z1362,Z1362⟩,⟨(R u107 Z2229 107),(R Z7217 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3317,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u109 Z657 109),(R (R Z4855 u56 56) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1430,(R (R Z5803 u56 56) u120 120),Z1430,Z1430⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7255 u92 92),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩⟩,⟨⟨Z167,Z3589,Z167,Z167⟩,⟨(R Z985 u87 87),(R (R Z5047 u56 56) u120 120),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1772,Z6484,Z1772,Z1772⟩,⟨(R u128 Z2481 128),(R (R Z7363 u16 16) u30 30),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨(R u23 Z310 23),Z3843,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1122,(R (R Z5288 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1953,(R Z6850 u30 30),Z1953,Z1953⟩,⟨Z2670,(R Z7526 u92 92),Z2670,Z2670⟩⟩,⟨⟨Z463,Z4492,Z463,Z463⟩,⟨Z1279,(R (R Z5649 u56 56) u120 120),Z1279,Z1279⟩,⟨Z2080,(R Z7053 u16 16),Z2080,Z2080⟩,(R u124 Z2985 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3373,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z773 u95 95),Z4897,(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1517,(R (R Z5864 u56 56) u120 120),Z1517,Z1517⟩,⟨(R u109 Z2313 109),(R Z7301 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z189,Z3656,Z189,Z189⟩,⟨Z1002,(R Z5086 u78 78),Z1002,Z1002⟩,⟨(R u107 Z1828 107),Z6725,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2516 113),Z7400,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z354,Z3882,Z354,Z354⟩,⟨Z1142,Z5358,Z1142,Z1142⟩,⟨Z1985,(R Z6907 u92 92),Z1985,Z1985⟩,⟨Z2734,(R Z7595 u92 92),Z2734,Z2734⟩⟩,⟨⟨(R Z507 u78 78),(R Z4564 u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1309,(R (R Z5689 u56 56) u120 120),Z1309,Z1309⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7139 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u107 Z3041 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3439,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4942 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u31 (R u23 Z1577 23) 31),Z6124,(R u31 (R u23 Z1577 23) 31),(R u31 (R u23 Z1577 23) 31)⟩,⟨(R u45 Z2331 45),(R Z7320 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3715,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1031,(R (R Z5152 u78 78) u96 96),Z1031,Z1031⟩,⟨Z1867,(R Z6772 u16 16),Z1867,Z1867⟩,⟨(R u113 Z2549 113),Z7428,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z382,Z4100,Z382,Z382⟩,⟨(R u31 (R u23 Z1159 23) 31),(R (R Z5450 u56 56) u120 120),(R u31 (R u23 Z1159 23) 31),(R u31 (R u23 Z1159 23) 31)⟩,⟨Z2020,Z6933,Z2020,Z2020⟩,⟨(R Z2786 u120 120),(R (R Z7688 u30 30) u92 92),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u107 Z554 107),Z4676,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1343,Z5731,Z1343,Z1343⟩,⟨Z2206,Z7190,Z2206,Z2206⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3496,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z924,(R Z5002 u96 96),Z924,Z924⟩,⟨(R u31 Z1630 31),Z6304,(R u31 Z1630 31),(R u31 Z1630 31)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7340 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z276,Z3767,Z276,Z276⟩,⟨(R Z1089 u87 87),Z5247,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1887,Z6800,Z1887,Z1887⟩,⟨(R u113 Z2604 113),(R Z7451 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z398,(R Z4216 u96 96),Z398,Z398⟩,⟨Z1218,(R (R Z5604 u56 56) u120 120),Z1218,Z1218⟩,⟨Z2048,(R Z6972 u92 92),Z2048,Z2048⟩,⟨Z2942,(R Z7750 u92 92),Z2942,Z2942⟩⟩,⟨⟨Z596,(R Z4761 u78 78),Z596,Z596⟩,⟨Z1400,(R Z5767 u96 96),Z1400,Z1400⟩,⟨(R u107 Z2234 107),Z7225,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3193⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3324,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u109 Z664 109),(R Z4861 u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1466,(R (R Z5819 u56 56) u120 120),Z1466,Z1466⟩,⟨(R u107 Z2275 107),(R Z7263 u30 30),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z175,Z3618,Z175,Z175⟩,⟨Z990,(R (R Z5063 u78 78) u96 96),Z990,Z990⟩,⟨Z1778,Z6528,Z1778,Z1778⟩,⟨(R u49 Z2496 49),(R (R Z7368 u16 16) u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z331,Z3854,Z331,Z331⟩,⟨Z1128,(R (R Z5303 u56 56) u120 120),Z1128,Z1128⟩,⟨Z1962,Z6867,Z1962,Z1962⟩,⟨(R u49 Z2682 49),(R Z7535 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z475,(R (R Z4499 u56 56) u120 120),Z475,Z475⟩,⟨Z1286,Z5661,Z1286,Z1286⟩,⟨Z2088,(R (R Z7058 u16 16) u92 92),Z2088,Z2088⟩,Z2989⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3392,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z808,(R Z4905 u78 78),Z808,Z808⟩,⟨Z1554,Z5962,Z1554,Z1554⟩,⟨(R u109 Z2317 109),(R Z7305 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z193,Z3675,Z193,Z193⟩,⟨Z1006,(R (R Z5117 u78 78) u96 96),Z1006,Z1006⟩,⟨Z1840,Z6742,Z1840,Z1840⟩,⟨(R u113 Z2521 113),Z7406,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z360,Z3984,Z360,Z360⟩,⟨Z1146,(R (R Z5369 u56 56) u120 120),Z1146,Z1146⟩,⟨Z1989,(R Z6917 u16 16),Z1989,Z1989⟩,⟨Z2759,Z7628,Z2759,Z2759⟩⟩,⟨⟨(R Z511 u78 78),(R (R (R Z4575 u56 56) u96 96) u120 120),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1316,Z5700,Z1316,Z1316⟩,⟨Z2175,(R Z7174 u16 16),Z2175,Z2175⟩,(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨⟨Z87,Z3455,Z87,Z87⟩,⟨(R u113 (R u65 Z875 65) 113),Z4950,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u31 (R u23 Z1581 23) 31),(R Z6194 u92 92),(R u31 (R u23 Z1581 23) 31),(R u31 (R u23 Z1581 23) 31)⟩,⟨(R u45 Z2335 45),(R Z7325 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z249,Z3733,Z249,Z249⟩,⟨Z1038,(R Z5166 u78 78),Z1038,Z1038⟩,⟨Z1874,(R Z6777 u16 16),Z1874,Z1874⟩,⟨(R u113 Z2553 113),(R Z7434 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z386,(R Z4142 u78 78),Z386,Z386⟩,⟨(R u31 (R u23 Z1163 23) 31),(R (R Z5495 u56 56) u120 120),(R u31 (R u23 Z1163 23) 31),(R u31 (R u23 Z1163 23) 31)⟩,⟨Z2025,(R Z6937 u30 30),Z2025,Z2025⟩,⟨(R Z2808 u56 56),(R Z7701 u30 30),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z559,Z4704,Z559,Z559⟩,⟨Z1353,Z5742,Z1353,Z1353⟩,⟨(R u43 Z2216 43),Z7196,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨Z141,Z3517,Z141,Z141⟩,⟨Z930,(R Z5012 u96 96),Z930,Z930⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6312 u92 92),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7346 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z286,Z3795,Z286,Z286⟩,⟨(R Z1094 u87 87),(R (R Z5264 u56 56) u120 120),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u45 Z1892 45),Z6812,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2617 113),Z7474,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z402,Z4252,Z402,Z402⟩,⟨(R (R (R Z1249 u87 87) u96 96) u120 120),(R Z5611 u96 96),(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R (R Z1249 u87 87) u96 96) u120 120)⟩,⟨Z2053,Z6980,Z2053,Z2053⟩,⟨Z2963,(R Z7776 u30 30),Z2963,Z2963⟩⟩,⟨⟨(R Z612 u92 92),(R Z4774 u96 96),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1410 u92 92),(R Z5772 u96 96),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2239 107),Z7234,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3328,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z694 u16 16) u30 30),(R Z4867 u96 96),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1498,(R (R Z5834 u56 56) u120 120),Z1498,Z1498⟩,⟨(R u45 Z2299 45),Z7288,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z180,Z3633,Z180,Z180⟩,⟨Z994,(R Z5068 u78 78),Z994,Z994⟩,⟨Z1782,(R Z6586 u30 30),Z1782,Z1782⟩,⟨(R u113 Z2508 113),(R Z7381 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z344,Z3873,Z344,Z344⟩,⟨Z1132,(R Z5317 u96 96),Z1132,Z1132⟩,⟨Z1973,Z6872,Z1973,Z1973⟩,⟨(R u113 Z2713 113),(R Z7569 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z488,Z4520,Z488,Z488⟩,⟨Z1296,(R Z5667 u96 96),Z1296,Z1296⟩,⟨(R Z2099 u120 120),(R Z7066 u16 16),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u43 Z3011 43)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3412,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z824 u78 78) u96 96),(R Z4915 u78 78),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R (R Z1568 u78 78) u96 96),Z5972,(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u109 Z2323 109),(R (R Z7310 u16 16) u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3684,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1016,(R Z5133 u78 78),Z1016,Z1016⟩,⟨Z1851,Z6762,Z1851,Z1851⟩,⟨(R u49 Z2525 49),(R Z7413 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z369,(R Z4012 u96 96),Z369,Z369⟩,⟨(R u23 Z1151 23),(R Z5377 u96 96),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1993,(R Z6921 u16 16),Z1993,Z1993⟩,⟨Z2777,(R Z7646 u92 92),Z2777,Z2777⟩⟩,⟨⟨(R u43 Z521 43),Z4604,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1323,(R Z5709 u96 96),Z1323,Z1323⟩,⟨Z2195,(R (R Z7178 u16 16) u92 92),Z2195,Z2195⟩,(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3462,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z904,Z4985,Z904,Z904⟩,⟨(R u31 Z1585 31),(R Z6233 u16 16),(R u31 Z1585 31),(R u31 Z1585 31)⟩,⟨(R u45 Z2339 45),(R Z7330 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z262,Z3758,Z262,Z262⟩,⟨Z1042,(R (R (R Z5183 u56 56) u78 78) u120 120),Z1042,Z1042⟩,⟨Z1878,(R Z6783 u92 92),Z1878,Z1878⟩,⟨(R u113 Z2557 113),Z7439,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z390,(R Z4168 u78 78),Z390,Z390⟩,⟨(R u23 Z1167 23),Z5587,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2034,Z6959,Z2034,Z2034⟩,⟨(R (R Z2836 u87 87) u120 120),Z7725,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z579,(R (R Z4719 u56 56) u120 120),Z579,Z579⟩,⟨(R Z1357 u92 92),(R (R Z5748 u56 56) u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2225 43),(R Z7205 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3163⟩⟩,⟨⟨⟨Z158,Z3546,Z158,Z158⟩,⟨Z934,(R Z5020 u96 96),Z934,Z934⟩,⟨Z1742,Z6352,Z1742,Z1742⟩,⟨(R Z2456 u64 64),(R Z7351 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z295 u78 78),Z3811,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1099,(R Z5269 u96 96),Z1099,Z1099⟩,⟨(R u109 Z1930 109),(R Z6830 u30 30),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2651 u56 56),(R Z7492 u30 30),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z429,(R Z4432 u96 96),Z429,Z429⟩,⟨Z1254,(R (R Z5628 u56 56) u120 120),Z1254,Z1254⟩,⟨Z2060,(R (R Z6992 u30 30) u92 92),Z2060,Z2060⟩,⟨(R Z2970 u60 60),(R Z7783 u30 30),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z616 u92 92),Z4792,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1415,(R Z5778 u96 96),Z1415,Z1415⟩,⟨(R u43 Z2243 43),(R Z7239 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 (R u124 Z3296 124) 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u45 Z627 45),(R (R Z4845 u56 56) u120 120),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1424,(R (R (R Z5785 u56 56) u96 96) u120 120),Z1424,Z1424⟩,⟨(R u43 Z2251 43),(R Z7250 u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z164,Z3572,Z164,Z164⟩,⟨Z971,Z5035,Z971,Z971⟩,⟨Z1769,(R Z6456 u92 92),Z1769,Z1769⟩,⟨(R u128 Z2475 128),(R (R Z7358 u16 16) u92 92),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z300,Z3823,Z300,Z300⟩,⟨Z1108,(R Z5276 u96 96),Z1108,Z1108⟩,⟨Z1946,(R Z6844 u92 92),Z1946,Z1946⟩,⟨(R u124 Z2663 124),(R Z7512 u92 92),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4476 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1275,(R (R Z5643 u56 56) u120 120),Z1275,Z1275⟩,⟨Z2076,(R Z7006 u30 30),Z2076,Z2076⟩,(R u124 Z2976 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3357,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z752,(R (R Z4885 u56 56) u120 120),Z752,Z752⟩,⟨(R Z1514 u95 95),Z5856,(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨(R u45 Z2310 45),(R (R Z7297 u16 16) u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z186,Z3649,Z186,Z186⟩,⟨Z999,(R Z5082 u78 78),Z999,Z999⟩,⟨(R u107 Z1818 107),(R Z6715 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2513 113),(R Z7392 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3879,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1138,Z5347,Z1138,Z1138⟩,⟨Z1982,Z6904,Z1982,Z1982⟩,⟨(R u113 Z2725 113),Z7586,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z501,Z4550,Z501,Z501⟩,⟨Z1305,Z5682,Z1305,Z1305⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7112,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3433,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z829 u78 78) u96 96),(R (R Z4933 u56 56) u120 120),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R u31 (R u23 Z1574 23) 31),Z6034,(R u31 (R u23 Z1574 23) 31),(R u31 (R u23 Z1574 23) 31)⟩,⟨(R u109 Z2328 109),(R Z7316 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3708,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1025,(R (R Z5149 u78 78) u96 96),Z1025,Z1025⟩,⟨Z1862,(R Z6768 u16 16),Z1862,Z1862⟩,⟨(R u49 Z2530 49),Z7423,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z379 u16 16),Z4072,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u31 (R u23 Z1156 23) 31),Z5432,(R u31 (R u23 Z1156 23) 31),(R u31 (R u23 Z1156 23) 31)⟩,⟨Z2012,(R Z6927 u16 16),Z2012,Z2012⟩,⟨(R Z2782 u120 120),(R Z7656 u30 30),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u107 Z547 107),Z4656,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1340,(R (R Z5721 u56 56) u120 120),Z1340,Z1340⟩,⟨Z2203,(R Z7184 u16 16),Z2203,Z2203⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3491,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z921,(R (R Z4998 u56 56) u120 120),Z921,Z921⟩,⟨(R u31 (R u23 Z1590 23) 31),(R (R Z6257 u16 16) u30 30),(R u31 (R u23 Z1590 23) 31),(R u31 (R u23 Z1590 23) 31)⟩,⟨(R u109 Z2363 109),(R Z7337 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z271,Z3763,Z271,Z271⟩,⟨Z1076,Z5203,Z1076,Z1076⟩,⟨Z1884,Z6794,Z1884,Z1884⟩,⟨(R u49 Z2588 49),(R Z7447 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z395,(R Z4188 u78 78),Z395,Z395⟩,⟨(R u23 Z1204 23),(R (R Z5594 u56 56) u120 120),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2044,Z6967,Z2044,Z2044⟩,⟨(R u113 Z2928 113),(R (R Z7736 u30 30) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z591 u16 16),Z4750,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u31 Z1365 31),(R (R (R Z5757 u56 56) u96 96) u120 120),(R u31 Z1365 31),(R u31 Z1365 31)⟩,⟨(R u107 Z2230 107),(R Z7218 u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3318,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u109 Z659 109),Z4858,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1435 u60 60),(R (R Z5807 u56 56) u120 120),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u107 Z2272 107),(R Z7259 u30 30),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z172,Z3613,Z172,Z172⟩,⟨Z986,Z5050,Z986,Z986⟩,⟨Z1774,(R Z6494 u92 92),Z1774,Z1774⟩,⟨Z2483,(R (R Z7364 u16 16) u30 30),Z2483,Z2483⟩⟩,⟨⟨(R u23 Z320 23),Z3847,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1123,Z5293,Z1123,Z1123⟩,⟨Z1955,(R Z6851 u30 30),Z1955,Z1955⟩,⟨(R u124 Z2674 124),(R Z7527 u92 92),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z469,Z4496,Z469,Z469⟩,⟨Z1281,(R Z5653 u96 96),Z1281,Z1281⟩,⟨Z2082,(R Z7054 u16 16),Z2082,Z2082⟩,(R u124 Z2986 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3375,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z774 u95 95),(R (R Z4899 u56 56) u120 120),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R Z1518 u95 95),(R (R Z5865 u56 56) u120 120),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u109 Z2314 109),(R Z7302 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z190,Z3658,Z190,Z190⟩,⟨Z1003,(R Z5091 u78 78),Z1003,Z1003⟩,⟨(R u107 Z1830 107),Z6727,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2517 113),(R Z7401 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z356,Z3976,Z356,Z356⟩,⟨Z1143,(R (R Z5359 u56 56) u120 120),Z1143,Z1143⟩,⟨Z1986,(R Z6908 u30 30),Z1986,Z1986⟩,⟨Z2754,(R Z7601 u30 30),Z2754,Z2754⟩⟩,⟨⟨(R Z508 u78 78),(R Z4566 u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1310,Z5692,Z1310,Z1310⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7141 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u107 Z3042 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3451,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4943,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u31 Z1578 31),Z6160,(R u31 Z1578 31),(R u31 Z1578 31)⟩,⟨(R u45 Z2332 45),(R Z7321 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3716,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1034,(R (R (R (R Z5153 u56 56) u78 78) u96 96) u120 120),Z1034,Z1034⟩,⟨Z1869,(R Z6773 u16 16),Z1869,Z1869⟩,⟨(R u113 Z2550 113),Z7429,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z383,Z4104,Z383,Z383⟩,⟨(R u23 Z1160 23),(R (R Z5460 u56 56) u120 120),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2021,Z6934,Z2021,Z2021⟩,⟨Z2787,(R Z7690 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4680 u56 56) u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1350,(R (R Z5734 u56 56) u120 120),Z1350,Z1350⟩,⟨(R u43 Z2212 43),Z7191,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3498,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z926,(R (R Z5008 u56 56) u120 120),Z926,Z926⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6306,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7341 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z277,Z3773,Z277,Z277⟩,⟨(R Z1090 u87 87),(R Z5248 u96 96),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1888,Z6801,Z1888,Z1888⟩,⟨(R u113 Z2605 113),(R Z7455 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z399,Z4228,Z399,Z399⟩,⟨(R Z1227 u56 56),Z5607,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2049,(R Z6973 u30 30),Z2049,Z2049⟩,⟨Z2946,(R Z7752 u92 92),Z2946,Z2946⟩⟩,⟨⟨Z602,(R (R (R Z4764 u56 56) u78 78) u120 120),Z602,Z602⟩,⟨(R (R Z1407 u92 92) u95 95),(R Z5768 u96 96),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨(R u107 Z2235 107),Z7227,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3325,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z665 u78 78),(R Z4863 u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u31 Z1477 31),(R (R Z5824 u56 56) u120 120),(R u31 Z1477 31),(R u31 Z1477 31)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7275,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩⟩,⟨⟨Z176,Z3619,Z176,Z176⟩,⟨Z991,(R Z5065 u78 78),Z991,Z991⟩,⟨Z1779,(R Z6552 u92 92),Z1779,Z1779⟩,⟨(R u49 Z2505 49),(R Z7377 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z333,Z3861,Z333,Z333⟩,⟨Z1129,(R (R Z5308 u56 56) u120 120),Z1129,Z1129⟩,⟨Z1965,Z6869,Z1965,Z1965⟩,⟨(R u49 Z2688 49),Z7552,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z478,(R (R Z4500 u56 56) u120 120),Z478,Z478⟩,⟨Z1287,Z5662,Z1287,Z1287⟩,⟨Z2090,(R (R Z7059 u16 16) u30 30),Z2090,Z2090⟩,Z2991⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3395,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z810,(R Z4908 u78 78),Z810,Z810⟩,⟨Z1563,(R Z5965 u16 16),Z1563,Z1563⟩,⟨(R u109 Z2318 109),(R Z7307 u16 16),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z194,Z3677,Z194,Z194⟩,⟨Z1007,(R (R (R Z5123 u56 56) u78 78) u120 120),Z1007,Z1007⟩,⟨Z1841,(R Z6748 u16 16),Z1841,Z1841⟩,⟨Z2522,Z7409,Z2522,Z2522⟩⟩,⟨⟨Z363,Z4000,Z363,Z363⟩,⟨Z1147,(R Z5373 u96 96),Z1147,Z1147⟩,⟨Z1990,(R Z6918 u16 16),Z1990,Z1990⟩,⟨Z2768,(R Z7633 u92 92),Z2768,Z2768⟩⟩,⟨⟨Z512,(R (R (R Z4576 u56 56) u96 96) u120 120),Z512,Z512⟩,⟨Z1317,Z5701,Z1317,Z1317⟩,⟨Z2176,(R Z7175 u16 16),Z2176,Z2176⟩,(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3456,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4955,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u31 Z1582 31),Z6210,(R u31 Z1582 31),(R u31 Z1582 31)⟩,⟨(R u45 Z2336 45),(R Z7326 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z251,Z3735,Z251,Z251⟩,⟨(R Z1039 u92 92),(R (R (R Z5168 u56 56) u78 78) u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1875,Z6779,Z1875,Z1875⟩,⟨(R u113 Z2554 113),(R Z7435 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z387,(R Z4144 u78 78),Z387,Z387⟩,⟨(R u23 Z1164 23),(R (R Z5499 u56 56) u120 120),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2026,Z6940,Z2026,Z2026⟩,⟨Z2827,(R Z7703 u30 30),Z2827,Z2827⟩⟩,⟨⟨Z565,Z4708,Z565,Z565⟩,⟨(R Z1354 u92 92),(R (R Z5743 u56 56) u120 120),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2222 43),Z7198,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨Z146,Z3521,Z146,Z146⟩,⟨Z931,(R Z5015 u96 96),Z931,Z931⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6332,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7347 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z289,Z3799,Z289,Z289⟩,⟨Z1095,Z5266,Z1095,Z1095⟩,⟨(R u109 Z1918 109),(R Z6819 u92 92),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2628,Z7475,Z2628,Z2628⟩⟩,⟨⟨Z405,(R (R Z4298 u56 56) u120 120),Z405,Z405⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),(R Z5612 u96 96),(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,⟨Z2054,(R Z6982 u92 92),Z2054,Z2054⟩,⟨Z2964,(R Z7777 u30 30),Z2964,Z2964⟩⟩,⟨⟨Z613,Z4779,Z613,Z613⟩,⟨(R (R Z1411 u92 92) u95 95),(R Z5774 u96 96),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨(R u107 Z2240 107),Z7235,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3339,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z695 u16 16) u30 30),Z4868,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1499,(R (R Z5839 u56 56) u120 120),Z1499,Z1499⟩,⟨(R u45 Z2300 45),(R Z7293 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z181,Z3635,Z181,Z181⟩,⟨Z995,(R (R (R Z5069 u56 56) u78 78) u120 120),Z995,Z995⟩,⟨Z1784,(R Z6588 u30 30),Z1784,Z1784⟩,⟨(R u113 Z2509 113),(R Z7383 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3874,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1133,(R (R Z5323 u56 56) u120 120),Z1133,Z1133⟩,⟨Z1975,(R Z6885 u16 16),Z1975,Z1975⟩,⟨(R u113 Z2714 113),Z7574,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z489,Z4524,Z489,Z489⟩,⟨Z1299,(R (R (R Z5668 u56 56) u96 96) u120 120),Z1299,Z1299⟩,⟨(R Z2100 u120 120),Z7071,(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u43 Z3015 43)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3417,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z825 u78 78),(R (R (R Z4917 u56 56) u78 78) u120 120),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R Z1569 u78 78) u96 96),Z5984,(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u109 Z2324 109),(R (R Z7311 u16 16) u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3688,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1018,(R (R (R Z5134 u56 56) u78 78) u120 120),Z1018,Z1018⟩,⟨Z1853,(R Z6764 u16 16),Z1853,Z1853⟩,⟨(R u49 Z2526 49),(R Z7414 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z372,Z4044,Z372,Z372⟩,⟨(R u23 Z1152 23),(R (R (R Z5378 u56 56) u96 96) u120 120),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1994,(R (R Z6922 u16 16) u92 92),Z1994,Z1994⟩,⟨Z2778,(R Z7647 u92 92),Z2778,Z2778⟩⟩,⟨⟨(R u43 Z522 43),Z4632,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1327,(R Z5711 u96 96),Z1327,Z1327⟩,⟨Z2198,(R (R Z7179 u16 16) u30 30),Z2198,Z2198⟩,(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3463,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z905,(R (R Z4987 u56 56) u120 120),Z905,Z905⟩,⟨(R u31 (R u23 Z1586 23) 31),(R Z6235 u16 16),(R u31 (R u23 Z1586 23) 31),(R u31 (R u23 Z1586 23) 31)⟩,⟨(R u109 Z2356 109),(R Z7332 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z263,Z3759,Z263,Z263⟩,⟨(R u23 Z1044 23),(R Z5186 u78 78),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1879,(R Z6784 u30 30),Z1879,Z1879⟩,⟨(R u113 Z2558 113),Z7440,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z391,(R Z4172 u78 78),Z391,Z391⟩,⟨(R u31 (R u23 Z1168 23) 31),(R Z5588 u96 96),(R u31 (R u23 Z1168 23) 31),(R u31 (R u23 Z1168 23) 31)⟩,⟨Z2035,Z6960,Z2035,Z2035⟩,⟨(R (R Z2837 u87 87) u120 120),Z7728,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4720 u56 56) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1359 u92 92),(R (R Z5749 u56 56) u120 120),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2226 107),(R Z7206 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨⟨Z159,Z3547,Z159,Z159⟩,⟨Z936,Z5021,Z936,Z936⟩,⟨Z1754,Z6356,Z1754,Z1754⟩,⟨(R Z2457 u16 16),(R (R (R Z7353 u16 16) u30 30) u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z296,Z3813,Z296,Z296⟩,⟨Z1101,(R Z5271 u96 96),Z1101,Z1101⟩,⟨(R u109 Z1931 109),Z6833,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2652 u60 60),(R Z7502 u92 92),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4452,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1255,Z5631,Z1255,Z1255⟩,⟨Z2062,(R Z6997 u92 92),Z2062,Z2062⟩,⟨Z2971,(R Z7787 u30 30),Z2971,Z2971⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4795 u56 56) u120 120),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1416,(R (R (R Z5779 u56 56) u96 96) u120 120),Z1416,Z1416⟩,⟨(R u43 Z2244 43),Z7241,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u128 Z3239 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u128 (R u124 Z3302 124) 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u45 Z628 45),Z4848,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1425,(R Z5788 u96 96),Z1425,Z1425⟩,⟨(R u107 Z2269 107),(R Z7251 u92 92),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z165,Z3581,Z165,Z165⟩,⟨(R Z983 u87 87),Z5042,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1770,(R Z6458 u30 30),Z1770,Z1770⟩,⟨(R u128 Z2477 128),(R (R Z7359 u16 16) u92 92),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R u23 Z308 23),Z3830,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1111,(R (R Z5281 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1949,(R Z6846 u92 92),Z1949,Z1949⟩,⟨(R u124 Z2668 124),Z7520,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z455,Z4480,Z455,Z455⟩,⟨Z1276,Z5646,Z1276,Z1276⟩,⟨Z2077,Z7023,Z2077,Z2077⟩,Z2979⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3359,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z755,(R (R Z4890 u56 56) u120 120),Z755,Z755⟩,⟨(R Z1515 u95 95),(R (R Z5858 u56 56) u120 120),(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨(R u45 Z2311 45),(R (R Z7298 u16 16) u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z187,Z3653,Z187,Z187⟩,⟨Z1000,(R Z5083 u78 78),Z1000,Z1000⟩,⟨(R u107 Z1819 107),Z6719,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2514 113),(R Z7393 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3880,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1139,(R (R Z5348 u56 56) u120 120),Z1139,Z1139⟩,⟨Z1983,Z6905,Z1983,Z1983⟩,⟨(R u113 Z2726 113),(R Z7591 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z505,(R Z4556 u96 96),Z505,Z505⟩,⟨Z1306,(R (R Z5683 u56 56) u120 120),Z1306,Z1306⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7126,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3434,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4939,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u31 Z1575 31),(R Z6108 u16 16),(R u31 Z1575 31),(R u31 Z1575 31)⟩,⟨Z2329,(R Z7317 u16 16),Z2329,Z2329⟩⟩,⟨⟨(R u65 Z232 65),Z3710,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1027,(R (R Z5150 u78 78) u96 96),Z1027,Z1027⟩,⟨Z1863,(R (R Z6769 u16 16) u92 92),Z1863,Z1863⟩,⟨(R u49 Z2531 49),(R Z7424 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z380,Z4076,Z380,Z380⟩,⟨(R u31 (R u23 Z1157 23) 31),(R Z5433 u96 96),(R u31 (R u23 Z1157 23) 31),(R u31 (R u23 Z1157 23) 31)⟩,⟨Z2017,(R Z6928 u16 16),Z2017,Z2017⟩,⟨(R Z2784 u120 120),Z7673,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u107 Z548 107),Z4668,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1341,Z5724,Z1341,Z1341⟩,⟨Z2204,(R Z7186 u16 16),Z2204,Z2204⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3493,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z922,Z5000,Z922,Z922⟩,⟨(R u31 Z1591 31),(R Z6278 u16 16),(R u31 Z1591 31),(R u31 Z1591 31)⟩,⟨(R Z2381 u78 78),(R Z7338 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z272,Z3764,Z272,Z272⟩,⟨Z1077,(R (R Z5218 u56 56) u120 120),Z1077,Z1077⟩,⟨Z1885,(R Z6796 u92 92),Z1885,Z1885⟩,⟨(R u113 Z2602 113),(R Z7448 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z396,Z4206,Z396,Z396⟩,⟨(R u23 Z1206 23),Z5596,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2046,Z6969,Z2046,Z2046⟩,⟨(R u113 Z2934 113),(R (R Z7737 u30 30) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z592,(R Z4751 u78 78),Z592,Z592⟩,⟨(R u31 Z1367 31),(R Z5760 u96 96),(R u31 Z1367 31),(R u31 Z1367 31)⟩,⟨(R u107 Z2232 107),Z7223,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u128 Z3188 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u109 Z660 109),(R Z4859 u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1437 u60 60),Z5810,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u107 Z2273 107),(R Z7260 u30 30),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z173,Z3615,Z173,Z173⟩,⟨(R Z988 u87 87),(R (R Z5053 u56 56) u120 120),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1775,(R Z6496 u92 92),Z1775,Z1775⟩,⟨(R u49 Z2490 49),(R (R Z7365 u16 16) u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z328,Z3848,Z328,Z328⟩,⟨Z1124,(R (R Z5294 u56 56) u120 120),Z1124,Z1124⟩,⟨Z1956,(R Z6852 u30 30),Z1956,Z1956⟩,⟨(R Z2677 u120 120),(R Z7529 u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z471,(R (R Z4497 u56 56) u120 120),Z471,Z471⟩,⟨Z1283,Z5657,Z1283,Z1283⟩,⟨Z2084,(R Z7055 u16 16),Z2084,Z2084⟩,(R u124 Z2987 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3378,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z775 u95 95),(R (R Z4900 u56 56) u120 120),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1550,(R (R Z5871 u56 56) u120 120),Z1550,Z1550⟩,⟨(R u109 Z2315 109),(R Z7303 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z191,Z3660,Z191,Z191⟩,⟨Z1004,(R (R (R Z5098 u56 56) u78 78) u120 120),Z1004,Z1004⟩,⟨Z1833,(R Z6732 u16 16),Z1833,Z1833⟩,⟨(R u113 Z2518 113),(R Z7402 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z357,(R Z3979 u78 78),Z357,Z357⟩,⟨Z1144,Z5362,Z1144,Z1144⟩,⟨Z1987,Z6913,Z1987,Z1987⟩,⟨(R Z2756 u56 56),Z7619,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z509,(R Z4568 u96 96),Z509,Z509⟩,⟨Z1311,(R (R Z5694 u56 56) u120 120),Z1311,Z1311⟩,⟨Z2155,Z7160,Z2155,Z2155⟩,(R u107 Z3044 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3452,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4945,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u31 Z1579 31),(R Z6170 u16 16),(R u31 Z1579 31),(R u31 Z1579 31)⟩,⟨(R u45 Z2333 45),(R (R Z7322 u16 16) u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z244,Z3718,Z244,Z244⟩,⟨(R Z1036 u92 92),(R (R Z5155 u78 78) u96 96),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1870,(R Z6774 u16 16),Z1870,Z1870⟩,⟨(R u113 Z2551 113),Z7430,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z384,(R (R Z4108 u56 56) u120 120),Z384,Z384⟩,⟨(R u23 Z1161 23),(R (R (R Z5469 u56 56) u96 96) u120 120),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2022,Z6935,Z2022,Z2022⟩,⟨(R u23 Z2806 23),(R Z7693 u92 92),(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩,⟨⟨(R u107 Z557 107),Z4692,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1351,Z5738,Z1351,Z1351⟩,⟨(R u43 Z2213 43),(R Z7192 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3500,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z928,Z5010,Z928,Z928⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6308,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7343 u16 16) u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z283,Z3793,Z283,Z283⟩,⟨(R Z1091 u87 87),(R (R Z5254 u56 56) u120 120),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1889,Z6806,Z1889,Z1889⟩,⟨(R u113 Z2613 113),(R Z7457 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z400,(R (R Z4238 u56 56) u120 120),Z400,Z400⟩,⟨Z1239,(R Z5608 u96 96),Z1239,Z1239⟩,⟨Z2050,Z6976,Z2050,Z2050⟩,⟨Z2952,(R Z7757 u92 92),Z2952,Z2952⟩⟩,⟨⟨Z606,(R Z4767 u78 78),Z606,Z606⟩,⟨(R (R Z1408 u92 92) u95 95),(R Z5769 u96 96),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R u107 Z2237 107),(R Z7228 u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3326,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z692 u16 16) u30 30),(R (R (R Z4864 u56 56) u96 96) u120 120),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1491 u30 30),(R (R Z5828 u56 56) u120 120),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2277 107),Z7276,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z178,Z3620,Z178,Z178⟩,⟨Z992,(R Z5066 u78 78),Z992,Z992⟩,⟨Z1780,(R Z6562 u92 92),Z1780,Z1780⟩,⟨(R u113 Z2506 113),(R Z7378 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z335,Z3866,Z335,Z335⟩,⟨Z1130,(R (R Z5309 u56 56) u120 120),Z1130,Z1130⟩,⟨Z1968,Z6870,Z1968,Z1968⟩,⟨(R u113 Z2708 113),Z7567,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z483,(R Z4514 u96 96),Z483,Z483⟩,⟨Z1292,(R Z5664 u96 96),Z1292,Z1292⟩,⟨Z2093,(R Z7061 u16 16),Z2093,Z2093⟩,Z2997⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3399,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z812,(R Z4909 u78 78),Z812,Z812⟩,⟨(R (R Z1566 u78 78) u96 96),(R Z5966 u16 16),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u109 Z2319 109),(R Z7308 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3680,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1008,(R Z5127 u78 78),Z1008,Z1008⟩,⟨Z1849,(R Z6754 u92 92),Z1849,Z1849⟩,⟨(R u49 Z2523 49),Z7411,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z365,Z4004,Z365,Z365⟩,⟨(R u23 Z1149 23),(R Z5374 u96 96),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1991,(R Z6919 u16 16),Z1991,Z1991⟩,⟨Z2769,Z7639,Z2769,Z2769⟩⟩,⟨⟨(R u43 Z516 43),(R Z4586 u96 96),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1321,(R (R Z5703 u56 56) u120 120),Z1321,Z1321⟩,⟨Z2177,(R Z7176 u16 16),Z2177,Z2177⟩,(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3458,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z883,(R Z4981 u96 96),Z883,Z883⟩,⟨(R u31 (R u23 Z1583 23) 31),Z6218,(R u31 (R u23 Z1583 23) 31),(R u31 (R u23 Z1583 23) 31)⟩,⟨(R u45 Z2337 45),(R Z7327 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z258,Z3741,Z258,Z258⟩,⟨(R Z1040 u92 92),(R (R (R Z5174 u56 56) u78 78) u120 120),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1876,Z6781,Z1876,Z1876⟩,⟨(R u113 Z2555 113),Z7437,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z388,(R Z4164 u78 78),Z388,Z388⟩,⟨(R u31 (R u23 Z1165 23) 31),(R (R Z5504 u56 56) u120 120),(R u31 (R u23 Z1165 23) 31),(R u31 (R u23 Z1165 23) 31)⟩,⟨Z2028,Z6942,Z2028,Z2028⟩,⟨Z2830,Z7716,Z2830,Z2830⟩⟩,⟨⟨Z568,(R (R Z4717 u56 56) u120 120),Z568,Z568⟩,⟨(R Z1355 u92 92),Z5745,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2223 43),Z7200,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨Z150,Z3524,Z150,Z150⟩,⟨Z932,(R Z5016 u96 96),Z932,Z932⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6342,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7348 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z292,Z3800,Z292,Z292⟩,⟨Z1096,Z5267,Z1096,Z1096⟩,⟨(R u109 Z1924 109),Z6823,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2649 u56 56) u60 60),Z7477,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z406,(R (R Z4300 u56 56) u120 120),Z406,Z406⟩,⟨(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R (R Z5613 u56 56) u96 96) u120 120),(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R (R Z1252 u87 87) u96 96) u120 120)⟩,⟨Z2056,Z6988,Z2056,Z2056⟩,⟨Z2965,(R Z7778 u30 30),Z2965,Z2965⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4780 u56 56) u120 120),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1412 u95 95),(R (R (R Z5775 u56 56) u96 96) u120 120),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u107 Z2241 107),Z7236,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3209⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3351,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R Z4872 u56 56) u120 120),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1500,(R (R Z5843 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u45 Z2301 45),(R Z7294 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z182,Z3637,Z182,Z182⟩,⟨Z996,(R Z5071 u78 78),Z996,Z996⟩,⟨(R u43 Z1789 43),Z6638,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2510 113),(R Z7386 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z348,Z3875,Z348,Z348⟩,⟨Z1134,Z5326,Z1134,Z1134⟩,⟨Z1976,Z6889,Z1976,Z1976⟩,⟨(R u113 Z2718 113),Z7576,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z495,Z4528,Z495,Z495⟩,⟨Z1301,(R Z5670 u96 96),Z1301,Z1301⟩,⟨(R Z2101 u120 120),(R Z7086 u30 30),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u43 Z3018 43)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3418,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z826 u78 78) u96 96),Z4921,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R Z1570 u78 78),(R Z5992 u92 92),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u109 Z2325 109),(R Z7313 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3690,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1019,(R (R Z5138 u78 78) u96 96),Z1019,Z1019⟩,⟨Z1856,(R Z6765 u16 16),Z1856,Z1856⟩,⟨(R u49 Z2527 49),Z7417,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z375 u16 16),Z4048,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u31 (R u23 Z1153 23) 31),(R Z5381 u96 96),(R u31 (R u23 Z1153 23) 31),(R u31 (R u23 Z1153 23) 31)⟩,⟨Z1995,(R (R Z6923 u16 16) u30 30),Z1995,Z1995⟩,⟨Z2779,(R Z7648 u92 92),Z2779,Z2779⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4636 u56 56) u120 120),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1333 u30 30),(R (R (R Z5713 u56 56) u96 96) u120 120),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2200,(R Z7181 u16 16),Z2200,Z2200⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3467,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z906,Z4991,Z906,Z906⟩,⟨(R u31 (R u23 Z1587 23) 31),(R Z6236 u16 16),(R u31 (R u23 Z1587 23) 31),(R u31 (R u23 Z1587 23) 31)⟩,⟨(R u109 Z2357 109),(R (R Z7333 u16 16) u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z267,Z3760,Z267,Z267⟩,⟨(R u23 Z1045 23),(R (R (R Z5188 u56 56) u78 78) u120 120),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1880,Z6787,Z1880,Z1880⟩,⟨Z2575,Z7441,Z2575,Z2575⟩⟩,⟨⟨Z392,(R (R (R Z4174 u56 56) u78 78) u120 120),Z392,Z392⟩,⟨Z1201,Z5589,Z1201,Z1201⟩,⟨Z2038,(R Z6961 u92 92),Z2038,Z2038⟩,⟨(R (R Z2838 u87 87) u120 120),Z7730,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R Z587 u16 16),Z4732,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1360,(R Z5753 u96 96),Z1360,Z1360⟩,⟨(R u107 Z2227 107),Z7215,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨⟨Z161,Z3553,Z161,Z161⟩,⟨(R u23 Z941 23),(R (R Z5025 u56 56) u120 120),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1755,(R Z6364 u92 92),Z1755,Z1755⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7355 u16 16) u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z297 u78 78),Z3816,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1102,(R Z5272 u96 96),Z1102,Z1102⟩,⟨(R u109 Z1936 109),Z6837,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z7503 u30 30),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z437 65),Z4466,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1257,Z5632,Z1257,Z1257⟩,⟨Z2064,(R Z6999 u92 92),Z2064,Z2064⟩,⟨(R Z2972 u60 60),(R Z7791 u30 30),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z618,(R Z4828 u96 96),Z618,Z618⟩,⟨Z1418,(R Z5781 u96 96),Z1418,Z1418⟩,⟨(R u43 Z2246 43),Z7244,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u128 Z3242 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30425 ok30425)
