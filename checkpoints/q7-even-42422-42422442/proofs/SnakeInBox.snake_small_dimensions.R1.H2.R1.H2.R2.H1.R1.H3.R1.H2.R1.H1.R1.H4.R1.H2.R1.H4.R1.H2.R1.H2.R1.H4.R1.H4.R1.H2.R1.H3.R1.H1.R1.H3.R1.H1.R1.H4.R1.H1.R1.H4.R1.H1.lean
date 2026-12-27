import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s37252 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326223) (lf 1062957274937262148) (lf 57349)) (node (lf 8191210140627843104910) (lf 711647907975233552) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114341567) (lf 116560312827956) (lf 17114341567) (lf 17114341567)) (node (lf 1990885) (lf 1098981672299167752) (lf 1990885) (lf 1990885))) (node (node (lf 79791760605869319544422404) (lf 3440975) (lf 8560226089090658467876) (lf 79791760605869319544422404)) (node (lf 57727649128457) (lf 6198817661073102192664) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535120437257) (lf 9371954909019137376334) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789388489) (lf 7674638245168773726220) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9346855575561) (lf 734173610343907344) (lf 8707664940288851722288) (lf 9346855575561)) (node (lf 1071961176731336846) (lf 864783491727163420) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1080978823360086160) (lf 950363985986175012) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 13577312605488242360368) (lf 882793497827508244) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 117110136283269) (lf 1144006675268616232) (lf 129754720993336) (lf 117110136283269)) (node (lf 9002857884217955877012) (lf 109961766567966) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761939) (lf 720652915320127496) (lf 761939) (lf 761939)) (node (lf 135256306548920) (lf 936838893184614436) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 1597587) (lf 3522845) (lf 6789149506826970382372) (lf 1597587)) (node (lf 1008911880453079184) (lf 9371657637358869921808) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691421881) (lf 7600959383852160712768) (lf 106115691421881) (lf 106115691421881)) (node (lf 7852597349) (lf 6567707499954620760076) (lf 7852597349) (lf 7852597349))) (node (node (lf 110512261243017) (lf 3408225) (lf 96768163708966) (lf 110512261243017)) (node (lf 128104447385737) (lf 8855193843688383250456) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262138234951729288) (lf 1004403881100640264) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726059) (lf 855787292689154060) (lf 15906726059) (lf 15906726059))) (node (node (lf 88520417992845) (lf 864774695634100248) (lf 1062952877964492848) (lf 88520417992845)) (node (lf 16174686377) (lf 1008911876090232860) (lf 16174686377) (lf 16174686377)) (node (lf 121510330671253) (lf 14966636582) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367650955440) (lf 846770198366470164) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 711652314142883974) (lf 927847087293972544) (lf 1071984267280367720) (lf 711652314142883974)) (node (lf 3825639449) (lf 9371900839435329765406) (lf 3825639449) (lf 3825639449)) (node (lf 1827019) (lf 8707529810309797806088) (lf 1827019) (lf 1827019)) (node (lf 2056427) (lf 801734202898137130) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10000375941) (lf 3309867) (lf 93469494558756) (lf 10000375941)) (node (lf 125905424130181) (lf 7379562399781945344016) (lf 125905424130181) (lf 125905424130181)) (node (lf 1597507) (lf 8265096213702441074752) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 1062937482385784844) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476885643) (lf 3244399) (lf 127554489745446) (lf 11476885643)) (node (lf 7315267627) (lf 8855301930079440338968) (lf 7315267627) (lf 7315267627)) (node (lf 131405666967695) (lf 1098994316951322636) (lf 131405666967695) (lf 131405666967695)) (node (lf 138554573168868) (lf 8707529813608332689422) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 114909770817673) (lf 286748) (lf 846777896961245234) (lf 114909770817673)) (node (lf 31339638579221) (lf 1008922871206674460) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777875) (lf 1062965522482430002) (lf 1777875) (lf 1777875)) (node (lf 13724936101521842143284) (lf 8707664924895688933396) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 101715631349897) (lf 15033983072) (lf 127557308317776) (lf 101715631349897)) (node (lf 12953526425) (lf 7822284270745919422504) (lf 12953526425) (lf 12953526425)) (node (lf 8389369885) (lf 6493992579054663139336) (lf 8389369885) (lf 8389369885)) (node (lf 1139548161054572732) (lf 1071953479075741744) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 13355786375) (lf 3506497) (lf 8560118002699601379364) (lf 13355786375)) (node (lf 22542605918217) (lf 8855446040869469945872) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026930679425286276) (lf 9371954905720602493000) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 6789149493632830849036) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961593097067841052678) (lf 3375485) (lf 936852087995236394) (lf 9961593097067841052678)) (node (lf 12819243151) (lf 8855446045267516456984) (lf 12819243151) (lf 12819243151)) (node (lf 62127843385361) (lf 14161182740) (lf 62127843385361) (lf 62127843385361)) (node (lf 17114718439) (lf 846773496498749454) (lf 17114718439) (lf 17114718439))) (node (node (lf 1220629) (lf 864780749256523806) (lf 882808893406216248) (lf 1220629)) (node (lf 134702322573477) (lf 7084360459103108497438) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288981) (lf 129756533588076) (lf 6510288981) (lf 6510288981)) (node (lf 9298262528114529304756) (lf 9002947938064399990804) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1269907) (lf 1135039060579942512) (lf 1269907) (lf 1269907)) (node (lf 1126004373065187482) (lf 9371954888128416448552) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1585320401457348696) (lf 846773496096096264) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3219847) (lf 936849888300892216) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 3457297) (lf 1062963872007028816) (lf 1138821)) (node (lf 106113677910169) (lf 9663905808) (lf 106113677910169) (lf 106113677910169)) (node (lf 1564831) (lf 139650057355316) (lf 1564831) (lf 1564831)) (node (lf 1990887) (lf 129751499767816) (lf 1990887) (lf 1990887))) (node (node (lf 92918464454791) (lf 3342673) (lf 127554355527716) (lf 92918464454791)) (node (lf 92919941079177) (lf 86871619387416) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147973) (lf 9298240000213807661152) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145161) (lf 6789203536828359393292) (lf 16175145161) (lf 16175145161))) (node (node (lf 44531361898505) (lf 864780748316999696) (lf 846777896827027504) (lf 44531361898505)) (node (lf 3288670225) (lf 1008898681950502940) (lf 3288670225) (lf 3288670225)) (node (lf 696403) (lf 1062972118612672548) (lf 696403) (lf 696403)) (node (lf 132507192107185) (lf 10738630676) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7822230218758660702340) (lf 954870335466537012) (lf 1062953978281427006) (lf 7822230218758660702340)) (node (lf 4228325415) (lf 9298059819944828796958) (lf 4228325415) (lf 4228325415)) (node (lf 680011) (lf 6567671468958578475016) (lf 680011) (lf 680011)) (node (lf 2056315) (lf 765703206855852070) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1409359877) (lf 3473695) (lf 8560036937906308562980) (lf 1409359877)) (node (lf 319523) (lf 8264898028930557345808) (lf 319523) (lf 319523)) (node (lf 106115691389089) (lf 9298059838636526469184) (lf 106115691389089) (lf 106115691389089)) (node (lf 7315693637) (lf 9002677717688710758412) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379454317793297612932) (lf 3514795) (lf 101166210285606) (lf 7379454317793297612932)) (node (lf 128105521160329) (lf 7379508360984463310872) (lf 128105521160329) (lf 128105521160329)) (node (lf 15772278987) (lf 14966390792) (lf 15772278987) (lf 15772278987)) (node (lf 15772246187) (lf 1062952875548573708) (lf 15772246187) (lf 15772246187))) (node (node (lf 97316511015049) (lf 1008913529116033048) (lf 8560226095687728234544) (lf 97316511015049)) (node (lf 106114751733905) (lf 13422362652) (lf 106114751733905) (lf 106114751733905)) (node (lf 8117540287063797563540) (lf 14161362986) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846332147) (lf 6567833605142233874452) (lf 16846332147) (lf 16846332147))) (node (node (lf 10330573011789929414664) (lf 1008913531800387648) (lf 1099008064067895404) (lf 10330573011789929414664)) (node (lf 35737953542185) (lf 9298239963929923944478) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056403) (lf 765699906710355976) (lf 2056403) (lf 2056403)) (node (lf 1711436586065756252) (lf 936842191719497770) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 13221666949) (lf 3309873) (lf 8560081973902582349860) (lf 13221666949)) (node (lf 1026913085091496068) (lf 8265006115321614434320) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1630403) (lf 8855446067257749012544) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 6272631652368769122316) (lf 1892455) (lf 1892455))) (node (node (lf 1140957195) (lf 3457393) (lf 846773498377797674) (lf 1140957195)) (node (lf 3288637453) (lf 8855337958876459368472) (lf 3288637453) (lf 3288637453)) (node (lf 8781650092566125297806) (lf 1004392886386851854) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438291535) (lf 765699907113009166) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7674566190327676371080) (lf 116559171977244) (lf 101167015591986) (lf 7674566190327676371080)) (node (lf 64324987412501) (lf 1135030259721961500) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777815) (lf 116011094704184) (lf 1777815) (lf 1777815)) (node (lf 139104664576213) (lf 8707691946493453205524) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7969822190145161576596) (lf 17046986878) (lf 134154378182736) (lf 7969822190145161576596)) (node (lf 12819341483) (lf 9371810772940340330536) (lf 12819341483) (lf 12819341483)) (node (lf 138553499295956) (lf 8560027915313891016712) (lf 138553499295956) (lf 138553499295956)) (node (lf 2089087) (lf 103366039699506) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208417415) (lf 3195205) (lf 855787294299766820) (lf 11208417415)) (node (lf 57727649128487) (lf 9372026932528314974224) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302198343) (lf 139651802185806) (lf 5302198343) (lf 5302198343)) (node (lf 13282160193960349040712) (lf 6567806579146423091212) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 87420906365063) (lf 3506557) (lf 1098981674580869162) (lf 87420906365063)) (node (lf 11476983951) (lf 9372026936926361485336) (lf 11476983951) (lf 11476983951)) (node (lf 123709085573321) (lf 14161510560) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946281) (lf 882808890587643918) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46731190542357) (lf 1080950779503992862) (lf 1071960077756121144) (lf 46731190542357)) (node (lf 134702859493557) (lf 8264952079822667284510) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510288921) (lf 1728700) (lf 6510288921) (lf 6510288921)) (node (lf 2089207) (lf 8781713109969049321492) (lf 2089207) (lf 2089207))) (node (node (lf 1279072873654468628) (lf 1144052856904466556) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12953559221) (lf 7379562419573154644020) (lf 12953559221) (lf 12953559221)) (node (lf 123709622460577) (lf 96766150443016) (lf 123709622460577) (lf 123709622460577)) (node (lf 3547567) (lf 12349341752) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3375385) (lf 15570567272) (lf 1138823)) (node (lf 123708011454623) (lf 1134986279256293392) (lf 123708011454623) (lf 123708011454623)) (node (lf 1581121) (lf 9371900851529957670964) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 6493893502061884063756) (lf 1925315) (lf 1925315))) (node (node (lf 92918464454789) (lf 3539285) (lf 134151425392676) (lf 92918464454789)) (node (lf 128104984289447) (lf 9297870665461944008728) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455598217) (lf 950340894362599432) (lf 114912455598217) (lf 114912455598217)) (node (lf 8855486620552901755048) (lf 846777894411108364) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 44533509398541) (lf 1008913528579162128) (lf 8707691961886615994416) (lf 44533509398541)) (node (lf 7583703057) (lf 12080021532) (lf 7583703057) (lf 7583703057)) (node (lf 1728659) (lf 11006631972) (lf 1728659) (lf 1728659)) (node (lf 132507057856721) (lf 6789140490831622602772) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2080579607) (lf 1135006073083625524) (lf 1062957276816310340) (lf 2080579607)) (node (lf 4228276263) (lf 131951999451166) (lf 4228276263) (lf 4228276263)) (node (lf 614427) (lf 8707493781512778776584) (lf 614427) (lf 614427)) (node (lf 17114833147) (lf 103365234393126) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 2483134469) (lf 3195173) (lf 6567806592340562624548) (lf 2483134469)) (node (lf 1368227) (lf 7084360451406527102992) (lf 1368227) (lf 1368227)) (node (lf 106115557105825) (lf 123158187999296) (lf 106115557105825) (lf 106115557105825)) (node (lf 6778560549) (lf 765699906978791436) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885787659) (lf 3309923) (lf 1044938478783889446) (lf 2885787659)) (node (lf 8560118009301034123400) (lf 8855247886883911794712) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1695823) (lf 1004392886252634124) (lf 1695823) (lf 1695823)) (node (lf 8389533805) (lf 8707718963693170966540) (lf 8389533805) (lf 8389533805))) (node (node (lf 114910844559503) (lf 1144021517937393688) (lf 114361021104176) (lf 114910844559503)) (node (lf 1080969475564830864) (lf 1080973869248479260) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 729159) (lf 116011094638640) (lf 729159) (lf 729159)) (node (lf 2007157) (lf 8560081965106489327636) (lf 2007157) (lf 2007157))) (node (node (lf 88520954929301) (lf 1144019869408149568) (lf 107764890763326) (lf 88520954929301)) (node (lf 106115288703145) (lf 98967321215016) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056347) (lf 103364831543304) (lf 2056347) (lf 2056347)) (node (lf 139105067245757) (lf 11409817642) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 2617319431) (lf 3375413) (lf 6789203550022498926628) (lf 2617319431)) (node (lf 10847144904496058220550) (lf 109960827043856) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 11953940559313576148996) (lf 9372026958916594040896) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449927719) (lf 846766899294666764) (lf 7449927719) (lf 7449927719))) (node (node (lf 79174300680324) (lf 3195253) (lf 8707664936990316838954) (lf 79174300680324)) (node (lf 1351106279309082636) (lf 116558433779736) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 53331750412361) (lf 122608164126734) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735783) (lf 1062937482520002574) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7674638256168252833928) (lf 131952334995484) (lf 8707746006181656166450) (lf 7674638256168252833928)) (node (lf 64324987297813) (lf 6641584558137745408030) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827015) (lf 1062965522885083192) (lf 1827015) (lf 1827015)) (node (lf 16980549813) (lf 1044938477575929876) (lf 16980549813) (lf 16980549813))) (node (node (lf 1269787) (lf 1144030866671910996) (lf 130857722298476) (lf 1269787)) (node (lf 12684976283) (lf 123156577386536) (lf 12684976283) (lf 12684976283)) (node (lf 778271) (lf 846767998537875464) (lf 778271) (lf 778271)) (node (lf 14093884494345342271550) (lf 1044932980823097394) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 22541129293831) (lf 3342661) (lf 1062952877159186468) (lf 22541129293831)) (node (lf 31339370061861) (lf 810731499300290584) (lf 31339370061861) (lf 31339370061861)) (node (lf 13490512007) (lf 139652204838996) (lf 13490512007) (lf 13490512007)) (node (lf 13282160193960348811304) (lf 7674611223571009454092) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 13892722831) (lf 3441023) (lf 8707800044979138199594) (lf 13892722831)) (node (lf 16040419471) (lf 900806791724777500) (lf 16040419471) (lf 16040419471)) (node (lf 123709085573265) (lf 1004393987374891044) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856913457) (lf 738678309751390228) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 83418980840614172431630340) (lf 1144021518340046878) (lf 104465953177656) (lf 83418980840614172431630340)) (node (lf 103915996881045) (lf 7379562407478526738462) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777877) (lf 1062965523690389572) (lf 1777877) (lf 1777877)) (node (lf 16577896681) (lf 747687708834709540) (lf 16577896681) (lf 16577896681))) (node (node (lf 10551960965571011592206) (lf 6641512492847125954576) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 138551351550132) (lf 8265006135112823734324) (lf 138551351550132) (lf 138551351550132)) (node (lf 1013431976714698912) (lf 846777894142672904) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293449) (lf 127555966599272) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204363) (lf 3375389) (lf 15973220462) (lf 1204363)) (node (lf 123708011454609) (lf 86871082516496) (lf 123708011454609) (lf 123708011454609)) (node (lf 175926223028280) (lf 9298239976024551850036) (lf 175926223028280) (lf 175926223028280)) (node (lf 1597603) (lf 720657313635139596) (lf 1597603) (lf 1597603))) (node (node (lf 110512261111941) (lf 3490135) (lf 6789194543922755797030) (lf 110512261111941)) (node (lf 97318121808009) (lf 7379454317788934766616) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035209) (lf 1004399483054063624) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960491) (lf 8707691942095406694412) (lf 7449960491) (lf 7449960491))) (node (node (lf 10035389090457605750796) (lf 1144003925214478352) (lf 855787295105073200) (lf 10035389090457605750796)) (node (lf 62126769446929) (lf 900825483422728220) (lf 62126769446929) (lf 62126769446929)) (node (lf 102762089264516544363790356) (lf 1004403883113906214) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1085498367919587536) (lf 9002749779680795328532) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10671562903) (lf 900825489529700416) (lf 1062963873886077008) (lf 10671562903)) (node (lf 11437512784544570589206) (lf 8855364983772758523934) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 1810643) (lf 846754804398145544) (lf 1810643) (lf 1810643)) (node (lf 17114816755) (lf 1071947981517602854) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 9463472261) (lf 3309863) (lf 7674611236765148987428) (lf 9463472261)) (node (lf 3557105701) (lf 8264952072126085890064) (lf 3557105701) (lf 3557105701)) (node (lf 869299194305118368) (lf 8265069192104676802624) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15638241445) (lf 103364831576076) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476770955) (lf 3228009) (lf 12617826342) (lf 11476770955)) (node (lf 1400971) (lf 105563317338136) (lf 1400971) (lf 1400971)) (node (lf 100948774286038799349235726) (lf 950360685840629772) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135039063399416036) (lf 114358605185036) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 97317584773261) (lf 98966985670684) (lf 8781713125362212110384) (lf 97317584773261)) (node (lf 16308936883) (lf 16107044892) (lf 16308936883) (lf 16308936883)) (node (lf 974919) (lf 116011094655026) (lf 974919) (lf 974919)) (node (lf 68727329169461) (lf 96766955749396) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 101715631349911) (lf 1135017070347386952) (lf 129755526299716) (lf 101715631349911)) (node (lf 12416622761) (lf 9371756729744811786280) (lf 12416622761) (lf 12416622761)) (node (lf 8389402717) (lf 1098966279136378888) (lf 8389402717) (lf 8389402717)) (node (lf 139104664395965) (lf 882802294725836848) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4765048839) (lf 3350935) (lf 97867541135396) (lf 4765048839)) (node (lf 1035920284480454790) (lf 131951059927056) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 117111478853765) (lf 131954818023496) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257863) (lf 8560027917512914272268) (lf 15638257863) (lf 15638257863))) (node (node (lf 9664831620) (lf 3252619) (lf 8560118005998136262698) (lf 9664831620)) (node (lf 16040468651) (lf 139648178307096) (lf 16040468651) (lf 16040468651)) (node (lf 53331750412305) (lf 950360686377500692) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114734831) (lf 90169483231246) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403094675) (lf 139648916504604) (lf 8781713126461723738162) (lf 10403094675)) (node (lf 101716973740181) (lf 8264898036627138740254) (lf 101716973740181) (lf 101716973740181)) (node (lf 1630359) (lf 116011228954686) (lf 1630359) (lf 1630359)) (node (lf 139104664461525) (lf 8560145015501272629268) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 2080595979) (lf 1135030264486920288) (lf 2080595979) (lf 2080595979)) (node (lf 12013887643) (lf 9298086847040151207976) (lf 12013887643) (lf 12013887643)) (node (lf 1826975) (lf 6789167505832317108232) (lf 1826975) (lf 1826975)) (node (lf 1148555359906676926) (lf 11946688562) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 40134926082057) (lf 3457353) (lf 8560145024297365651492) (lf 40134926082057)) (node (lf 57728185999397) (lf 954846689523630104) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 138554572243056) (lf 1646665) (lf 1646665)) (node (lf 132506789404841) (lf 93467883945996) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13892706439) (lf 1597475) (lf 134151828045866) (lf 13892706439)) (node (lf 855780697633505422) (lf 1080950779503951900) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 132505178546321) (lf 950360687451242532) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129722499121) (lf 801728704534691860) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 117110136283283) (lf 900827139132686376) (lf 8707908139066776682552) (lf 117110136283283)) (node (lf 6936804533563976614036) (lf 8265006123018195828766) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101272217) (lf 16376291444) (lf 15101272217) (lf 15101272217)) (node (lf 16443449529) (lf 828752502127525924) (lf 16443449529) (lf 16443449529))) (node (node (lf 105014166282395) (lf 8264825971336519286800) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823350956063) (lf 109963242962996) (lf 69823350956063) (lf 69823350956063)) (node (lf 942183) (lf 882808890184990728) (lf 942183) (lf 942183)) (node (lf 3162383) (lf 1071961175657136190) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 90117) (lf 3375377) (lf 1098986071956291652) (lf 90117)) (node (lf 8191210140627843072142) (lf 756683904920027152) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575583) (lf 123157382692916) (lf 12953575583) (lf 12953575583)) (node (lf 1876163) (lf 12617580552) (lf 1876163) (lf 1876163))) (node (node (lf 79791760605869320014209030) (lf 3457359) (lf 8707800041680603316260) (lf 79791760605869320014209030)) (node (lf 57728185999369) (lf 6641539518842936737816) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259970569) (lf 9372026966613175435342) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388457) (lf 8707655913298387664908) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 26939175854093) (lf 878288798419763216) (lf 8781451916583824146480) (lf 26939175854093)) (node (lf 1071961176328683662) (lf 900812289282998300) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1080987069898670224) (lf 950367284521107492) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 13577312604388730732592) (lf 1044923084413141012) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 810731505810817156) (lf 864790095440904244) (lf 134152767569976) (lf 810731505810817156)) (node (lf 9002857885867424645268) (lf 7600959365160463040542) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761931) (lf 6051162634893771505672) (lf 761931) (lf 761931)) (node (lf 1108019664322756792) (lf 1062939682751217700) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 846768000416923684) (lf 7158066364012550996100)) (node (lf 8265006124671624741008) (lf 6641584550441164013584) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115691421873) (lf 7822320312737077985344) (lf 106115691421873) (lf 106115691421873)) (node (lf 7047258181) (lf 6789068428839538032652) (lf 7047258181) (lf 7047258181))) (node (node (lf 6198790635083801870468) (lf 3440993) (lf 846777896155938854) (lf 6198790635083801870468)) (node (lf 101716705222793) (lf 9297915701458217795608) (lf 101716705222793) (lf 101716705222793)) (node (lf 8560262142083443769480) (lf 116011094310920) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846282987) (lf 882808890453426188) (lf 16846282987) (lf 16846282987))) (node (node (lf 97316511015053) (lf 864774695835664408) (lf 1098981674983522352) (lf 97316511015053)) (node (lf 12953460881) (lf 1080969471201902620) (lf 12953460881) (lf 12953460881)) (node (lf 134705007206549) (lf 1004399485335765034) (lf 134705007206549) (lf 134705007206549)) (node (lf 1085497268139327664) (lf 8707628896098669903892) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1253401) (lf 954868685058244672) (lf 1099005865044639848) (lf 1253401)) (node (lf 4362543145) (lf 8855446048566051340318) (lf 4362543145) (lf 4362543145)) (node (lf 2056415) (lf 81372987424776) (lf 2056415) (lf 2056415)) (node (lf 2072701) (lf 828755800662409258) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074117765) (lf 3391789) (lf 6567833613938326896676) (lf 11074117765)) (node (lf 125906229436549) (lf 105562780467216) (lf 125906229436549) (lf 125906229436549)) (node (lf 565315) (lf 8855392024062220468288) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 1098966279404814348) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624500363) (lf 3285391) (lf 129753513033766) (lf 13624500363)) (node (lf 2885984269) (lf 9298023787849274884120) (lf 2885984269) (lf 2885984269)) (node (lf 131405532684431) (lf 14161117196) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 81373390077966) (lf 1957999) (lf 1957999))) (node (node (lf 114910844559497) (lf 548892) (lf 7674674294856513683506) (lf 114910844559497)) (node (lf 64325255864371) (lf 1080980466318344220) (lf 64325255864371) (lf 64325255864371)) (node (lf 1827033) (lf 1062972119552196658) (lf 1827033) (lf 1827033)) (node (lf 16980549875) (lf 9002812830075578630164) (lf 16980549875) (lf 16980549875))) (node (node (lf 119309428072601) (lf 16107462768) (lf 8781713142954398154832) (lf 119309428072601)) (node (lf 12416524441) (lf 8265006128515753967656) (lf 12416524441) (lf 12416524441)) (node (lf 15101305045) (lf 846766899026231304) (lf 15101305045) (lf 15101305045)) (node (lf 1139548160517701820) (lf 1098975076840013872) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 10134610055) (lf 3522881) (lf 8707691955289546227748) (lf 10134610055)) (node (lf 57727112241189) (lf 9298167898639304491024) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670170696942895236) (lf 116562057658446) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266164902) (lf 846767998806310924) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 87420906365067) (lf 3391869) (lf 1044938479052324906) (lf 87420906365067)) (node (lf 16040583345) (lf 9298167903037351002136) (lf 16040583345) (lf 16040583345)) (node (lf 62128917192721) (lf 14966489108) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718415) (lf 7674638246268285353998) (lf 17114718415) (lf 17114718415))) (node (node (lf 15944596496403) (lf 13087522846) (lf 936852088934760504) (lf 15944596496403)) (node (lf 134702322573461) (lf 7379508364282998194206) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973385289) (lf 130856045215854) (lf 5973385289) (lf 5973385289)) (node (lf 2023543) (lf 114359142055956) (lf 2023543) (lf 2023543))) (node (node (lf 1269899) (lf 1144046257687216240) (lf 1269899) (lf 1269899)) (node (lf 1126004373065121946) (lf 9298239969427482083368) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1585320401457348688) (lf 7010555456314998652936) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3285391) (lf 1044936279357980728) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3490065) (lf 13959954512) (lf 1204357)) (node (lf 123705863954585) (lf 927820693310242832) (lf 123705863954585) (lf 123705863954585)) (node (lf 2089151) (lf 8265069185507607035956) (lf 2089151) (lf 2089151)) (node (lf 1892547) (lf 130851011411976) (lf 1892547) (lf 1892547))) (node (node (lf 92919001325703) (lf 3391829) (lf 9003074047650059616292) (lf 92919001325703)) (node (lf 128104447402149) (lf 7600770210677578252312) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035271) (lf 9372026976508780085344) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175145129) (lf 8707664920497642422284) (lf 16175145129) (lf 16175145129))) (node (node (lf 44533509398543) (lf 878307490117713936) (lf 7010591507102250238000) (lf 44533509398543)) (node (lf 7583703081) (lf 1134999473395925020) (lf 7583703081) (lf 7583703081)) (node (lf 1745107) (lf 1098994318561935396) (lf 1745107) (lf 1745107)) (node (lf 132507192074449) (lf 6272631656766815633428) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 954862087049461892) (lf 1008913530995081268) (lf 12752224318) (lf 954862087049461892)) (node (lf 4228325399) (lf 9371846796239801221150) (lf 4228325399) (lf 4228325399)) (node (lf 1007699) (lf 6789032397843495747592) (lf 1007699) (lf 1007699)) (node (lf 8523849851) (lf 792724804620124198) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 2483101701) (lf 3490079) (lf 8707610890496253411364) (lf 2483101701)) (node (lf 352291) (lf 8855193839290336739344) (lf 352291) (lf 352291)) (node (lf 106115691323553) (lf 9371846814931498893376) (lf 106115691323553) (lf 106115691323553)) (node (lf 7315693605) (lf 81373255860236) (lf 7315693605) (lf 7315693605))) (node (node (lf 7379454317793767399558) (lf 3539297) (lf 855787294433984550) (lf 7379454317793767399558)) (node (lf 6789194545579406164104) (lf 98966247473176) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13893197963) (lf 1004380791624548364) (lf 13893197963) (lf 13893197963)) (node (lf 9224444023324234301610) (lf 1071960074803331084) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114908697059465) (lf 1080971123154092056) (lf 8707800048277673082928) (lf 114908697059465)) (node (lf 132504104607913) (lf 927851479636181020) (lf 132504104607913) (lf 132504104607913)) (node (lf 9003002018649834406036) (lf 14966669354) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662515) (lf 6789194534027151147028) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573028832560988180) (lf 1080969474624847936) (lf 15839232108) (lf 10330573028832560988180)) (node (lf 35737953542169) (lf 9372026940224896368670) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728667) (lf 792721504474628104) (lf 1728667) (lf 1728667)) (node (lf 1711436586065690716) (lf 1044928582776586282) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 13221798021) (lf 3162419) (lf 8707655926492527198244) (lf 13221798021)) (node (lf 8412526037914533249156) (lf 8855301925681393827856) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663171) (lf 9298167925027583557696) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 6493992581253686394892) (lf 7449944167) (lf 7449944167))) (node (node (lf 1946296333) (lf 3482023) (lf 8707655929791062081578) (lf 1946296333)) (node (lf 7315267621) (lf 9298059816646293913624) (lf 7315267621) (lf 7315267621)) (node (lf 8781650092566125265038) (lf 1004396184921784334) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13503521126143666995278) (lf 792721504877281294) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 7674638247921714299016) (lf 116561319460892) (lf 1098981675117740082) (lf 7674638247921714299016)) (node (lf 31339638464533) (lf 1144037459110920220) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728711) (lf 950363987328352312) (lf 1728711) (lf 1728711)) (node (lf 139104664576181) (lf 9002839851673342902292) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7969822186296669536392) (lf 17047249022) (lf 8781713156148537688168) (lf 7969822186296669536392)) (node (lf 12685041835) (lf 109962437656616) (lf 12685041835) (lf 12685041835)) (node (lf 794719) (lf 8707601867903835865096) (lf 794719) (lf 794719)) (node (lf 14093884496544902529118) (lf 855781796473192498) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13356032135) (lf 3227973) (lf 882808892064038948) (lf 13356032135)) (node (lf 31338833174537) (lf 9372080975723843518480) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217785703672605851654) (lf 123159530176596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282160193960349040680) (lf 6789167508031340363788) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9731956871) (lf 3359103) (lf 12617859114) (lf 9731956871)) (node (lf 16040419495) (lf 9372080980121890029592) (lf 16040419495) (lf 16040419495)) (node (lf 132505178595529) (lf 14966816928) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946257) (lf 1044938477173276686) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 46730922074117) (lf 1080953531370700830) (lf 1098981675520393272) (lf 46730922074117)) (node (lf 101716973625493) (lf 8855247890182446678046) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973286937) (lf 1540191) (lf 5973286937) (lf 5973286937)) (node (lf 2023655) (lf 9003074038853966594068) (lf 2023655) (lf 2023655))) (node (node (lf 1279072873654468620) (lf 684626310076760080) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 16980123837) (lf 105565196386356) (lf 16980123837) (lf 16980123837)) (node (lf 1013431976714764496) (lf 846774595607740424) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178761) (lf 104466222415934) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3408153) (lf 1071986464424575084) (lf 1204359)) (node (lf 106113677861009) (lf 1143993478645252112) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738356228145) (lf 8855446060660679245876) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925283) (lf 6789041407241773760524) (lf 1925283) (lf 1925283))) (node (node (lf 110510650499205) (lf 3359063) (lf 6789167522324991524902) (lf 110510650499205)) (node (lf 128105521160359) (lf 9371657641756916432920) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906181) (lf 1004384089891045384) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976939) (lf 7010591487311040937996) (lf 7449976939) (lf 7449976939))) (node (node (lf 44533509398537) (lf 1080971122617221136) (lf 8781478938181588418608) (lf 44533509398537)) (node (lf 35737416572945) (lf 1008905279020367900) (lf 35737416572945) (lf 35737416572945)) (node (lf 1744981) (lf 14966620196) (lf 1744981) (lf 1744981)) (node (lf 132507057856689) (lf 846766899831537684) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 204823) (lf 1135006070465912884) (lf 1071964476071067716) (lf 204823)) (node (lf 4228177943) (lf 138549069316126) (lf 4228177943) (lf 4228177943)) (node (lf 1007643) (lf 76974940848136) (lf 1007643) (lf 1007643)) (node (lf 16980599027) (lf 936839992696242214) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 4630618117) (lf 3309861) (lf 6789167521225479897124) (lf 4630618117)) (node (lf 1400995) (lf 7379508356586416799760) (lf 1400995) (lf 1400995)) (node (lf 106115288670369) (lf 131954281152576) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906709733) (lf 792721504743063564) (lf 15906709733) (lf 15906709733))) (node (node (lf 2885804043) (lf 3342691) (lf 1062952877293404198) (lf 2885804043)) (node (lf 8560118009301034107016) (lf 9297969744653746339864) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 61028331806735) (lf 1004396184787566604) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091627) (lf 104463000387596) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 88520417976457) (lf 89620801110044) (lf 8707908134668730171440) (lf 88520417976457)) (node (lf 1466419) (lf 13825064988) (lf 1466419) (lf 1466419)) (node (lf 974937) (lf 122608164405296) (lf 974937) (lf 974937)) (node (lf 68727329415253) (lf 8707655917696434176020) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 84122774184073) (lf 1144021520621748288) (lf 127556100358206) (lf 84122774184073)) (node (lf 106115288703129) (lf 7822230227550390878248) (lf 106115288703129) (lf 106115288703129)) (node (lf 9224371956932425629850) (lf 936836692550746120) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 139105067180221) (lf 801737501433020464) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 4764803079) (lf 3359031) (lf 846774597486788644) (lf 4764803079)) (node (lf 11342766215) (lf 113259361976336) (lf 11342766215) (lf 11342766215)) (node (lf 97926681115941660810297348) (lf 113263120072776) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 7010501415318493364236) (lf 6912794663) (lf 6912794663))) (node (node (lf 79174300680324) (lf 3277173) (lf 97867943788586) (lf 79174300680324)) (node (lf 11879669927) (lf 123155503644696) (lf 11879669927) (lf 11879669927)) (node (lf 62127843434569) (lf 14966439950) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192058063) (lf 1071944681774759950) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3422724115) (lf 131954482479132) (lf 9002947954557074407474) (lf 3422724115)) (node (lf 11363446580124630417428) (lf 7084306415907579953182) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 2023647) (lf 1062972119954849848) (lf 2023647) (lf 2023647)) (node (lf 16443547861) (lf 1062952876085444628) (lf 16443547861) (lf 16443547861))) (node (node (lf 2080612379) (lf 1080987066810892384) (lf 134156257230956) (lf 2080612379)) (node (lf 12819259563) (lf 131952670539816) (lf 12819259563) (lf 12819259563)) (node (lf 1843423) (lf 8560036922513145774088) (lf 1843423) (lf 1843423)) (node (lf 115457101795695841518534718) (lf 1062947379332612146) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 22541666230281) (lf 3162439) (lf 1071960076413943844) (lf 22541666230281)) (node (lf 26940786647049) (lf 864774695634042904) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503843527) (lf 131956428636256) (lf 15503843527) (lf 15503843527)) (node (lf 13282160193960214593576) (lf 8560054939110678544396) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 10671480971) (lf 3473791) (lf 127554758180906) (lf 10671480971)) (node (lf 12819161231) (lf 10603446300) (lf 12819161231) (lf 12819161231)) (node (lf 132505178595473) (lf 1004396186398179364) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856716849) (lf 747685509006147604) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 83418980840616371454885892) (lf 810740302842593320) (lf 8707746009480191049784) (lf 83418980840616371454885892)) (node (lf 134702859460773) (lf 105563719991326) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564368537) (lf 15571083368) (lf 14564368537) (lf 14564368537)) (node (lf 16577896633) (lf 765702107344224292) (lf 16577896633) (lf 16577896633))) (node (node (lf 10551960982613777399830) (lf 7084234350616960499728) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564735) (lf 8855301945472603127860) (lf 1564735) (lf 1564735)) (node (lf 1013431976446263456) (lf 8707691939896383438856) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326217) (lf 129754989854828) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335435) (lf 3391773) (lf 16375873652) (lf 1335435)) (node (lf 864779649745617040) (lf 8264852992934283558928) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 175926223028272) (lf 9372026952319524274228) (lf 175926223028272) (lf 175926223028272)) (node (lf 8929278100447367282850) (lf 6051198665889813790732) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 92919001391241) (lf 3440987) (lf 846773498109362214) (lf 92919001391241)) (node (lf 128104984289445) (lf 92369177608216) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262142083443769540) (lf 950357387037261832) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040960235) (lf 8781478918390379118604) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035389090457605750792) (lf 1144021517400522768) (lf 882808892869345328) (lf 10035389090457605750792)) (node (lf 11216124835161333628944) (lf 12885426204) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 102762974726248130400632852) (lf 116011094556710) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1085498367919587504) (lf 90169885884436) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10268893319) (lf 12885426211) (lf 1071971073140834384) (lf 10268893319)) (node (lf 1515577) (lf 9298086841542593069086) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 720657313366704136) (lf 1810635) (lf 1810635)) (node (lf 17114816747) (lf 1098969579281874982) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 10000343173) (lf 3326247) (lf 8560054952304818077732) (lf 10000343173)) (node (lf 88255274414891845003001860) (lf 8855247882485865283600) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 869299194305052832) (lf 8855365002464456196160) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16443613413) (lf 855771899526365196) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624254603) (lf 3309929) (lf 107763280150566) (lf 13624254603)) (node (lf 1925291) (lf 7600923333064909127704) (lf 1925291) (lf 1925291)) (node (lf 100949364644900102929465358) (lf 116011094343692) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131957302051044) (lf 127552744914956) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 114909770817677) (lf 105564055535644) (lf 9003074054247129382960) (lf 114909770817677)) (node (lf 1089970077883973778) (lf 16912449564) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 581655) (lf 950363986925699122) (lf 581655) (lf 581655)) (node (lf 13724936101522781798452) (lf 6789203541226405904404) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 88520954912905) (lf 13826023502) (lf 130855037943876) (lf 88520954912905)) (node (lf 12416622745) (lf 7379562412976084877352) (lf 12416622745) (lf 12416622745)) (node (lf 6510321693) (lf 10738532360) (lf 6510321693) (lf 6510321693)) (node (lf 139104127525053) (lf 936845490254381104) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 9597689991) (lf 3375425) (lf 846777896021721124) (lf 9597689991)) (node (lf 1384489) (lf 138548129792016) (lf 1384489) (lf 1384489)) (node (lf 125908377182341) (lf 138551887888456) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257831) (lf 8707601870102859120652) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171471) (lf 3449251) (lf 8707691958588081111082) (lf 1171471)) (node (lf 12819243175) (lf 9298086838244058185752) (lf 12819243175) (lf 12819243175)) (node (lf 62127843434513) (lf 116011094409236) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194319) (lf 846767998940528654) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013707411) (lf 139651063988252) (lf 9003074055346641010738) (lf 12013707411)) (node (lf 134702591025331) (lf 8855193846986918133790) (lf 134702591025331) (lf 134702591025331)) (node (lf 2023575) (lf 116011631607876) (lf 2023575) (lf 2023575)) (node (lf 139104664461493) (lf 8707718968091217477652) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671579283) (lf 1144037461594194016) (lf 10671579283) (lf 10671579283)) (node (lf 16845791403) (lf 9371873823335123632168) (lf 16845791403) (lf 16845791403)) (node (lf 1843297) (lf 846770197561163784) (lf 1843297) (lf 1843297)) (node (lf 1148553160883421374) (lf 103366442352696) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 79790579942186610048679940) (lf 3539273) (lf 8707718976887310499876) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 1008889885857382424) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 139654083887216) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257865) (lf 6567833600744187363340) (lf 15638257865) (lf 15638257865))) (node (node (lf 13892837519) (lf 878285499884830736) (lf 6789203556619568693296) (lf 13892837519)) (node (lf 1071961176731369638) (lf 1134993975837704220) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 132506252353681) (lf 1004403882979688484) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129454063665) (lf 828750302298963988) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516071190661) (lf 13087604776) (lf 8781695115361749106744) (lf 99516071190661)) (node (lf 9002857885867424759972) (lf 8855301933377975222302) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777865) (lf 16376389748) (lf 1777865) (lf 1777865)) (node (lf 15638143161) (lf 103365100175396) (lf 15638143161) (lf 15638143161))) (node (node (lf 88521357582479) (lf 8855121781696298680336) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523341855) (lf 9298059832039456702516) (lf 8523341855) (lf 8523341855)) (node (lf 106994141370981130044981282) (lf 936852085713534984) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211535) (lf 1098982773421408318) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408145) (lf 13154648132) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 864770297587531792) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114341567) (lf 131953475846196) (lf 17114341567) (lf 17114341567)) (node (lf 1876131) (lf 8560226073697495678984) (lf 1876131) (lf 1876131))) (node (node (lf 79791760605869320014209028) (lf 3539279) (lf 114360215797796) (lf 79791760605869320014209028)) (node (lf 97318121824421) (lf 7084261376612771282968) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729796874249) (lf 8855446078252865290324) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 9002803818478277361676) (lf 15638241481) (lf 15638241481))) (node (node (lf 44531361898509) (lf 878294295977984016) (lf 9002812845468741419056) (lf 44531361898509)) (node (lf 1450033) (lf 11274616860) (lf 1450033) (lf 1450033)) (node (lf 8855446076609906933904) (lf 1044951123033391140) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507192107241) (lf 1062937482922655764) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 954846693886673028) (lf 878307492533633076) (lf 882809993186279486) (lf 954846693886673028)) (node (lf 4228325427) (lf 8265042151815214858270) (lf 4228325427) (lf 4228325427)) (node (lf 1007709) (lf 6272523563778688778248) (lf 1007709) (lf 1007709)) (node (lf 135255501242552) (lf 1071946882005975076) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 1089541) (lf 3408159) (lf 7010510435711887654948) (lf 1089541)) (node (lf 1008911880453030032) (lf 7084306408210998558736) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 106115691421857) (lf 8265042170506912530496) (lf 106115691421857) (lf 106115691421857)) (node (lf 7047258149) (lf 846758103201513484) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379382255801213173892) (lf 3473761) (lf 8560118003799113007142) (lf 7379382255801213173892)) (node (lf 128105521225897) (lf 9371702677753190219800) (lf 128105521225897) (lf 128105521225897)) (node (lf 8560262142083443753096) (lf 1044951121154342920) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943819) (lf 936852085981970444) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697059469) (lf 13087473688) (lf 12617908272) (lf 114908697059469)) (node (lf 16174817457) (lf 1135012667535654940) (lf 16174817457) (lf 16174817457)) (node (lf 134704470204565) (lf 122608164356138) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852679219) (lf 9002776801278559600660) (lf 7852679219) (lf 7852679219))) (node (node (lf 31337759285257) (lf 954870336271843392) (lf 15570796648) (lf 31337759285257)) (node (lf 4362543129) (lf 9298167906335885885470) (lf 4362543129) (lf 4362543129)) (node (lf 1826971) (lf 738678308946083848) (lf 1826971) (lf 1826971)) (node (lf 68727732084845) (lf 103365502828586) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 13221601413) (lf 3178801) (lf 6789194542823244169252) (lf 13221601413)) (node (lf 810740302977712260) (lf 7600923328666862616592) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 581699) (lf 9298113881832055013440) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 10738565132) (lf 15369543845) (lf 15369543845))) (node (node (lf 7453250302387237781643) (lf 3342703) (lf 6567833617236861780010) (lf 7453250302387237781643)) (node (lf 7315218469) (lf 109961363914776) (lf 7315218469) (lf 7315218469)) (node (lf 8781650092566125297862) (lf 14966423564) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574799) (lf 738678309348737038) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 114910844690577) (lf 1597468) (lf 8707691962986127622194) (lf 114910844690577)) (node (lf 29140480991253) (lf 1144030862041055260) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777863) (lf 14161428530) (lf 1777863) (lf 1777863)) (node (lf 16443662549) (lf 97866467393556) (lf 16443662549) (lf 16443662549))) (node (node (lf 6789122479188201341064) (lf 16107724912) (lf 129756331606096) (lf 6789122479188201341064)) (node (lf 864792845361676440) (lf 8855301938875533361192) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 16980386013) (lf 7010501413119470108680) (lf 16980386013) (lf 16980386013)) (node (lf 9335178535360133824700) (lf 11812470832) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 9002839860469435924516) (lf 11208351879)) (node (lf 31339370061863) (lf 9371954874934276915216) (lf 31339370061863) (lf 31339370061863)) (node (lf 1026937276495052932) (lf 123159127523406) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1908841) (lf 91268860657676) (lf 1908841) (lf 1908841))) (node (node (lf 9731956875) (lf 3416479) (lf 1062952877561839658) (lf 9731956875)) (node (lf 16040468623) (lf 9371954879332323426328) (lf 16040468623) (lf 16040468623)) (node (lf 12396644407632502259728) (lf 122606553661476) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9372026984762366017742) (lf 846777894545326094) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 46730922074131) (lf 1008895937332641822) (lf 1044938479991849016) (lf 46730922074131)) (node (lf 103916265447589) (lf 98966650126366) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973385241) (lf 134154580099188) (lf 5973385241) (lf 5973385241)) (node (lf 1040503) (lf 8707908119275567382548) (lf 1040503) (lf 1040503))) (node (node (lf 1279038238836817932) (lf 1144046259834699888) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1126003272882405530) (lf 9372026945722454507560) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1585320401457315920) (lf 8560081958509419560968) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293443) (lf 1062950677867495480) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335429) (lf 3522833) (lf 1062977066146562152) (lf 1335429)) (node (lf 106113677910161) (lf 1008885487810871312) (lf 106113677910161) (lf 106113677910161)) (node (lf 17114325151) (lf 9298086853637220974644) (lf 17114325151) (lf 17114325151)) (node (lf 1892515) (lf 134149546344456) (lf 1892515) (lf 1892515))) (node (node (lf 110512261111943) (lf 3424597) (lf 129753378816036) (lf 110512261111943)) (node (lf 101716705222823) (lf 8264852997332330070040) (lf 101716705222823) (lf 101716705222823)) (node (lf 128106595147913) (lf 9372081019704308629600) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789159081) (lf 9002812825677532119052) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 26939175837705) (lf 13087408144) (lf 7674674293757002055728) (lf 26939175837705)) (node (lf 4362477585) (lf 1144006672784883740) (lf 4362477585) (lf 4362477585)) (node (lf 1728707) (lf 11006533668) (lf 1728707) (lf 1728707)) (node (lf 132507192074417) (lf 6493992585651732906004) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 954862087250813060) (lf 1080971125033140276) (lf 936856487249707076) (lf 954862087250813060)) (node (lf 7986470969) (lf 116558836432926) (lf 7986470969) (lf 7986470969)) (node (lf 679963) (lf 846753704886501384) (lf 679963) (lf 679963)) (node (lf 8523833459) (lf 801732003874881574) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 4630585349) (lf 3522847) (lf 91270471270436) (lf 4630585349)) (node (lf 417827) (lf 9297915697060171284496) (lf 417827) (lf 417827)) (node (lf 106115557171377) (lf 113262583201856) (lf 106115557171377) (lf 106115557171377)) (node (lf 7852564549) (lf 738678309214519308) (lf 7852564549) (lf 7852564549))) (node (node (lf 7379454317793767399556) (lf 3162467) (lf 882808892198256678) (lf 7379454317793767399556)) (node (lf 8560118009301034123428) (lf 7822230218754297856024) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15772246155) (lf 950340894631034892) (lf 15772246155) (lf 15772246155)) (node (lf 1941613) (lf 1098981672567603212) (lf 1941613) (lf 1941613))) (node (node (lf 97317584773263) (lf 1134996726496591896) (lf 8781587024572645507120) (lf 97317584773263)) (node (lf 132503030800529) (lf 954873077803057180) (lf 132503030800529) (lf 132503030800529)) (node (lf 9002984002601856041108) (lf 1004400585250062384) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880243) (lf 846773496901402644) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573028832560988168) (lf 1080971125838446656) (lf 15973449838) (lf 10330573028832560988168)) (node (lf 31339638497305) (lf 9372080983420424912926) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056395) (lf 801728703729385480) (lf 2056395) (lf 2056395)) (node (lf 1711436585663037532) (lf 1062942981286101034) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 7231862348606289805445) (lf 3195187) (lf 9002803831672416895012) (lf 7231862348606289805445)) (node (lf 1026919682161262724) (lf 9298023783451228373008) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1613893) (lf 9371954901322555981888) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 6567779557548658819084) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887580933094851559428) (lf 3506545) (lf 9002803834970951778346) (lf 9887580933094851559428)) (node (lf 7315267597) (lf 9371846792941266337816) (lf 7315267597) (lf 7315267597)) (node (lf 8781650092016033906830) (lf 1004399483456716814) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735787) (lf 103364831592462) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7674638256168252850316) (lf 123156241842204) (lf 12617924658) (lf 7674638256168252850316)) (node (lf 64325255864357) (lf 1135039055815114780) (lf 64325255864357) (lf 64325255864357)) (node (lf 2023635) (lf 950367285863284792) (lf 2023635) (lf 2023635)) (node (lf 16980549861) (lf 101165002326036) (lf 16980549861) (lf 16980549861))) (node (node (lf 7969822190145161576584) (lf 1008922877850550356) (lf 129757942218856) (lf 7969822190145161576584)) (node (lf 12685041819) (lf 9298059825442386935848) (lf 12685041819) (lf 12685041819)) (node (lf 778319) (lf 90169080578056) (lf 778319) (lf 778319)) (node (lf 14093884496544902398014) (lf 882803394237464626) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 7305658333200028598407) (lf 3260741) (lf 936852087592583204) (lf 7305658333200028598407)) (node (lf 57728185999399) (lf 711652306021744664) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893181639) (lf 131955623329876) (lf 13893181639) (lf 13893181639)) (node (lf 108807456308923179341512744) (lf 846770197829599244) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10671497359) (lf 3383707) (lf 8707718980185845383210) (lf 10671497359)) (node (lf 12819193999) (lf 756691601501437980) (lf 12819193999) (lf 12819193999)) (node (lf 114912858284177) (lf 1310803) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856946225) (lf 1062952875682791438) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46732801155093) (lf 1080971123556745246) (lf 12617973816) (lf 46732801155093)) (node (lf 134702591025317) (lf 9297969747952281223198) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101272277) (lf 1827004) (lf 15101272277) (lf 15101272277)) (node (lf 17114783987) (lf 129752305074196) (lf 17114783987) (lf 17114783987))) (node (node (lf 1279072873654419468) (lf 5829855753602429288464) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 16980091061) (lf 7600923348458071916596) (lf 16980091061) (lf 16980091061)) (node (lf 8302034753247350751392) (lf 8707664918298619166728) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3211529) (lf 107764757299268) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335431) (lf 3424537) (lf 1099008062188847212) (lf 1335431)) (node (lf 123705863905425) (lf 6641539514444890226704) (lf 123705863905425) (lf 123705863905425)) (node (lf 1441187619047669808) (lf 9298167918430513791028) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990851) (lf 846754804666581004) (lf 1990851) (lf 1990851))) (node (node (lf 92919001325701) (lf 3424599) (lf 846770199574429734) (lf 92919001325701)) (node (lf 128104447402121) (lf 6641584554839210524696) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595131529) (lf 950349690455752712) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 7231952416195958210572) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035244958226898321416) (lf 1134996725959720976) (lf 9002839867066505691184) (lf 10035244958226898321416)) (node (lf 62126769446953) (lf 1080962874132037660) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327135043605) (lf 1004399485067329574) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057660081) (lf 7010501419716539875348) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 253975) (lf 1144013272338382900) (lf 13154877508) (lf 253975)) (node (lf 11437512784544570687510) (lf 139648580960286) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 104576584825608356753915930) (lf 720654014831771656) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980599019) (lf 1044926383753330726) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 2483200005) (lf 3162407) (lf 846770199440212004) (lf 2483200005)) (node (lf 1466531) (lf 98965710602256) (lf 1466531) (lf 1466531)) (node (lf 7121298999747529801888) (lf 138551351017536) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16443580645) (lf 801728703997820940) (lf 16443580645) (lf 16443580645))) (node (node (lf 9597722763) (lf 3178857) (lf 1071960076548161574) (lf 9597722763)) (node (lf 1400875) (lf 9371756720948718764056) (lf 1400875) (lf 1400875)) (node (lf 61028197523471) (lf 1004399483322499084) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091621) (lf 107761535320076) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 97316510998665) (lf 107212987154460) (lf 8781695110963702595632) (lf 97316510998665)) (node (lf 11289920812058490978322) (lf 14227767324) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 729111) (lf 14966718512) (lf 729111) (lf 729111)) (node (lf 68727329415221) (lf 8781442893991406600212) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 101715094462613) (lf 13423370312) (lf 129755123646526) (lf 101715094462613)) (node (lf 12953526453) (lf 8264952085320225423400) (lf 12953526453) (lf 12953526453)) (node (lf 1810525) (lf 1044923083607834632) (lf 1810525) (lf 1810525)) (node (lf 139104664527069) (lf 828759099197292592) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2617368583) (lf 3424567) (lf 8707664933691781955620) (lf 2617368583)) (node (lf 15503532199) (lf 116557896908816) (lf 15503532199) (lf 15503532199)) (node (lf 11953940565910645915652) (lf 116561655005256) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040927463) (lf 7231862344203410636812) (lf 16040927463) (lf 16040927463))) (node (node (lf 9664831626) (lf 3309941) (lf 846777896424374314) (lf 9664831626)) (node (lf 12819243179) (lf 131951596797976) (lf 12819243179) (lf 12819243179)) (node (lf 44535523123217) (lf 950349691261059092) (lf 44535523123217) (lf 44535523123217)) (node (lf 16175194343) (lf 10738581518) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422773267) (lf 138549404860444) (lf 8707908135768241799218) (lf 3422773267)) (node (lf 103916265447603) (lf 92369580261406) (lf 103916265447603) (lf 103916265447603)) (node (lf 1826967) (lf 14161477688) (lf 1826967) (lf 1826967)) (node (lf 16443547829) (lf 1098981673104474132) (lf 16443547829) (lf 16443547829))) (node (node (lf 1946378259) (lf 1080987068958376032) (lf 1946378259) (lf 1946378259)) (node (lf 12819194011) (lf 138549740404776) (lf 12819194011) (lf 12819194011)) (node (lf 1827023) (lf 91268592222216) (lf 1827023) (lf 1827023)) (node (lf 1148555360443678942) (lf 1071954578587369522) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 40133852274697) (lf 3375433) (lf 1098981674178215972) (lf 40133852274697)) (node (lf 57727649128485) (lf 900803493189877784) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893165191) (lf 138553498501216) (lf 13893165191) (lf 13893165191)) (node (lf 16175145191) (lf 8707628891700623392780) (lf 16175145191) (lf 16175145191))) (node (node (lf 13892706443) (lf 3506559) (lf 9003074050948594499626) (lf 13892706443)) (node (lf 16040583335) (lf 954849988058529820) (lf 16040583335) (lf 16040583335)) (node (lf 132506252353737) (lf 1004399484933111844) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722695761) (lf 765699907515662356) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 99516071190675) (lf 864783498371137576) (lf 9002947957855609290808) (lf 99516071190675)) (node (lf 134702859460757) (lf 7600923336363444011038) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101272265) (lf 1099008065611399276) (lf 15101272265) (lf 15101272265)) (node (lf 16577798329) (lf 792723705108496420) (lf 16577798329) (lf 16577798329))) (node (node (lf 10551960982613777399822) (lf 83572547584016) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592287) (lf 9298023803242437673012) (lf 4362592287) (lf 4362592287)) (node (lf 843877) (lf 101164197019656) (lf 843877) (lf 843877)) (node (lf 3195149) (lf 134153036365940) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597579) (lf 3440925) (lf 6272640672762163413028) (lf 1597579)) (node (lf 1008894837821472912) (lf 8855148803294062952464) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1441187619047669808) (lf 9372080995515052818484) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876069) (lf 6272559594774731063308) (lf 1876069) (lf 1876069))) (node (node (lf 110511187435657) (lf 3318163) (lf 7674638259462424887334) (lf 110511187435657)) (node (lf 101716168319113) (lf 7822176175558769311768) (lf 101716168319113) (lf 101716168319113)) (node (lf 7969930299079227113608) (lf 1004400582565707784) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846266603) (lf 9002839847275296391180) (lf 16846266603) (lf 16846266603))) (node (node (lf 10035389090457605734408) (lf 89620398440472) (lf 936852088397889584) (lf 10035389090457605734408)) (node (lf 12953460905) (lf 927847081589604380) (lf 12953460905) (lf 12953460905)) (node (lf 102762974726246480931749908) (lf 1062965521677123622) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8892402629997261095088) (lf 6494019607249497178132) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10671546515) (lf 12885450816) (lf 13960183888) (lf 10671546515)) (node (lf 4362543157) (lf 9371873817837565493278) (lf 4362543157) (lf 4362543157)) (node (lf 2056413) (lf 6272559592575707807752) (lf 2056413) (lf 2056413)) (node (lf 2089211) (lf 11141382182) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11074084997) (lf 3162411) (lf 8707628904894762926116) (lf 11074084997)) (node (lf 99517145063557) (lf 9297969740255699828752) (lf 99517145063557) (lf 99517145063557)) (node (lf 869299194036617376) (lf 9298086860234290741312) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15906676933) (lf 882793497290637324) (lf 15906676933) (lf 15906676933))) (node (node (lf 10403045515) (lf 3342697) (lf 8560226090190170095654) (lf 10403045515)) (node (lf 3288686629) (lf 7822284261949826400280) (lf 3288686629) (lf 3288686629)) (node (lf 100949364644900102929432590) (lf 122608164110348) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554573168874) (lf 129751768203276) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 114910844559501) (lf 107215269134364) (lf 129754184122416) (lf 114910844559501)) (node (lf 1482805) (lf 17046683676) (lf 1482805) (lf 1482805)) (node (lf 974871) (lf 950367285460631602) (lf 974871) (lf 974871)) (node (lf 13724904574675183108148) (lf 846774596413046804) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 101715631349909) (lf 14228414548) (lf 8707908152260916215888) (lf 101715631349909)) (node (lf 106115288604825) (lf 105564391079976) (lf 106115288604825) (lf 106115288604825)) (node (lf 8389369941) (lf 6125057697579801018376) (lf 8389369941) (lf 8389369941)) (node (lf 1139548161054703836) (lf 1044931881311469616) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 10134560903) (lf 3408193) (lf 7010591500505180471332) (lf 10134560903)) (node (lf 26940786663461) (lf 139647641436176) (lf 26940786663461) (lf 26940786663461)) (node (lf 1026937276696404162) (lf 139651399532616) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040911047) (lf 9002749775282748817420) (lf 16040911047) (lf 16040911047))) (node (node (lf 43432789811215) (lf 3187075) (lf 101166478721066) (lf 43432789811215)) (node (lf 11879637135) (lf 9371873814539030609944) (lf 11879637135) (lf 11879637135)) (node (lf 62128917192777) (lf 1062965520469164052) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718443) (lf 6789167509130851991566) (lf 17114718443) (lf 17114718443))) (node (node (lf 12013723795) (lf 756694358199435294) (lf 129754318340146) (lf 12013723795)) (node (lf 103915996995749) (lf 9297915704756752678942) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798002143725928598) (lf 116012436914256) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104664330421) (lf 104463537258516) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10671579275) (lf 1144037463741677664) (lf 10671579275) (lf 10671579275)) (node (lf 855787295240175770) (lf 8855446054063609479208) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 12986944728738600517712) (lf 93467615510536) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9408965512754617893054) (lf 855785095008075832) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 79791760533807327459983364) (lf 3359055) (lf 104464611000356) (lf 79791760533807327459983364)) (node (lf 31339370061833) (lf 1080947480969052184) (lf 31339370061833) (lf 31339370061833)) (node (lf 40136939708425) (lf 139654889193596) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257833) (lf 6789194529629104635916) (lf 15638257833) (lf 15638257833))) (node (node (lf 7600770206283894702214) (lf 89619861569552) (lf 7674647272159237783600) (lf 7600770206283894702214)) (node (lf 1071953479747289230) (lf 1144001175226662940) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1080987069898670280) (lf 116011094540324) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 13577312605488510992464) (lf 103364831641620) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 117108257235077) (lf 1008898686447255592) (lf 8781713129760258621496) (lf 117108257235077)) (node (lf 9002857885867424759956) (lf 9298023791147809767454) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564270233) (lf 5239505895649074839560) (lf 14564270233) (lf 14564270233)) (node (lf 135256306680024) (lf 855774099891798052) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 8191075032088930599054) (lf 9297843639466133225488) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1581247) (lf 9371846808334429126708) (lf 1581247) (lf 1581247)) (node (lf 1892581) (lf 1044938476770623496) (lf 1892581) (lf 1892581)) (node (lf 3244303) (lf 12751994942) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 1106053) (lf 3440913) (lf 1044949473497514064) (lf 1106053)) (node (lf 88521357598865) (lf 900799095143366672) (lf 88521357598865) (lf 88521357598865)) (node (lf 140200686117023) (lf 138550545711156) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925351) (lf 114358336749576) (lf 1925351) (lf 1925351))) (node (node (lf 84122371432583) (lf 3244369) (lf 8707908128071660404772) (lf 84122371432583)) (node (lf 101716168335525) (lf 7379409281792660979736) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135754527527676485877768) (lf 9371954912317672259668) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241449) (lf 96766418878476) (lf 15638241449) (lf 15638241449))) (node (node (lf 26939175854089) (lf 810737552788455440) (lf 97868346441776) (lf 26939175854089)) (node (lf 4362477609) (lf 954855485616750620) (lf 4362477609) (lf 4362477609)) (node (lf 1080987069898621072) (lf 1062965521542905892) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132507192107217) (lf 1098966279941685268) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 954862087250813074) (lf 13087703092) (lf 1044939579771912254) (lf 954862087250813074)) (node (lf 3825623079) (lf 8855337962174994251806) (lf 3825623079) (lf 3825623079)) (node (lf 761883) (lf 6493884492663606050824) (lf 761883) (lf 761883)) (node (lf 134155989614776) (lf 11007164452) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 872488965) (lf 3440927) (lf 7674593222366639472676) (lf 872488965)) (node (lf 303139) (lf 92368640737296) (lf 303139) (lf 303139)) (node (lf 106115691389105) (lf 8855337980866691924032) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852630117) (lf 8707529812508821061644) (lf 7852630117) (lf 7852630117))) (node (node (lf 7379454313395251101828) (lf 3490145) (lf 8707691956389057855526) (lf 7379454313395251101828)) (node (lf 128104984289417) (lf 7084360455804573614104) (lf 128104984289417) (lf 128104984289417)) (node (lf 1663051) (lf 1062965519663857672) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 1044938477039058956) (lf 16040943787) (lf 16040943787))) (node (node (lf 88520417992841) (lf 1008895936929988632) (lf 107763951239216) (lf 88520417992841)) (node (lf 16174686353) (lf 1144019866924613660) (lf 16174686353) (lf 16174686353)) (node (lf 9003002018649834406084) (lf 1062972119015325738) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577896691) (lf 93468420816916) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330428896601853558792) (lf 1008911880586788928) (lf 1071986466303623276) (lf 10330428896601853558792)) (node (lf 3825541145) (lf 9371954882630858309662) (lf 3825541145) (lf 3825541145)) (node (lf 1728715) (lf 747685508200841224) (lf 1728715) (lf 1728715)) (node (lf 1711436586065756268) (lf 882798996190953514) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 11074183301) (lf 3244337) (lf 846773497975144484) (lf 11074183301)) (node (lf 1026919682362613922) (lf 7822284257551779889168) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1614019) (lf 9371900858127027437632) (lf 1614019) (lf 1614019)) (node (lf 9003074085041038983332) (lf 6125057699778824273932) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1155085) (lf 3375473) (lf 6789194546121779052586) (lf 1155085)) (node (lf 7315218445) (lf 8265042148516679974936) (lf 7315218445) (lf 7315218445)) (node (lf 8191291231262545068174) (lf 122606285078542) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826438324303) (lf 747685508603494414) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 6493974569610265067656) (lf 113260637044764) (lf 9002839868166017318962) (lf 6493974569610265067656)) (node (lf 64324987412517) (lf 1080987063388209180) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023641) (lf 14966734898) (lf 2023641) (lf 2023641)) (node (lf 16443662517) (lf 846777894947979284) (lf 16443662517) (lf 16443662517))) (node (node (lf 7969714099905612644488) (lf 16913031292) (lf 130855843250256) (lf 7969714099905612644488)) (node (lf 12819341491) (lf 9298023796645367906344) (lf 12819341491) (lf 12819341491)) (node (lf 16980353237) (lf 7231862342004387381256) (lf 16980353237) (lf 16980353237)) (node (lf 1139544861982818492) (lf 828760198708920370) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 13355835527) (lf 3178821) (lf 101166076067876) (lf 13355835527)) (node (lf 26940786663433) (lf 9298239956233342550032) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630279) (lf 131955220676686) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 6494019602851450667020) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113809185431691) (lf 3441021) (lf 1071960076816597034) (lf 113809185431691)) (node (lf 12819194023) (lf 9298239960631389061144) (lf 12819194023) (lf 12819194023)) (node (lf 12396716465226540187664) (lf 122607358967856) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1974385) (lf 855787292823371790) (lf 1974385) (lf 1974385))) (node (node (lf 29139004497941) (lf 1008913529518686238) (lf 1062952878501363768) (lf 29139004497941)) (node (lf 103916265447573) (lf 7600869293167915466782) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510288969) (lf 1540179) (lf 6510288969) (lf 6510288969)) (node (lf 2023667) (lf 8781695095570539806740) (lf 2023667) (lf 2023667))) (node (node (lf 10478164980977407000588) (lf 1144052854756982908) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1126004372394033306) (lf 9372080988917983051816) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 123709890896033) (lf 8707655911099364409352) (lf 123709890896033) (lf 123709890896033)) (node (lf 3350935) (lf 1098979474886524984) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 1099005863165591656) (lf 1597573)) (node (lf 123705863954577) (lf 1080943082922541072) (lf 123705863954577) (lf 123705863954577)) (node (lf 17114325151) (lf 9371873829932193398836) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 720654015100207116) (lf 1990891) (lf 1990891))) (node (node (lf 84122371432581) (lf 3490133) (lf 130852890460196) (lf 84122371432581)) (node (lf 97318121824393) (lf 8855148807692109463576) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107132035269) (lf 9372081028500401651824) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638012073) (lf 97865930522636) (lf 15638012073) (lf 15638012073))) (node (node (lf 44531361882121) (lf 1008895936393117712) (lf 8560118009296671146032) (lf 44531361882121)) (node (lf 7583834161) (lf 864790088797028380) (lf 7583834161) (lf 7583834161)) (node (lf 1990867) (lf 14161313828) (lf 1990867) (lf 1990867)) (node (lf 132507191877809) (lf 6567779561946705330196) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1237015) (lf 1135006070465789987) (lf 1044942878306795588) (lf 1237015)) (node (lf 7986421799) (lf 123155906297886) (lf 7986421799) (lf 7986421799)) (node (lf 1007691) (lf 7231754255613330292744) (lf 1007691) (lf 1007691)) (node (lf 8523833451) (lf 828753601639153702) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 1409392645) (lf 3178789) (lf 6494019616045590200356) (lf 1409392645)) (node (lf 1351843) (lf 9371702673355143708688) (lf 1351843) (lf 1351843)) (node (lf 106115557171361) (lf 116561118134336) (lf 106115557171361) (lf 106115557171361)) (node (lf 7852564517) (lf 747685508469276684) (lf 7852564517) (lf 7852564517))) (node (node (lf 1006739467) (lf 3195235) (lf 936852087726800934) (lf 1006739467)) (node (lf 8560081976655523119240) (lf 8264952076524132401176) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1053955576127045770) (lf 122606285062156) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8389501035) (lf 12617613324) (lf 8389501035) (lf 8389501035))) (node (node (lf 114909770817679) (lf 1144003925751349272) (lf 9002947953457562779696) (lf 114909770817679)) (node (lf 132504104607889) (lf 1008916274136809500) (lf 132504104607889) (lf 132504104607889)) (node (lf 9003002017000365523092) (lf 1004403883784994864) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056519836713138) (lf 7010555462912068419604) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573028832560971784) (lf 1135012670153392192) (lf 16376103028) (lf 10330573028832560971784)) (node (lf 35737953443865) (lf 7084360464600666636328) (lf 35737953443865) (lf 35737953443865)) (node (lf 1663131) (lf 828750301493657608) (lf 1663131) (lf 1663131)) (node (lf 139105067245805) (lf 1098971778305130538) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1006706695) (lf 3326259) (lf 96768029491236) (lf 1006706695)) (node (lf 1368103) (lf 9371810759746200797200) (lf 1368103) (lf 1368103)) (node (lf 11953868501719538221060) (lf 9298239982621621616704) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7449927751) (lf 6789140486433576091660) (lf 7449927751) (lf 7449927751))) (node (node (lf 79174300680324) (lf 3178869) (lf 96768432144426) (lf 79174300680324)) (node (lf 7315169293) (lf 113259898847256) (lf 7315169293) (lf 7315169293)) (node (lf 1712209) (lf 116011094360078) (lf 1712209) (lf 1712209)) (node (lf 16175194347) (lf 936836692953399310) (lf 16175194347) (lf 16175194347))) (node (node (lf 7674638256168252850312) (lf 123158389325852) (lf 104465550524466) (lf 7674638256168252850312)) (node (lf 64325255864341) (lf 1144046255204073500) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728663) (lf 1044951124375568440) (lf 1728663) (lf 1728663)) (node (lf 16980549845) (lf 936852086518841364) (lf 16980549845) (lf 16980549845))) (node (node (lf 7969822190145161560200) (lf 1080980471888609364) (lf 130857453863016) (lf 7969822190145161560200)) (node (lf 16845873331) (lf 116559507521576) (lf 16845873331) (lf 16845873331)) (node (lf 1040479) (lf 6494001586253917896712) (lf 1040479) (lf 1040479)) (node (lf 14093884496544365527102) (lf 936846589766008882) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1122313) (lf 3293509) (lf 1044938478649671716) (lf 1122313)) (node (lf 57727112241161) (lf 756688302966538264) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503794375) (lf 138552693194836) (lf 15503794375) (lf 15503794375)) (node (lf 13282128667113555558440) (lf 7010528436916257636364) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 113810124972175) (lf 3408255) (lf 107763548586026) (lf 113810124972175)) (node (lf 16040583339) (lf 864777994168942620) (lf 16040583339) (lf 16040583339)) (node (lf 132506252353743) (lf 1826976) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856913489) (lf 12617629710) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46732801187861) (lf 1144003926154002462) (lf 8707718987882426777656) (lf 46732801187861)) (node (lf 134702591025301) (lf 9371756724247253647390) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564368585) (lf 14966833214) (lf 14564368585) (lf 14564368585)) (node (lf 17114783975) (lf 134150351650836) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302559) (lf 6198790635077291409424) (lf 1302559) (lf 1302559)) (node (lf 139101174472885) (lf 7822284277342989189172) (lf 139101174472885) (lf 139101174472885)) (node (lf 1013431976714764448) (lf 97865662087176) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227913) (lf 114361827065936) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597575) (lf 3522841) (lf 15839002732) (lf 1597575)) (node (lf 123708011454617) (lf 7084261372214724771856) (lf 123708011454617) (lf 123708011454617)) (node (lf 1441187619047669808) (lf 9371954894725486215220) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990819) (lf 7674485122781442850828) (lf 1990819) (lf 1990819))) (node (node (lf 110511187370117) (lf 3473751) (lf 93469628776486) (lf 110511187370117)) (node (lf 101716705222821) (lf 7084306412609045069848) (lf 101716705222821) (lf 101716705222821)) (node (lf 128107668971721) (lf 1004392885984198664) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449960523) (lf 8560117989505461846028) (lf 7449960523) (lf 7449960523))) (node (node (lf 10035389073414974177288) (lf 1135014318145765392) (lf 101166881374256) (lf 10035389073414974177288)) (node (lf 62125695639569) (lf 1144013269854748700) (lf 62125695639569) (lf 62125695639569)) (node (lf 102762974726248130400632900) (lf 950360687585460262) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132506789224625) (lf 8707601874500905631764) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10268893331) (lf 1144021519816441908) (lf 1044949475376562256) (lf 10268893331)) (node (lf 11437512781245633052694) (lf 8265069173412979130398) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 1827037) (lf 6493893499862860808200) (lf 1827037) (lf 1827037)) (node (lf 2072827) (lf 1062940782262845478) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4630683653) (lf 3211559) (lf 7010528450110397169700) (lf 4630683653)) (node (lf 1351717) (lf 7600869285471334072336) (lf 1351717) (lf 1351717)) (node (lf 869299194305118384) (lf 139650862661696) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638241477) (lf 828750301762093068) (lf 15638241477) (lf 15638241477))) (node (node (lf 10403029131) (lf 3211625) (lf 1098981674312433702) (lf 10403029131)) (node (lf 1342130965958639626) (lf 7379562404179991855128) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 100949364644900102929465414) (lf 950357387305697292) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135039063399416036) (lf 8707800028486463782924) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 114908697043081) (lf 92369915805724) (lf 127555160834096) (lf 114908697043081)) (node (lf 12148170899) (lf 15033171996) (lf 12148170899) (lf 12148170899)) (node (lf 778263) (lf 950360688390766642) (lf 778263) (lf 778263)) (node (lf 68727329300533) (lf 9002803822876323872788) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 88520954929289) (lf 1008916278633300040) (lf 130854635290686) (lf 88520954929289)) (node (lf 101716973658265) (lf 9297969753449839362088) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510321749) (lf 1062937482117349384) (lf 6510321749) (lf 6510321749)) (node (lf 139104664527037) (lf 103365905481776) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 2617434119) (lf 3506487) (lf 9002812838871671652388) (lf 2617434119)) (node (lf 15503515783) (lf 123154966773776) (lf 15503515783) (lf 15503515783)) (node (lf 125908377215173) (lf 123158724870216) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577798375) (lf 7674584201973245181964) (lf 16577798375) (lf 16577798375))) (node (node (lf 9463480452) (lf 3342709) (lf 7231952432688632627242) (lf 9463480452)) (node (lf 11879669903) (lf 138548666662936) (lf 11879669903) (lf 11879669903)) (node (lf 62128917192783) (lf 950350790772703252) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735759) (lf 846766899428884494) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10134659219) (lf 138551552344092) (lf 8781695112063214223410) (lf 10134659219)) (node (lf 101716973740197) (lf 7600815249972386922526) (lf 101716973740197) (lf 101716973740197)) (node (lf 2023623) (lf 14966784056) (lf 2023623) (lf 2023623)) (node (lf 16443416757) (lf 12617678868) (lf 16443416757) (lf 16443416757))) (node (node (lf 1946378251) (lf 1135030262339436640) (lf 1946378251) (lf 1946378251)) (node (lf 16845889707) (lf 139649252048936) (lf 16845889707) (lf 16845889707)) (node (lf 2089183) (lf 6567806576947399835656) (lf 2089183) (lf 2089183)) (node (lf 1148555360443547838) (lf 1098976176351641650) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 40134926016521) (lf 3424585) (lf 12617809956) (lf 40134926016521)) (node (lf 31338833158153) (lf 10200776728) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486430125394151096454) (lf 139653010145376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789404873) (lf 9002776796880513089548) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10671480967) (lf 3539327) (lf 129753781469226) (lf 10671480967)) (node (lf 16040386703) (lf 1008893184392282140) (lf 16040386703) (lf 16040386703)) (node (lf 123709085524113) (lf 950357388916310052) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129722695729) (lf 792721505279934484) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117108257235091) (lf 878307491728326696) (lf 114361557975096) (lf 117108257235091)) (node (lf 134702322458773) (lf 7822284265248361283614) (lf 134702322458773) (lf 134702322458773)) (node (lf 1843417) (lf 15839518828) (lf 1843417) (lf 1843417)) (node (lf 16443580601) (lf 801730904363253796) (lf 16443580601) (lf 16443580601))) (node (node (lf 10551960982613777367054) (lf 7600743184681767469072) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8523358271) (lf 9371810779537410097204) (lf 8523358271) (lf 8523358271)) (node (lf 876645) (lf 855787292420718600) (lf 876645) (lf 876645)) (node (lf 3244301) (lf 1540256) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335443) (lf 3490077) (lf 6494001601647080685604) (lf 1335443)) (node (lf 1008911880453079192) (lf 9297870661063897497616) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 175926222979120) (lf 109964048269376) (lf 175926222979120) (lf 175926222979120)) (node (lf 7315726437) (lf 6493920523659648335884) (lf 7315726437) (lf 7315726437))) (node (node (lf 110512261177481) (lf 3375457) (lf 8560081975002093977638) (lf 110512261177481)) (node (lf 128105521160357) (lf 8264898033328603856920) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560226109437932765320) (lf 950360685572194312) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726091) (lf 101164465455116) (lf 15906726091) (lf 15906726091))) (node (node (lf 79724190736521) (lf 810737553325326360) (lf 1044938479454978096) (lf 79724190736521)) (node (lf 11879653521) (lf 954868679756480540) (lf 11879653521) (lf 11879653521)) (node (lf 134704738771141) (lf 14161330214) (lf 134704738771141) (lf 134704738771141)) (node (lf 1085498367919390896) (lf 6789167512429386874900) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10671546503) (lf 13087801408) (lf 1062977068025610344) (lf 10671546503)) (node (lf 3825639465) (lf 8265096195010743402526) (lf 3825639465) (lf 3825639465)) (node (lf 1810587) (lf 846758102933078024) (lf 1810587) (lf 1810587)) (node (lf 2056435) (lf 792727003643379754) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221568645) (lf 3195179) (lf 9002776810074652622884) (lf 13221568645)) (node (lf 125906229469349) (lf 9371756716550672252944) (lf 125906229469349) (lf 125906229469349)) (node (lf 869298094524989600) (lf 9371873836529263165504) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15906676901) (lf 1044923083876270092) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476787339) (lf 3162479) (lf 114360350015526) (lf 11476787339)) (node (lf 3288686605) (lf 8265006119719660945432) (lf 3288686605) (lf 3288686605)) (node (lf 131405666967751) (lf 1062972117002059788) (lf 131405666967751) (lf 131405666967751)) (node (lf 138554371817700) (lf 134149814779916) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 97317584773257) (lf 109962102112284) (lf 134152230699056) (lf 97317584773257)) (node (lf 31339638579237) (lf 1008919572671741980) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038938879508502) (lf 1044951123972915250) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 112434676543674628493180980) (lf 7674647256766074994708) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 101715094446217) (lf 14228676692) (lf 8781695128555888640080) (lf 101715094446217)) (node (lf 12953526441) (lf 7600923341861002149928) (lf 12953526441) (lf 12953526441)) (node (lf 6241820701) (lf 6272631650169745866760) (lf 6241820701) (lf 6241820701)) (node (lf 1139548161054703804) (lf 1062946279820984368) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 11208302727) (lf 3440961) (lf 7674674287159932289060) (lf 11208302727)) (node (lf 31338833174565) (lf 9298086833846011674640) (lf 31338833174565) (lf 31338833174565)) (node (lf 954873085387358340) (lf 8265096218100487585864) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577781927) (lf 90169349013516) (lf 16577781927) (lf 16577781927))) (node (node (lf 9961593089371192508422) (lf 3219847) (lf 882808892466692138) (lf 9961593089371192508422)) (node (lf 16040468647) (lf 8265096191712208519192) (lf 16040468647) (lf 16040468647)) (node (lf 53331750363153) (lf 1062972117538930708) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040943823) (lf 846770197963816974) (lf 16040943823) (lf 16040943823))) (node (node (lf 7748434236364146507923) (lf 878300893987373086) (lf 134152364916786) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 9371702681051725103134) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 127557510332520) (lf 1777753) (lf 1777753)) (node (lf 134705544077493) (lf 8707745989688981749780) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1302683) (lf 1135039058432458864) (lf 1302683) (lf 1302683)) (node (lf 1126004373065187498) (lf 9298167911833444024360) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 12986944728738600517712) (lf 6567833598545164107784) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162371) (lf 882806692772347960) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79791760605864921497911300) (lf 3408207) (lf 107763145932836) (lf 79791760605864921497911300)) (node (lf 57728186064937) (lf 1143997876691763224) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729796874309) (lf 9298167932724164952142) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175145189) (lf 846773496364531724) (lf 16175145189) (lf 16175145189))) (node (node (lf 1187857) (lf 107212047613968) (lf 8560090987698906873904) (lf 1187857)) (node (lf 1071961176731369614) (lf 810740295393411100) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1008921229322158224) (lf 122608164306980) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13577312605488510795824) (lf 855771900063236116) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 117110136316053) (lf 1134999476013858856) (lf 9003074058645175894072) (lf 117110136316053)) (node (lf 9002839869819446395028) (lf 9371810767442782191646) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777817) (lf 5460866824533992112136) (lf 1777817) (lf 1777817)) (node (lf 135256306679992) (lf 882795697656070180) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 8191210140627843104918) (lf 9371630615761105649680) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575583) (lf 113261777895476) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 1062952875280138248) (lf 1925349) (lf 1925349)) (node (lf 3293455) (lf 1044942876427747396) (lf 3293455) (lf 3293455)))))))
set_option maxRecDepth 524288 in
private def p37252 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x137c2ef534387fe47929a0c5c70a554cfe47688eb25854ade2dd92b6a67b03b411252eb90b6218447688a91046229c97581f2a4ab142c92a533ba56e064445581f3105b2194416533987da3fda99bc5b10f81215646d8854a66b16ec2b492b703564cce451933191b62052997c76b0ece186a996c3df25794cae47288e30f554ca63c592b0a64f1e5c3e0532590b6218447688a91046229c0f985870bc149ee93d81f2a5630fdc95892c2a4ef49dc475532390b6105a98fc5d9263d4c8626f900aa63f10248f253018b9e16ec980531d8bb24c6e2049264a633175c20381ff0b621f5a96dd2db10451e6e3cd87990c354c5e0208183262b006406b53138a1e1e6439753118c661a4290dc50b24354c3e476882323cd4bbe2eb92eea61b142c295530b8b72172c42d889f11c2106c2f186f90f554c2631986b8a60f142c29353059152229a981c69b0e0a4972980c56925aa178297fc19303554bf60f492fba50a204a97cc1d3032249ac0f952f7a3de06aa97ac5d7081e1b643ed40ad833e11c42ae40ab8156001c05652f38f3a175c20787d6a5e317143e052ef881e1f6a944c67f25114bb641188ed10b6106a3f3c6550c661f9a975c5350bc14ba60de916ca5cf1d143a992e58dba1b8430d52e38e8e1d5430d52e18db21f52947c1690da3142494746cd8d9a1b4430d52df8b96477444f88ed1046476a96ec57f03914a562e79294a5b723b444f52958bc2227c476882311d64a5294ec5cf25394b662e092aaa52f170494b52b58ba64ad20eec1dd01c607f294cc5650a124a6296bd1dd25ab1064969c8a711522182960c5b725814b462bd86890f094b3e1fe8438a59b227c965c8ed11d54b263c591dd113e4b1e47688eb25794b163c592c38b9e1d941fb87cca58305b494f52bf87ee3ff295ec5cf0eca0fec3e652bb8576186a94bc3f9252d4ae63448720a56f15a42f052b58ae2170c2f752b38f9a4ac647588ed255f216c20c52ad87f2174494ec5b924de4a74471853311ca22842f052ab8eca0fdc94e52918ba64a42954c46d09454a9e47288e2a54b239c446851aa547223c45488e90f51223646d888ca54316fc94fc5090ac2146c33991dca53b173c3c5926f0f9a4a6e47188e511dd4a6628d81ab1117222c4728812a52f173c3c5926f11c6239441288ef252b07cc29e87cca5271e743b485d708021f5a948c57725054a3e28d888d11b620740f4528d8caa1f52945c7a90bc247f68fe88e2a5131da42eb86750c361e6c36687d4a50f1d0c3a6861a905722a4415528591ca206a941c5c50bdd4a062ad8780a4ff01bc08d527d87ea479c93dc41924f3208c93bc8ed10b549d63ce9273881649c62eb87690fad49be3c587a8a4db074c8f3926b83d249a6411926791da2062932c19923c912b625685b28d83174c36052638ed21d5c930c5710f0120d603f8661906a23743f5465f8cc2197c2ae406b84621984035525f8082035a92ec6330d75496e09180cea4b31edc31d86be81b318ec3e040d581aa002406c52578ab6072a2f4c5450a8e17a292ac5c30a55494e2bd868f0f05115622184548f67010406b87b307e1494672a80d6a49f08d41ad872b067521be44e886e905f48b4417524d8f6e0fc2925c28d04b149260ad92478082060a922c4710045490e221851508a5371e11a8dc691af15bc2ae47e78e0a1a42035c06b04b11a9602486a48f0f1f9c46b477f8efe151c3c35241908e22e646c88b8a47f078c0f08022a47b0ff41ee47f591be1fd23efc7df000948ee0f083e091a318fc35c47e18fc2234439e47b38f761ecc72a5227a44e0c6a91cd2290d7d48de221862d0a2a1152425c22f008e0dc412648178ade14aa3f4c8dd10951f1e3f488168f7f1efc2ce87c680cf019c2ae4465888e119291ac06b0ab91cfe22184550e7e48ce43688d39186234a918c7250fc721b43f188d30e7948be1178043048948b646e8834a45708bc0258645049522ce2fd87e7116548a634e869f0b65489e41a88dd10894896117872b0c860934005833aa44720dc41fc8df107d48863db86b8a43f111c025864508c14876223804b0c8a118a90dc5710a5920f646e883ca4331a8435d484d91be21323fbc7f710d723644355217845e012c32282488d83170c2b685ec8d7b1af42ff86c0a42b08ac02a8250a42723b44115211a0de0d447a8520f80a2193412845e98ba617a43ea85ad098921e64658878a41b174c2ba84f70bd93726134825d1b91482e2e985770bdd47d62ea91f4a41302e40674493892612242ae52078f421e7c30d5205a3d20814252c1dd0045127e2528545093d1a9622385250c821192351c6a50d4616ca901c57d039548062be81cc8ce72284338c8e5111517d633985f50ce147fe40d91fd91ca22827bfcf7f052e3ee28fdce2d052e38ca8fcc3b702fe072a29bc53d0a6e1f328fbc5d309d247d623684caa3e71e743ec51f185e20f8a8f7c82311da20428f6c7cd07bf20ac45488f4839f1aa42d941c5839e15240e243dd87be16c41ee51eb8c961a6436551e9833a076c10251e78ba2074c8f051e583be07fa8f1c5570a8e028425051e187ea476a8efc6ef0dd6467a8eec5cb0ac216dc2f051db832a07ca8ecc5cb09c615a42f251d78ad2177272ac0b7017616ca6e3c15b0675363e6e380310056363a6e3ce55004e371a8eac04101a1) (ReplayFast.packedGroup 6 0x16fc94748db8b964baa39fc62d0e7d23661a192309197176490248c58b6e4a7a461c5c1269922fe2ea9354917b172c9a240ad8bb202b2458c62908a922be118924a915b099c6e448a984de483a3e9c57323f107d62e881f48bcb172c2f24335845a0cd2128c22904a10ade11582b688a3110c22844538886114a227c443089d12e62e684b88a37142428d45178a12145a28ec5090a39178e2e585e28f9b173c3e641f18ba207c20fbc5d103ed1f3e2e787ce8f97173c3e544bd8b9e1f4a25dc5cd097912de2e684b68477173425d4227844e08ea439c8a910e5202e454880a903f22a440f47ef91b21fba44bc8df112d21a646f88689063237c41848099196202244ac8db1129210e472884290b32164462489d90b222f2444c859111121c642c88708fff22743ff47f1913a1fc2407c8c3101d17ee46e85fa88d7237423547df91ba1f7a44dc8dd117d1fe646e87f88bf722b42fd4899916217ea44bc8af0bf5165644d85948a7f225c29f4895912a14fa439c8990a7d11ae439846a8bbb172c2ee41f38ba207caa08c5690bbf172c2ef435b86b61cac0ae833aa81f06640ff47d18b9e1f428f0c5d123c14df62e3937ca51b175c94652658bb2499291bc037246d48961b09224a3e7175c8f9424d845e0932125c22f04951176223845c88c7111c231472f8a1e1cba0afc51102bd091e1178246849308bc1244245845e091212cc23104b117c62e985f08bdf174c2f745ed8ba617b22f5c5d30bd514be285852e8a53142c294452d8a1614b2257c44b095d117e223845e88c3111c23044c78baa131a2f9c5d30be511de22484768993175426444c58baa1312265c5d5099513362ea84cc8fbb175c3ee47d58bae1f523ecc5d70fb10cee11a833a8407176410141fd8bb207f28f2c5d923c907fe2ec81fe8403176410047d78bae1f5a3edc5d70fb549c63c89270a6271db498951e98bb247a2a06c6650efd4d463c0877f272e1d9c9a842058bb20812a05c1f10b2212e2a04c46d09da128a8ebc1930ad2172c0d6933323ad501e2bd94058d121df29c7c03901454df62858759271d4a363b7928ca54b0d3c1a8905a83bb17640ee48ed8e724a92411c82311da4df2a01c5d30af613d42f953938b960e9c9c953f78e724fdaa00c1d326594a9628485c125494ffe44788e8a7fb074c0f453fb8f1617043d4528b8b964a2a952c7a902de4a929fcc76907761e043c2874725114ade2e592b6a7ef170436853f583324d6a2f0c5cb0bc14fce2ac84a2a7e34bf40d353ef864e08929f6c20b0391238e47288e30f514fae2e8819103e54d1e1179346a7d31d443c0527782c24c3220bd277082d4f9e3ca87930c3521de46d8876a7574eac3bf53e5a666069a9efc61b250e1d9c3be48658d6a4f7a410c86510414f8e2e2936aa7c317149e853df8d66186a9eec1d323b54f563c893d491d723b42e788eb0f994a0e2e99282a7ab175c36c93d4a5c3175c97053db8d361aea94ad2950a6a14cc8f653d98ea24f5e1dd877e8a5715cc29553d5881e1f6228cc5090a314f4e2ec85c50af2082c2f745278a4e115c35d538d82ce4e7c20f4815a71a20529e8c5d30bde17ac9e7c4fb04354f360b49298a79701dc08e53778ba24dda9e4d28510b94e1e2df9386a78f11a424353c591da208c8ed53c382c24d062b89340a783171c0d753bf87ea4eca9dec3a3062a10729ddc22f06f54ee63c286590ab94ede3b48780a74f05bc0f447e586f64e9c1be46d182de1b42002c005113a1f929dac3a308394e663cb9398a76716ec0e9933b8ba24cea295c75d0a554ec6319861aa75f06440d553ad87f21062987d30f113d4e662059398a7571c143df51db8ba20fec8ed53a98a12058428d481b9142239440d81eaa74f011c12453a5a50a20129c6c8db2719223e454888e901b2194406487d91da21f20d7c79707da1d443e041a7835e14d40d3531b8ba6082c98d53a3a596231a9ccc5d727314e862c9858503d14e7e0d5939da662217a9a0c50b26814e6e29a853307314e6636c87d89193232c46452818a924a029cbc76b0cea1df29cac55d0efa1a2423b539383264cd2939c79724e54e463cb840d24e14e3e22b8526a71b217c20f48178a16171c3ae8816a7170eec3a887bf27161e029a0c74f26814e261d18418a67b17648f2933d04094d7e2b2935e8a57142c2e3852a81c706642ec820703fa07340e480e327114e2e35a86b3265d4e260ba8086914f229c4548861083d4e1e0b481e8a4f7174493d53858a1614aa8f6c5cf23d94ace2e792b2a70706040bc8022a7030c9421b537f8e92186a9aec5cb0b721e2c9ae537d903207aa9bdc81f115223a28f6d1ed03e54de62ce859f07c14dde0f99279a4f210729bad2770835021e047808700454dce197843ea6e300e4069485391da214a9b7c469112723b4449853ea6db164c95e536b8ba613d42ba85ea90c72194431536991e6220e4658882a6cf16440f5536580ea06b29b1c75d0b8e1f029b0c319083d4d7e0b481aaa65b17441fd932ca6bb1f3496685e0a6b7176420691e48a5705fc29545dd8ace13742ee53598cb61a429abc4df00ea381a9aac4f309954d4e3c592bca6a319fc9a4861aa69f0fac993534d82ce07a29a5c07503514d2635987950f794d1e31c8246a4cf07a493388eaa68717649a1532d8f164cb48ed53458ace)) (q (ReplayFast.packedGroup 6 0x1fc445d558f8326551aac6c4c10a05562e0b78f08ab131e5c1f055878d8a1f42ac2c1e10675509e0cf9426ab0703b4100558182d21594abfc1d325ed51c61fe843aa63351c42f785470a924c62abec57509ee128aa38c59f0b3a101ca3884070fad55ee0b38f08a6df17349b755798aea13dc2f9453f8b9a11a429f557782d23c229e6c5bf03264f329f5c1d327d54a660b69298aaeb183c35d547588d251d2951d2a30a353a1674282c3219955ce34684f9093d55c62a485eeaad755acab99571219155ce15e82c91cd955c61618e7eaad7411cab59034aadf0af416590e4aadb0b14890556b857e394273bc2bd059239daab4c1570341559e02395658c860932a9cd53903554bde0c892f727d551d603a9474aac716142f052cd8fa24b342ef4497892e122c2ae46598cb2195c2ae55618b6e146a563c5610aca158c563552b8c6a54aaaafd1af229a0d1c83b553f8eca54fc2ef555d8c7e0932aadc3fb182155669ff926eaaaf037470752998b7a4a62aaac4ef0be1554e2ba85eeaaa3120c8024e0f9c1e36540868ecaaa9f138c2f153fd8b764ff2aa6c3f5032a239420c554b8d120ed4968877f0aae1d5425195050935552641193dcaa8f059c6e455458eb61efa97ac76925e9543e0b3950eaa874cc49af5541a5fa06a2a9fc8eb113d063633a877e830f06340058186aa7b05a46e4553ba4264f72a9cd33111464772a46d48d097554de2bd868909354a660c987392531547e2df951f23b954d60b485bf07f6237aa72c5c50aee5392a99d1ef27b954c60b383a11b9154be02180ce817f02fc011552d8ea21dfaa95c6330f7d54a61948436aa4f03ec26655258f1623b244bc8970cdd548e35088d0aa4305a42df92b72a3f228494293fcaa3b13bc36d8720a5330e8494c551b876a54661f494f6aa2f166c2f5551587de1d4421b9513aa121efaa88d3310351543e1d081aaaa1b4db444f550b80be4e3aa84c7130efd541e1fe83e0aa0b00fc2325503889616caa80c3b1056153fe195843688031004a7ec6d923e553ee03b811aa9f31a8435f54f7864a53d61fe8436a9e716dc2ef52dba5b64772a78c731269d0f7e1ef87d0a9cb1e443b492710faa10a421293b70f0a1f0c3a687430caa5392a77c6870efd53b620286e30fb54f1633d928691e306440b683a103564a644088587278921e642b8855105623c443c54eb80860932a74c2530555539e31d94e58d36186aa42c0dd290a08eaa71c68f0f09538615d83e2a9bf03740f854dd863a10daa6dc2490cb6001c12c54d984e6445aa6bc07323ad535689385151e71534e98693070f7a05f499254d18d8a1e2c96594810f9e036c1f98202a99f074c0f954cd88ee1572a65c16f1ead53260ca93530eca22544785489a91207c2a63c5c5035d47fe8ff85e0a98b4c142f054c38db21f6aa60c46d0989508e94292a7284552fe98285e2a97b022c0cd9492a9771d9c39754b98a8e156c0e354b78c8e52d6022845ea96715fc1e194af2963156c0e454af8afe1a2c1e18784a95b1a2c1e1877ea85350a428d54ab8d161dfaa54c205294f03cc07b80228f8b1e5c1f687c4a94b1b6c45f54a384a601b2a50d2db0bbd527e04d81c4a93b1e44a4dc7690fa952662a285590395525e3b29424a4631b1491854958d0e186aa49c57f0786072aa48c64508c9523e2ad81cca91b220c452548b83320732a44c53b0971521e36284bb047614eca42c59103e1520e2368502a9034b2c43e878b0d8a1f2c29c84ba8a2f145c901547f8dc21b74943547d808a1182a3dc5cf03261d9443988f50f9551e636d84c4a6d312dc9b487caa8ef4be41595475832203740d48881a6622202a39c0b501a551c62ad81fea8df1a2c1dc877e890f11a406e888110ee121aa0ac16d282a51ba28bc57b0ab2156c25085170f0551be2de816d0e72146aa36c74f260d51ae06d8204a8d31a3c3438460a8cf016c0525465814a518e0098182a8c31d5c1dc8780a8bf1e743eb545d91e2064c44a545b910620a29d4c731275151663c587caa8af155c3c254558b1e1f2aa29c5930f99514615c83e2a89f026422c849ca6db484c9658879a6da476a29fc53f10f2121aa26c1df0409483e00c81829103209c440920ea86f0feca1b92bca89700e40698011014949de3989276a89311b42635447a72e4f9c3e045178e62145aa22c4690971510e3358897912e22daa20c03f08bd50fe31d86b88a2f113428b543d8b8a17c2a1dc0b501ad50e62e29434a86f23d441581f6a86b15dc2f5543381e21322a18c0f1029d50be0c881d303e150b636d84c8a85716ec2f081d3113e484c0f85409813e15ec3479408a85319c445085e0a84f067401154258f161f32a11d3a10f51239e47387a8a8431904230541f8aee17caa0ec591097119ce2ef86730a35506e0ce815e9133001444c54198c6e1182a0bc56f2619505644581a8a82702e406b53f9a7f206b2a05c04b0c8a09329fcd331114617929c6c7910fa94d56983930d030211829a6c04908c14d16236849aa51f15c494751d7874e475a99ac03f264b18f423052f9807600fc294406180c21572975c59d260d4a7e31d863d0efa155c24d528f8b8617aa925c0470a5948c63b287caa41f1734a0545278a16149a902c3ab271947e62bf93f88da316fc3684dc98b964cd2472c5cb2649237e2e892f891bb) (q (ReplayFast.packedGroup 6 0x5a34654965a995f174c2aa85d90a860dc410f9677044132ae67784110ba61764655812d044132ae4198cd299530d7c6644c97906610442e985d9192e59746634c979952325c1aa8ccb195616942d18caf19ca0b241f382d719cd325e6658ceb0822594c0968c96999732ac2d285a306ca0d5c1f04cab906632ac1b28cd119560d5c1b285a50b46332617683e4995720cc65a8cab05c23322655c833196a333465582c305aa332a666c83305c232d265ec725066932d665a8cbd199233d415f82ed19e532f616482c3199a0bb46914cb5995632d465882bd05da32ca64bccbd192e33fa419c83319e333bc654c4112d21325e1648d32906733bc6b988331ada0f2469a8cc5057e34aa419ccef082259c467784112ca610446778d731ada33c464b833d0ba615542ec854301fe087c0d181cb06ea33146bd8d13195218bc0188833044d33c62d285a319e2594c09f965b06be5a5264bcd6d1ae6104464b8cf105b6355c689825f1a4133c62e985550bb2150c1b89674992f10442e985d92d26087cb4c8cf1052a325ab4cc5550a860dc4b4b81caad275a4c69a56978c725a5ab2dc5d30aaa17642a1965aad2f0a84b43c03d04910a5614a9686ad2b0b541f25675843e59c40e54d73998a35ccb2fcd6f244334d42098d569067013cb4a88329ae71044b2980ff027e35b4b2f8d570062104419e8ca904ee013cb3a807b0fda20c411382cf05861874312862f1aee34ac6b98d7b0d421c4c91056758ba61764b3a56958fe201eab2fcd130822174c2aa85d90a86597a67dc6911943181c35d4c998e260cc264bcca1192e33d413b8c98992f09f41388c96994334bc67d827319415a4e6ab827f1ae55a461dd9680ad1f06f410f568d824e594ab45c2210266072ab44c60b04ae008a68cc65b04b1345602f805b05f933c66788d2f19ea097c68a4cf1ad1233c41388d18ad13099412e8cfaad0f196cb42c05f04b15a0e25991eaad03174c2ec821eacff00ec053567d809e01fa417c82f2cd159ee2b38c22acf316ec2b395d2acef049c0e556758346087ab39c0512cc959c62e985d9027e0882b37c6f12cdb192c336566b81fe0342b34c0552cc9599e02a8250accb1944128566380aa1934128566183a616ec0f3565f86e2596ab2ec3bb043d596e0e5821eacb3178c2f285830a6212e2b2bc689094559563c287810cea4b8aa79c56129e5594e2e985d9044159463b2856126b9593e128866d2c9b227441d564b8af217bab24c57f0f09591e1a590748fef00cc22887f70199591690f8461007e0acab21c491243d590643887f2ab07100cac1563f88d2134425c5583841a560a21ac323042610d2b1ec72b067558ee01c9639823e51cab1bcc5909a2319ab1ac34b0682410ab19d63306960d0482a5633a0c60d148a2563189a6315a629c4d709ba314ab17cf091f0e0d2c7f456139ec642141a59176a8db01740d996128da715c42e3946c88e71b4c23984c4892b125431b803f08c558b62b384d10bbd02f60ac80bd004558ae2b385e4ac534b542f056279cfe411c1679120ac4b1a1c3c156238f06072cb10c03f0c6e1254230561f8d42587631f86baac37010c06b561991922292b0bc00d0036035aaf3c00d0036033a6e7c63d0c821efa6decdcf04ea09a41408dbc9b9f579c13d82631b9d5856b0a9124abcf579c6e05615a0ee0b247575613807602a2affd5ff20ed584683682c31d4957d6b0895f51cda0b1472855f5858e57d2b08cea920e20b0c872560f858e4662b06c63f0f7d582e0038013030953761d894dcaa530ec4a945609803a003c06b5607807a581631f82488ce715843395603901a22aab00c20903fd57fe75795fd858643aaafdc217250557e63218246abef41b475282c9223957d61679034abe7441c88b834306820cfc89f8f392ace413a845d03f21160b0482655f1868e3dbaaf7d04f1cbe0b3484655eda02e0b1c7d855eb867e3e1aaf4c0950116008aaf3c26f203d451e7ee833f1ef9415e14c8244a063441c82c82cb22b93cee79d903122020af482a503185820b148214f438032062a79dd0d1218a0b2c8184f0f9e763d0c82b834f1e1d3d0e1a6834b1e853cee8a38f3b06a24142af2d5e51c9a0af473d55e585860afc82155e39cd243141649030abc318fc12341ed8082062a0f2c1e50b0e07b2aefc9f509c62b523acc5c70d6a1d643de55dd81aa3912aedc04528e5576606a8eaeabaf011c29755d5808e012c29455d3aa1a1782898d13102763a1aae8c3f327650e5e114822d072d573e3588c06ab9b19e436a87208ba320a444188270ba2037423488950b1212e2ae5c58f096d5726a008a82ab834c1cae0930cab8f10bc2f755c583be0872ae1d30d260e056cae0c049030556fe2ce859f07c50f7e1fd83df27b956f627c868d094556ee12a8662905720ac9ee55b98956008aadbc4cb099215642d78204ab6b1a7c25755b38ade128aad8c041008a14a2252c633055d0396ace82030402067c252409181ca03ac01140898122022401155af80865572ad6d40b055d56ae2b485e0ab5344c40868eb8ab4f06540e983fb25b607caad2c20d07fe10eaad1c1df040156862a48559094155ce04f9572ab3f1d949ae559d83b606740ff559b8e722312a14c5b72851506e0ed941aab330ffc1005597833a4d0aacac1912a8d564e336807f2b23) (ReplayFast.packedGroup 6 0x56cbaec047031535ce0248d72aeb70c3c20d5759859e3efababc4dd0bc920ee42c883aaeab53144305753808e0912ba8cdbb1f0e09847ce41e182ea0782ba7c831044d5d360a3815101b6133c25c574b90ba4a149d05749a61e4772ba3c2672ce55d161838aa4ae87104c7db5741862a1c02b9fcb1702da2d12b9ec23504660f72b9dcdcf08c9529607894a48faf16743eb5739881647cab9bc2fb05fe01960328258ae6b18f431d9306ae6701040c24885910a20b40f857318b3a4b82b74c5570a8e1a34b74572fab9e405a9e4c6ad2cb60b1c16690c6a54716f4951522388364f240f550cda4460ada0f0c1e121995cb62c181eaae5702540bd81c4ae530fd49bbc19526ed5c9e2fd88ceae4b180c011572390c6106ab90c307061a0c3c515571f861a106ab8ec0cb03d55c6e187841eae331ac43d352eda5da07ca2f4c5e90dae13bc2cd859d098a155c3ea5717853a48bab8ac5b90bc15c4e18786fe897f12fc2ae5711832207c2b87c4f90e455c3618a841eae170c4c20e57098c7a1172b54c46d09da5aa2b83d14f1eba0d1483e475b8eb61d2c30d5279a4f207d2b82c57509d217aab81c3e32e031aa425756ff8d861f6aa7ec40b29f949562b69254adfb15d423684e9093949162249244adf71e5c90c83e2adf315b4ad89420adef18f4319849aaaab217c20e45e98dae13bcaaa85e90bd55bd627886c0a54705b495156f3857a41dab78c19524f55bbe114805110695bb6183841ea65721742c9932a909b20dc4268334800b001441c56eb89da47d2b74c09f09455b9e03c81aca283416c8a083451e8d5b9632f8258adc74b2c3e856e180965242b6fcdcf08b95b76023824aadb718ec90c56d989da50c2b6bc0472ab95b5630286130d7550862b6925528424882a83c7972a0d55d63009574a833123ca0c56d38c8a212ab68c15b06b20ceab67c15b07c15b3606e84b8ad97016c05156c7ad8e3f92b64c64319695b1e78281a51b6d45f688891790de245f2b62c33f1e81150e2a185b2ad8718ec31e852ead830c9421f447581e211d289dc3fb22755afe3618300ad7b03c48fa56bba456127ab5cc643049550ce27986db28655ade32294eaad6b23849659352ad4708e483b54c389d65a8a3b6c76d2985520e2509483093d039e23680e6ad671324266846d0a0d5ac611783788a4f15bc293423f847e0e0ab57c57509d24aa297bc30d083d4b1e1fc927b0b264aca89dc19303564bdc4088593258d43d6224850d0ab9433619b96aea117422c86682cb057a43d2866d13b058a4332b57c19702bd52c62a394b0ac8f591c12c54a388e2528ab56d5e1048e190c3de56aba236448c28a8f2cad53128c24e894b8c6e1192042c05b0072029a041c9491296008a000c08300020212b53c4092b4555c610082030b3e55c2b52c0f1289313b4a2456a38db647d22f6c4f10bda15142a484c70b5e07f2306c60d046208cc30986e505f55a262dd95d2a82b1594a0a550f8326543aa1bc195286d4a7e319929eac8f08c4b44563798a658dab18c4d72c6119ce2db8672aadb0d3cb235515857a55b2a30c3b52a29513e2b7944e88d715c4a304445888a11aa94bc1d3252d5a662eb9698ad430fbcb494d738c8235ca668c28f19a158060cc9600ac3702e4b0d5057807a415aafdc577276d22c601988b0a68706649a152218ada4882ae5c5792bf54c661089318aacf0ddcab3537d8ade4df2989c33926255396a729290ab731b14ae587ceaa3f05bca8f52958f160fe494a44758996132423a95b88e07177426e88a511921c0ab4fc21725694d0e10493428edb1dbc3b6879b0d9a1f6246bc50b11ad4fde9fb859311d95a760ef81fcad37081c0cc81cd03ba021ab4cc50d089215fc3b4855cad2b101493856938ea21efab48d691138d4a8e39c92a2a7ff4ffc28d56918d6227128dfc56d0b864c1a8dec44b089213c47a5c0f1098d3c668de91290dda46fa6f2cf0f1e960cfc78c4dd3853209226dec5b10f8522b66de8de5115a40a41398dd2ab4356849005611ac224382b46c7cd2d1714f40f9568187aa16cab3bd67521b60b2c8635675857a0b1488856718f2e1f0ab2fc7970b6559764dd84d11369596e73e8e99058239aa6f2cdbd1bca4124130909eaa6f111c2249536aca70a6c65f550b8ae214a2a4ac3c125b94d160b785bf24d912ae3a8857f07764eda073c0e70956131a99dc4eb268948862e185289ae714942314d6f8cfa525246ec56511b91eb618886fe8f4f1e9c2c287ac8dff1ac437f4d35ad2e1e0a699d50d2c55349e17582ac9a4b54342f14d238b0a164c99d4ccb9a66332c6924d21866e0f8267fc0070022034a679cbc907f62d4a678c04519d718f42324ce78daa1b3c30d4ce587f6311a662c35f07c115562aa8d6c91530bd415845a3846a08cc1f245558b4610442e985d9198a33c491085a3082233bc69a8d6f2d020f242aa8d2b06e20af46894229845222a2662ccc519dd334eb4a83e099a304d4a854ccd826e033a665c2bd19fd33263698184998f010cb024cc58272088265fc639196b010c12445558ba615542ec85432d160722659c133044132be45391dc995732ac65982c5197d32ae16182cf1a4d325e6588cf3058e3422419cd2b058633122d1c83319a632ac6778c97106610442d1965e995334bc1668d528b4716942d18cb5195e)))) (q (q (ReplayFast.packedGroup 6 0x4bca3ccd2890f32526aa3fc6dd29354e363b4947f271961361e19252b0970eec96e5453afda227a985d30b292d14de42d853711b64b2c29994528caf1f043bf87810cae4f9ac24c3a52561611e8d59845a0ee610e16290eab08315a4a875377873a4ddac1fc5c325f25082c1ec755307718cc3bf57439fd65d0c7ed56c3ad8614bc986856f28f91d063168740b07312042285837891e1172919c5790be51d0628a924324661d023f1c5150fc6490a273c6eb0966139ac1ac54900d160ce09e80d4b063181c348482f86ca091a034c06b04b201a42ae4227905e089a8a5c0110012029a83ad14b1e2641d41a49052a297452c79e83471ea9452e1a88345229560be7e28ed502063912c16c4b314a51c9e393872d070160ae3178351006a089a420c0df0ffe2102c14c625044d609e7fb8ffd08463f1297fc3a525fd60961079578b04713dcc10c5750bd5607e10a964aa6cb15ac9b2556182c25582c0ec2172c9517b627885ecaf03093c18040e98336081c07481fc82e305c4bc084548e7f1454392873eb037606c1a583452291606e7a6833f1e89606613082732141605e78483451fb16056c0794830a0d604e83b8f57068a4532c08ce0309064652069c01d001e034a1b1c3631b8d603e2bd85770a0d603625484ccb0171bc437b91d0b013227cc03c6c52fd960162db85bb1669600e0e992deb003170463a5641a50a22842f15603ac0604620e4d64108a102f62bf83c1039a072402d803b01795c967ce83911fb1092e117972504955ffe01e97fd8c72092abfdd49f0136212c15557f98a22142c0c5537f880610f23acc5c70eb24dfc3de56dd86ee5b72bfbc04f004e040403f57f58c3e193424286f50cd95fce31197e304515fc615181c101455f96318883110d25f9411354cd89b2516aa44d4cd291147c60ef879d23e24bba662c37119894e162b99384afdf5e746a248eb8f160fe40e992ed083614f447557ed90fa4b2c11d541d8ed61d9c30d928728395fae350869d07c55fa62bf8780af5b542c3b0562786da5ae2830d04520c209a48104f119e220d2483254cda99a589c1648ea8a99b0b3c1658e7ea91341c4bd6962691bf197ca6643998eca0e62466cce70e3517960b388de8b0721f49099488896f231c466887d260a178c2f285830a6212dabe0c5c70f221ef27b7cf6f23060d2c848548582b2060aa2ac50b0a1e1d8229cc68f01425aba11dc4bb047614e4a2a45ed81de17b4107859b0b3e131c2ac81fc910b1364a42889f2f822212bf3c00b000e0cec3048258afcb05b422957e3906e5f864348450afbf009c30f97dd89061142bedc0ff2f0a30942708c48afb305bc71257d787825922beac5c70e9e4d3a9bac3f726ea4b12be9c3f5032a5f460e992ecaf9f13eca0f57cd8776038e07181db2d355f2e3b494aeaf930c64453954eaf8f16ec2f057c582d2237aa76c76929d95f0e1ce84148a2f06e40db81b10a2d521643e9213290953ee18994fa910b178c2f285831109516e2dc85e283ef07dc44f945aadd335bc3c254a3811a528a2f6c20f0bd94a7e2bd929eaac31584ab0411f89f25ba2042c11f01094e569cb9394aa9715ecaa554d38b8e534a94ac5b9252957ce19e95f28ba313542e854c98b9e5322478c56511e15ede1b0872b0ec1515e2a29456af2f0c94bc756cd832a5e5aa2dc0dd09b25edc2f285870b0614c40fa945b2d99221629a8884af83161c2f1488581ba221411d57bf8dc61f6abdec39d08315c8eb9188aa9a4b138c69257bb8cfe1e0abdcc3070752107abdbc4d90bc607dc44f52c7873a4b1abdac16d0ce555361ce954c8fb7102c3ed571389ae5c4a471d27b0832164c471885caac71a2c3c248eb91d6216a3e7d21325961f3c3e885932d154c2e965930a91cb190c3b0453787f2216c43088e525964c14ab18536af670e6c3c157b18f165ebe1ce92b08e07199c38157ad859a3942bd5c76b0f095ea644f85e2af4f35bc15957a5808e0932bd1c25505615e8633d8784af3f18ec3b04ee38f161eaa70bce17021a3b8abcec5110a1e0ceab93d7270e7556e63e885392b715e6e3b493b72f331df4bc9c68b07895de62b483a52a994206bbc9081184d5de626e9778847f0ec411f54d780e65e4a8f6c4e329ad348e2b4819107f61d94ae98d230b0e47b2bcbc76523d95e56344849ea3af01e48eb5793874e06b2a0ec67f0efd07de43e921301ba07dc0fa853b28395e462b49714af1f0ed421b577d876e5df2bc5c0a10395039e27680e68d031a04bc5578d80864822bc5c6770c35540e2869502adc75b8c44f4c21948213646105785af0a29042718c26af13410484682c71cbd5e1e26f84d114895e1626f84dd14955e0e2dc926ead6308d4b584a47949a14ac52351fda3fa1eaabc0c80f10d95dfe35887aaaefb0284901577b80de072aa7fc3bf29fd4fe626f807527f1521e06e9486aecb21a445b548581ba521429d84baacc30ff4b7d548981ba522285ec13b02721c8a840c4dd2ec93816702908104c242f28ffc5bb23fe5982bbcc4d718415cae1db972aaeef0bdc157577580921272bb9d68916315dc611c9066a91f151ca475451a47e5144011576f82d2146abb6c00d003e060abb5c8951145162e2c58894aed34c34297856f243d5d9e26e8c1eaecb134461d57639f0e09747ce5761a5665d2eba58418aebf) (q (ReplayFast.packedGroup 6 0xdcc35f97698c1e1d82806c2c72dc2009c03790012ed2190c1b9882f30d257e4b63900d2da6096c14286231f2e1934028866f2b220202bb4c2c71e0a5b8480098d720293f06a3496e10fc23e947e095ed90960dc430e863f2bd93f06c758fa31f4a51a4b708fa7004e01bc3f08ef5038a0694bf08fc12ed23ebabf0d6e11f4e3eb4bf0862906e661a4afc825b050a070ac75cfa528d25b847d380270fc20a5c4178365048a17f431c80071f56120cbf988af1f1163a628a8b34b1cf0db414b95e0b1cb5b5c124835f06d60a147e48fdb070e3e42c71d64d0cdd638631f806f31ae3fd441781c51fce637e0d298d8b1bb1facc6dd22d045163664fa80cb14ed5f8603781c51dea3ebc7d18fa7034a5da628a8ad0abdb61a40138047048a096c14281c3058e403480096d31f2e193433797e1116d070e7d68fab1f4e3e24bef84830c9a070aa34d4690c861f843ab85710e9e0934123800b2baa16742cf95ed282e0c8435e55ed87e2108cb1e83e6a8d31f84af694170ae25da42969217009651a4c6ac2970efd5da631f80472dae09241b5829b0efd5b4e8068483200157b62b896d30b8e1f84af6863f0d7a20bca8456d3aed25b4c98354179fe60b1c7d24fc18c7e0dcc3db95f90d7a1afc12d86e70c1e1d84345851331aa3eaa407c80f1c620af4716480f85920afc7b947e181aa39140b982bf1f6105ce06a98d11f3e38cc1618fb71eea18fc4258ef7005e505c3dd86bd0d7e1b9c34d8fc131b23f0c0b9921f242e012ca4884790d1a096caae85131f7a0cf41ae86210c963ecc33687250fc222da0b9cfb705863dd431f884b1dee00bc3dd86bd0d7e63647e1860f1f721454c6d8a55019648dc436880f02e60934600800b06920cec7d94173867a0d740b981531f65636e1618f751f6e18fc425921ab1b3183c37383732bf2633c3b0825b009600f434585131f7236ac7de98d58c46120c2299765aeca17d2a0bce3305863dd431f8fb7282e1edc28f95d78c1e1afaa0bc63f10963bdcaeb955d06ba0d947d98fb531aa1194a0b921eb1ab3f0c77b98d51f71575e7e195d700963ee4c6bc51514aa032c59a451f90960dccc6787612f5a147caea58d58a2a18b446c9236b1a711e405258d1b19a0354b9658cf86e65592c66d8cd059a0b1c7cf58cd9f5a0afc7df572d9c6639041608e30a76b0c4c9da458381ba074c065830d0232200c4028583250a5cb225cc4b918d1632e63481032889632620c885f318f4cc497f58c5a94e232ac61c3ab2a8d630690b852cb17f31742688c688f9f0fe43e7423b905a23dc414888301ba1b1411d55d78096575ac5ec22504420664a2658bb87ea0e94ac058b988d2135425d5453a8a653cac5bc1d325da106c29e885b10ba4b2c94293a10f99621e2dd80cb061a621ac5ac1690a3162ce2e393410e9e1b4c3de8049264962c61fc93b2b15f0834c4156e3adc64adaa2fc76928bd62b610c920aafbb170c2b68757237e5f749aa576f8c6e14b2473c5bf2edd2236446859311cd62ae0b383ab3156079440e9285266221740d38113083d62ae088810f3153107c9ced39d034d62860c098a083cf16fc0b481e6b14f1a3c8e758a58aee08442f952538ed2494a9d2d3a503c9628e1089282b14305e4a53537b8b8e16ca94ac1d3252949ae9bd93fa83eb17041fc81d311d655bc94b989102060d3c93581f4b13f15e42e285eb0e9e1b4c9a0817d31026276a0c877eb1370854948589983be066410381feb12f15fc1dd81caad3b0664103969cb12b1d8cbf4589383321024a2657cd8afe5f32c48c1d307f207ac40c92132596533c29e9424b11f0714a5884992c916236191843ca7970c249e5588b812a072ac44c7572709621eb0185e2b10b026c0e5588381da5a9aaaad3312aa9202e4058860afbb18dc3be56dd832e4b728e7c57b094546ee32196dc8faf1da43eb920aa04f188cbee4e05a376409c1378e04a37708dc13d8e049c170944b26866a9b1f382c8e7848323751f760168d8e8b63103c07d87dd0b5a16c426685590409620695a81bd24a961fe0cb817530954f969f285e0b0fb0acc158823d04a65142c3dc75128dd4b5696a92b6b0f315a495b88a32662543ab8cc10103514ffe2b185bd27fe5c62c3bc23504660f9ac3ac2a70389244e1868912b0e75c84c398bc506222892c39c3090616292ac38ce33020236aac37c4830fed61b61318226b0d761ac7ba502f858e40bac35cf9f058638caab7c3f903a61e2c95995158a7a49ea8efc1932a1e059c408881311264a142c6858103d1118e2b88462a08f411c8ef91970dd24662823d19b23421bd48d35035a06a55bca8a90c8a06b411c83882c120694a968b6907704be42e28b5cf9104d636c27a3cf47254a45aac34c29b268d551635a9544b0cf0e7493e56bb89f21a24b5d88aca74f16fc9d353f5840e4fd2c32c20b2465538e2bf83c329c5618e2dd926ca977186c9038747067252eac30c0290c42120c28a845303875d9433741b9838606e42ae482f852e20baaccc2112b31617e0cc820b2d3961762b4935ca9bb0fa41fe94dcaeff1704bbf585b8aee0ed42e283ef2d421d44c1e8656817b02f410145e58b8217929c5c57f271561661d29300b0af5d5420d54c58a665312c2ac73127f5614e20d936d10b561463c59848b09f0eac0b392f38eca0fdcbb052898ed2) (ReplayFast.packedGroup 6 0xb46d3828f0c9a36547168da5026a51cc5fc8ec49b2b369c147864d04b618a416382c105322fe46ca4da784b618a416382c11eea36ac1448da91f1619345fcd8e3242917e67fb81c3058e0b047e98bf90bf219346d38f751c663e2c02182870512633c7da8dab1f8621b419e834f068653ac77b8ec71f65369e5fc864d0bf23fdc0e182c71fa60a3c6d38297050a3e3c7178043319e3e6c436833d069e0d0ca758ef31f1a3b1e3008dc69b4f3f4c5fc864d0c96369a5fcc25b1fee18a40e182c705823f4c77a8bf91eea38cc6d480431b2a633c7e198610cde3bdc45b8371246d2fe677a8ecb03860b1c7b982851c5e2fe47634f739fa63bd47658ec505ba3dc277ac25b1dea070c1638fd3242a3dcc45d87f11f120a3c027807f01fe3e7c14280d51c593e7e06a8e2e9f13096c0e182c11fa63dd47c58173051203fcb3e8daa9ee7096c314866e9b4f3dc416f8f84851f0a3c6d382851b490a3e14782991ee13bd631497e29d9723640e182c705823f4c6ca8da9053238b47628e31807204d4a394da99eea38cc765803d2c7136566d28dab1b0236545fcc04324b52a6645d866e91b3120c01697f28fc700dc3148ec90e821f8c43786b10bf2234e45d866890db18a4016828308a221b443788d311761cec35885f483873e940e18fa317f23e9c3148fd31ee61ab41b28f9711b20a7414b829f1b5263347cf8fab1f525cb4800901491b33ebc1b28245048e001c0058047007a17f430086391dea36a47d598f9176209bc12c8f8883872fe47d38629153211e47e98f730d5a0e6c0e18e311f5e3e9446c8245048e011c01e86391dea36a4ad08fab069e0a0c0d28a949c633e5c32188d90492010ca0b41c39f4a096c5fc8fa70c522a6423c8fd31ee61ab446c8fa11f2e61a482b82851f5e3eac6d48f890c9a070c33798611c62400645b8ef5008648da7d0cfd31ee62fe47d38629153211e446c825b0d5a63347cf972d0086633c7d794eb0c723eac37b85f5116e21a47648ef531ea36a404f98d09d9300dc92148d991b20dc401b8ef497f33f4c7b986450096485c1268fa11f463b246d4828917f23e22764cfa11d923e8a7d0cfd31ee6012c322824d06ca3e92764cfd31ee6012c322921704b62a6423c86ad1d923e24142828b319a3e7c7d5972d0dee3e942fa884b11763bd43f88029034a4002764cfd31ee6012c322824d17f30e1c7d0835d1f492a667e98f7331e22a647e98f7317f20a6c7d582851f121934764861f052e096c3568fa51b52120c016844d11b23e5c7d798f7008e57b43378e31116e48de43498f491b30dc41b98ef51f5e23649214bf995323f4c7b986ad242e3e9c3148bf91f5618e4c348cbf0492505c02383731dea3ebc46c923697f33f4c7b98bf9008e09141b88fa497f33b246d48fd31ee6485c7d38483005a18a43568ef52eca505c71897df31e6002c46c95f9048e3ebc3008bf931f30d2419d8fa0b1ef3bd46d48fa3038a06941a78aa891b30dcc46c58f3a42e3e9c12298cf11b33ebc28a88d8aecb485c7d3862900865b241228faf0a2a490c7d288d986ba0d947d088d91f452a667648da91fa63dcc35698cd1f3e5cb40218fa52eca32fc90b82451f563e9c1b8836509060a0477a8fa3038a069454c57659fa63dcc35698cd2e5a010c7cf8fa5319e3ebc3138ec91b52096cc79884b06e218e43228fab1f4e120c37b976531eb00b424184530a26062c00c925eb1e73f4c7b98ec91b523bd47d498f1a43e3e9a7d4c02904b63f4c7b986ad319a5cb40218f9f1f4a633c7d786270a2a3ea4437887111761fcc80a8fa3034a23648008fa109060d747d598ef8c7253aa80ac25b050e0a7c7c48fab0c9a120c37b866c9f533f4c7b986ad319a5cb40218fa5319e48dc7d74ec99fa63dcc356803d2d2e3eac30f9015319a3e7cb9686f71f4a3ea412d82891f12193433588b5245a599cb1c8ec89f5300f4c678faf319a5cb4b4b8fab242e09147d3833d06ba0dc47d08ef50e4a00dc3f1847f1f5263b609b98d0a02b3f4c7b996971f56187c01e86ad20ae374c14c86430c8a3ebc7d396d3282e38c41ae837106ca4052b69c1352297452c067564f84c6193402a964ea6b30a449ac4e0b8c9a01447054cbd82a632f292dc0b524b540060408001009e03fca398ec89fa70b147d84f97abf2559c321956529d6096c012804b007a63bcc6698ed30d20a1414b98f11f5a3c1480096d32d8e3e5c11580b10886014404087eb0fbe054c9128fd2b1e30b1c77a8fa71f563e8c7c484832fbe069402888710fe60202c77c25b1c325cb47208e3d1b0261a414282970c5238fc7178e37090601440d281c90101505ea0b8e38b1d7145480258e58e2649727f2c64d1c1520bec70882f0fc263aca0b98ed007a0a6482b8dd3319e485c1b8835d06ca18747f282c71f5e3e9c80acef51f423e8c28a88d911613f9680090151e0a3f4c7f2803331c963b66db82c71b5163ae41787e10c7e374c6dd58e58a2a115646c84549ba700f46e9482f905e63867d882c31f0d635e2ab877cafc3043c52854698efa1d9c19d500d885a0a9464c4fc19f4a0b0c7bd482f8fc220bca0b863f1f82011cc724fc1a8d25b844178fed282e01bc3f08efd31c2639c7ed81c531bd20be7e094692dc21f84af6900d0c7e20bcbf0877f0e2661a414d8c9907de1af2bf0c63f0f6e))) (q (ReplayFast.packedGroup 6 0x1f428f1c041262a06128a5c3f92b0143d60c38f08a14b083cbe7502789f650e27dccfb90efd40561d5816d275d19062bb936b09ea1a2496885c30efe155c32050018ad64d2a440c0dd09aa11a40c8888126c93fee8f793649fa75754ab24fc9846208bc156482383a6208c8f046418936473c320950491bf48d446f47d7874a4f32202c217080a1f5a7e1c1d311b93ef6006976d28413ee69479255237e0124a0c41f383a64ff493481f2839f073c1f34fb3a95e1a2c190941d0d661b3c38d4faf87fa10f21b1c72b06c51aae2ce86aa9f571dac33a87849f530dccafc4fa58ed61d9c7d24fa78ab6478c05086a524053e9639194e70e413e8e97d81a89f430c949bf42ffa5760bfa7cfc7512a253e563a88f949f2f00eca324f95aa2610fa7c9c21326e53e2e97d935e9f1300b48134f7f8396026c1104f73802e00840d090f49deb064c1d2955526c93b2e852827521311e663b487992c913b1e01d818888bf012422f4e43842a5f3a71fc5691c7b064ca6b4e358da61d3c2e38dcf288d38be1f58e19864a51c26d9d5e12bf21efa6d4c215246536962df97c49b2b4ad49e7928e91ab13d494746cd8e8a1b3244bd33325fd210623491de8c4f013c241807f2b2217d22fcc62308fe1bbc469845088ab1a6c38486ba851f0114928422b8c6e51f20e1c0b30966210415b41739fa63e1c22a822b03860b1c16085f902e63ee471e8043319e594c3bf41738bf211540e182c11fa61914025921710960934c67833d06ba0a3c7da8fc31dee3ecc313872502e63eec46a8fbd0516225a46ac25b0dea36546d58289112f0e1c7c5417380961914126833d242e096c90f94912c8605cc23c85131b5603fc39e81a500021fc446a428f80961914126835d242e0b1c142828f112e60cc71b8e35070e38ba44bcfe11f9e0e1c7c9428fa42e0a1414d8645009609341ae828f1fa23f8c1c38f94851f485c14286451ba6012c126835d067a096cc67884b0dea225c1478ef31f363e346cac4850bea3b2c45a489784b636546d788971b5936566ca97f48bf3115411581c305821ab4a0b8fed1f6e3f6c32292171ba653ac12d829b050a36c47f88f9100a260cc7f784852fea22ec3f883871f920d7c77e8081834a00a404044558456070c16382c11fa611547bd8fed1f6e0a5c90b445588aa17e471e91fb242d17e61b294eb245e19147bf445588aa3dd471685f901a91f8e32687e29b2b636c45a45f98c3e03fc09a8123027a36947628f810166013c37a8d951f0a12cc8f585f901bd36566d28ec5090a216416f8f7090b3193413787e38cda593490a445588aa3e1a34ac6eb0ca212cc06f86cb0bf32164400445586ca17e47dc96b71c6508ae0e182c705823f4c7fb822b08aa3e1c1b285f91c6663bc7de45f986ca0a5cc34922f1c7d11567e98f8708aa08ac7fb81c3058e0b0434a8fbd1c7e3f8c2fc884b06e2180491782851f2a371c1c38fd08bf3010cc67900f1fc600b4037844d1e0607140d2834f0a2a05c47e8835d0bf105c628a862902e11a5622a802d1fee18a40e182c705821ab431c884b0fc65cb471b8e1930d2069419e837306ba390c34a8e348fc718e4425802d0c52010c65f94eb319e0a6c19e835d1f6a3bdc7e18fb3034a1a5628a817182a605c222ac22b03860b1c16084550d2a36ac6c096531b691a56b4b8fbd17f238fa22acfd31f0d08ae7fb81c3058e0b047e9822b08f2120c23f87e308aa1a541b28d95245e091401e8d809b2b0a5c14e8daa8d2b3dd47168da50d2a0a8c01c914a8fc736547ba87e31c5936566ca8e331b563eec6d3c13701a936561b890570fc63602556c573260d1156115848308f23fdc0e182c705823f4c22a8ef11b363bec70c8ef7053200f482b8135014e0d7402f8ef9070e3bca44bc387051d11567e981c308aa08ac1638e2d08fe120c1608f750d2a369423c86650072033c00880a510db52c4b2444558d5a11547cb940c8bf3486c55644558456120c23c8ff703860b1c160837308aa3f0c6dc85f91c851156115848308f2070c16382c108aa36bc7da8e370bf30a6401e96d288ab14547fb835d006e08ac23f84830c52070c16385f90fc6115471a47e381aa1a5609a813d1b6517e6115847f0906070c16382c10d5a38cc6d598ed1f7508ae7fb81c3058e0b047e985f904563dd47198043245e633c19e83711f861f8c77b422b8bf23fdc0e18695045636546d48043245e5b24124833d06e20d741b285fd10da5a146d388971fae0e1c7f348978c52110c3f18ef91df61c94326826d112d21b66ca8ff70bf236a4917836506ba0dc419e96c91d8e36bc4368db89d8f36547fb85f91b5248bc1b8833d2d923b1c46c8da69d8f17e46ca8da92d923fdc917835d06ca0b6c7638ffb1fae0e147f34ec78bf236546d496c91fee48bc19e837106ba0d94763862910da3b247e388671d971fa465e4ec79e0e21b477d4da983863fdc2fc8d950c520b1c3568da91f2e091482b82471c86001c0238d810bfa38647648867245a08a412c8e2e9b530cf41b883731c321f8c721486d8fc6366c77c872510d9369e77987e31f3536560e182c71fa638b46ca8f711b520b7c7c286291b4e11426d4c02d17f236926d3c64b0dd2234e43788d29b2b3f4c6ca88d91b4936567e981c3058e38b45fcc13501a917e631481c3058e3f4c12d85f9004a) (q (ReplayFast.packedGroup 6 0x4a244f249b9a5ea272a2e6c20b124a25149d783a5032617344e7935f10224b2c96297f313c117369d798c7137e064c1d287650b9a14242b2935f10224b2c44992c508d25fcc4dc458b91f6082c4bc858b1376184430586e725121b944e886c507ee10248db44418882107a4e8d3af1236256c4e8893106323c3c48bc565102b0e9440a92fe91f725e42c588fb2512272a47dc8fb13764c7448b892513130e949914917a522271c3c5929131a2251247dd291122e4c7447d928930a2246a4bcc58b1d9e25e44e2899f12f234cc4dd86c50aee628c301861104221adc30593190dca5a448094979933e251410892b5318e003c010801726860ffc0528185064a64348d883bf124a25e40b38169131125e648689791b353b3e0fb89c09a67272c98c899e8b1707dcc41820f13811106aa1885e83ef07dc2c584408f9f5fb4bd4458b8f9e162a4bdc0db2d391f3e4dd84d72cba62cc4e2458b9376162c4e5876925ea4e449779293138a271c361899f096e5c4a2c5c1df13761f3c4e298b3136a162cac1899e8b17159c23485cd2c56228c2ed9235124a064c4e6876507ee162ca9f47cf93761b14c57899f246a24944a2876507ee5b8a220c9bb0882258c4e284d70f9e272ca8698610bc51f3e4dd89c509ae4a4c939899f138e516c44f921323ce2512220c96303ee1104b9c89cb03ee62cc4da98b32cba34ca220c963316626d42b386c32cba176c7678441133e0c9c1fe9907236227344a28925130e177c450928525751106b1587cf113d07de4dd890d088207dc4e3897b1d9f49d44e5497b9e221e2ca1b896283ef07dc00b801d01fa24342ed89bb088e11244bd84ff0af61a24250806f1e223b3a8d9c3fd077e10da767c4470da613644df94f31156251408bc80d0196045a4bdc4d912c6037476785db044208741f58885878253da0fbc9bb121a25ec3b484d912c607dc44283f32dfd3c4606e896292f7176c4dd84d91e211106a08844112f6271c3cb81df07fe0fac1f086150042180cb7d96a1067525eea08897b138d46c61f4978e92f70ffc0ef9460888311044cf48f9b17a5a9a220d9131376243426c844723621b4cc0284411396178c44f89c507ee451a220d913139646c422386d3300a24344dd84d90bc6227c96584410eca0fdc3e84441a36226ec36386c9088e1b4cc02890d09b2178c4558863113e4b2c1fb92c3276a1e3447c86e712f610243458440a36350444e34441888e11048d891b30c46510ac89d4112722271abdbc68f01455046a0885db0a0626ec48684d92016176ca0889bb121a1364bdb92931e215edebdb85db04493c464e28f1113955ede2dc89bb121a1364bdb93430bc6227c9659911133d5046a08899f137624342dc84d925ea178c44f92cb32234b144e5590f84b20beaa08d3431376243449285b909b2504445193312a362514c208986a8c31854010879707d6518419d83e0b21b0c947d7577b82c25deabcbc3e92f2d642e1c48ef2b213199c9e3590784260f0421e5905874a54f2c81c569112d64063c591fc9e1f059c7878996a46713ec919559983be5662c7fc3192fa563f694d87aa8ebb171c223800f004214a43ae9306b1f7111c0078021244246fc3aec75d030563e68468ebd058643dac7bd29b1dc563d615f8e44a99f43ac89282c123553b0e0b48ec2a4d34884ab391be92f301d403989789037032c40d4f119376184430586e70d8a1b9428191c69e1f111c0b0816924d227426f2cde51e1e0d0c1a38f109f4308247d054a1a942533ac79c34b1f8d532623494c8939b61844a785c10b7e2732c30c5b930c163c62019600b1db267c10c890cae631da4b9858e38e724aaac6dc90d1c862712c68c9c7138a170495592b10e620e6c1d194ab12f561862dd85b730c1631e27a9536b16713e4a9b5551aaa24042c54c44713a21b4c4f449cd888e2732c46d8c7103927364ec86d313996186223800f0042007400b80830da6255abffc3af2e194ebe223800f004248848df875703054bf60e992fd275d5fce2e295038f2e540a951c56525455f160b492fea4d315c493457b783325a62bb2c3f72b3d41963ab9064aa0717640ef9502a46f032c71c50658ae648da6f2cf0f1bca0d041a29064ae4f0a84bff56d38ec24a02a9cc56102da064c1d09538ad930ed4201820d3119535e10694d6ad6f05a47ab567d9c9e39ac1628e98ac07580c2ef4dbd8b3e36f2b26c7972c9951ae0f5811703a251aab26d3790f8558e61f586bcac4f04ec06a560d81962972af6c5c50bd51a563498694a7e7011c1b88244a40318842418ec88afb48042be93f2ab73190cbdb55a585da10daad0c29d2c4d36060818d80ab03589c3be55639cfa393c15e8e6a9c6b38d422386d29f2b0ed47ca5513ae2a14cca124e358ae238d29ddc36d2c1a09223f2d3bb0fc95416b198f48a9cf09c485054d783be1e5c1ff83eb04020f8c16b95a4a8a7135c3629452a923083c9485465841e620aa23c4091ff9503607d8500a79f1e5cc59537f8b8a4dfa991c31907ee451c991537f8aee4f429b9c16731514d2e12f910ea667239cc5a93158c5a5c9a95dc16727f949a63ab852ca4870e74be4523782fe14b291ac199040e4c7a90dc4d7261e178a43cc19510f20e628fdc5772ac5451e965887d0d8a136cadc4fcba28e3f2a8f7c19901da07f28f5c6c50eca) (ReplayFast.packedGroup 6 0xb341168d071ac20d946a8422d82a6099c12e826504b60afc694850b045a618466a8d1b19f23254c35835506d233dc68584950c661a84681873f0f461afa116d6073071054e68f82bf1a52054c116865b1a0e08cc287850d1a751886388835d8d424972116c22d02a6324419e87df0592341c682827f19f20d741b48cf71a1618843928cbd109e1e1c458873d1a0522c62858cea845b054c116865b04eb33f413a8d5e8fbf1f7c13a827319491f7e64a82811a0908b60a9825b04b2017c67e82731945054e12d8d372d0a0afc6948d371a96054c1668ca682a74ec415f8d291a6e352c648827d02a60d941668d5082a700bc6b08d651a920d5c1748d591a72333c6ad822d02a602bc02784430a2a1f7c43388b0a7630dcc1b68ca304fa35226acc50b2dc1352e119850f0a1a1a8431f861a9a6f196c69b827d0502353c1b28d5e9a6f196c69b8ca504fe60e269bc5fd04b65a1a648c2bf1a5234dc6a58c9104fa33641b28cda9a9708cc2868511007a017c15c80229a771a849d84d378592335268dc25d307d345e13496629a030afc69498851a2e34ec15f8d291aaa61ac1aa82c919ee0e441778d009a2f0afc69482ef1a2e0d941ab82bf1a520bac69c8d590722346a68bc2bf1a5234ecc548d4b1a920f2c1758d370722345ac54c2bf05de34a269dc2bf1a520bbc15f8d29310a0e1c1c48d59079634eac42c2eb1a3d61ae1648cfc86bb0d741aa8cf8b0c300c40178cd48c4318943108d0a8e7b145439e583f84d23412c1ccc9f06ca328ac1ac3871a35335e1c38cd69a3b0e1c68e553faa7e1e12c00c3650f055b2e09396caaff30a7cbfe4ceb807e33aabf9c47901555fc6285851106ce3b1e0df8ec6afcb10241f357e182720892bdbc04f020e01fabd4c0412ff15d5e3db97568a8715042a1570182125c0234ac1050d295da6328966910761b2ab2dc8390ffe037a9e4c481144e1a345284e1d858239b44258e1ca193448473f82c7219140f69e4965b057e436a73ad3c92221396e72d82c9059a0afc81e4e5b9c92396c15e8e749c930b041658e489a0f0b241668d06aeaf18eca2a572989be138c62c4c5794a2138c62b556d89025f827aad0dd23020b1c74f4f479e8e55b4789834d1ea95a067938ddd034a43721ebc3d72d015c4e013810f00fd1a5602a8694ae0356cc240886b110e139a34ac0af0d295bfe0ad8184aac7558cb7f9045057e40cab7fc2c90586431a407c80f30d5261e1888986adf31c3cac6453787f214da3a0c0370e81597e2ad9834a3e310348f8565d806a5f9239fc3490e7d4fe62b593f8924b1584492562b8b823b8a4ddc56b137557c62b298b4ab7b15b4c1f55b38c5260e2ad0c13f2fe132f61a48cbc8fbb01bc3ee5557824a576a473c56511cd3b263168ec8aa8716ecc0051bda37a07daa9fc03d2b4154360619700a72b07dc9ca548789b6521aa83c3eb2a0d534e2b994d2a64f0fb499355038ace5d5aa6ac09f2b7952862e196f8a8eb0dc40238182a8c316eca50544383a65c72a14c3192e5210742c38861260a553aa08d34102c24f860ca81f2962f2ad40b48b16999b00e405c8ccca6973ea4c605323808e0dac12252bb808a33c4ad99324a13f0b2c1668e2ca0c30d141a49090a093535489f5029a0c60b347274ecb9d964aec830826504da4122765d0291d9609c413c909ea053408480f827f20514aee12e8263269546de6fa826120cd454e1c890509ec33d8412f82771ba93d86816826b1b993c4635092589e1f17fcbb44ed3abe23c6a767d5df15a538a68a98f61068245d2710ce231c520d0c7104ec39d72471416790849a670d14c7949d1a6b6156c97745b18dc616c24e3c09b292527162ab91ce93830edcc4249bb89aa51d2486c0cb121926d62bc821a930f032c08c49638e2a17ca294d30706ee14a2492c16928511c2e2e395028dcb1364c43458388d25daa0fbc1f712c6160c372870b24ea26ca482c2192f9d1c2e94989cb0dcb160c76789bb124a17144e089b50dca179c38586030c221adcb4891c48e1724944e086e50e163b3c10b85c30b8a53dc0078021030a185430183e9049a1d8419d8de5130d1c2e30a8021076a10a4217833b26f11b96767800f003a1b94068801703ee03f44e389c10c16507c280870b07fa643419283bf04b20c02385c9bb001e182c30180170e161c3c1fe990d23620f041df824d04b20294456955712091b9676789c10f9226ec308860b04325f3c37289c52031271e76789c1138e273e10c9578938f3b3c4928611318e1f2430586e5138207dc4dd801d002e03f44e389cf138b1b144e249cf9da6037448649c78aee111c0078449002e085c2f389c6936b15dc223800f0892005c267941f0432085c4da89c789365edc24e49b5b1da13544da4925924a27062c1899e924b3b3cc0e93af137e2514767920b0b0663b40078ecf303a00849d78185002e07dc00e98ad01fa26ec06e8ec3124926362e9844b0a1a1714b2f4583a4ea3b3c0fb89bb128a479c41688f73222160c4c689e9315217140d79345132d26368f3882d11ee0fd4223876513821b4c2e281af2b0e273c9a2898c9383561c4f045838822160c373857731b64f844e34583938e50e42678582937316f4c714979861e5f4a47dc4db047517361fb92c50b1723dc431971e83ef07dc4e08979137623ec2c585cd1372))))) (q (q (q (ReplayFast.packedGroup 6 0x59c29e6d3cd32370fac3df53cda79a64746de991ab23b0f44c8dd58317194f361f5832f0e624f341cd94f4b2331ddc391591784666442c8ad9110e35195638f86550e451d262e387930e921f020e1c69903855d66224975903ed013609d814109f20132c89c16f2fb23c4c1648f2cb1e763ccc88c6db03ee339ac79c721025e0c02b6fc6b3065e1c141808127024203c407581f700461a04026d6df0099448e006801f030a5ac27c5c1d303223e2c0f3418d8ea20632874d1231d5a0afc87458ed82825c9c39158e3857e3aba872c5ad08e64f9a864d0c931c6439415f8ea8a1cb4394c71c2cd058239b26a9c0191aa532c66588f0ca6f7142c9bd5763aec63f12c60d0cf059643dac0dd0412066413abacc4f3098d431e006801f031533d667a90c6a83b15fc7d59287283a5fa2b62c013000e062ab19cfbf01723dd2828d0fb20a20b2c8a240e5a94e0392863d0c720893efe0b98fad2c663efab3bc03901ad3eb60b98facac670af47c1509f9a462ee27bacf75213e3e0c1648e409eeb3dd4bac8e329b570c246d54e5b824a0352725ce5b1c9502f620180bcaa0b00f4b4b95650efd43160b38f4ca097171c297503d859a431270fce1f057e0b1c7994e1f9c3e0b047134e75a07a39d281fcfd3260d2336a5587b7119940ce15e82c1211940be15e82c91cf1399ec60904e9c97412c72582cf205d392e72582c51ccd33d6b3b8cf49e2f397415f903e9aa7002c06b4cf5a0660b048314cb1ae5a0b0478b4ca9995233d46584d2f859658ccb6295049a3b606c68e8f1a9a5b0cfc8ae4d0985963a2c19f8e9899eb33d41658d43067e354a67acd2f067e34b2654cca931c634241668cf4b1c70cfc1678d42b1b70b2c7b658d18cbe19647655635ac6a6344795834521f563461a5833f1e5158d682296351e19633600c800b019d630686782c31d0d62f689e98b5859e3a1a7a1c0091e8562ce05c925eb153397c82782bf208162460dd803b0305622e33a9286b10b04cc067586b857e3c2ac30c3511e560af478f4f6f9ede61841a6834f1e3561867a6835120cd60fe31c884ab073035474f48cd8e861d3434588ccb06f190ca75516fa21645bc165905cb00357cc86e82bd05820afc83391812b5e3a7abfec28b268d5fee01e8244ab5356a47035675858a3cca863d675218d5cb67918f1d05963c2ab7fd6ff05960b346c156ff9b960b246c8562b860a044c0838e169fc30c14af782cb05923af244cd017086244f23b7c36d2bf11b86370876f0fb518be0c8856928c100d631780351131207e474881f03c93f3e7c08fe1067e3f3ab00d6012a23167c67b51ff8f2e0fb4a2848eb86721cba458c191256e50ac8ff88a302025442104c5c111d60824c488825254e0b34b15420983a622c205ec209033202f4a0756efa65a2f82b4cc21301360ca4bfd82ab0c720ac29e5c0cb27955a2e9d087aaabd30ef4af481c4ac970f0c9d19492aa27072c9d1c1c521db066411046fda8b24e8c37e50cb8f3a0f9a825ce5b2096432c1618e82a0f7106c42d8861206f4b2c98295129ff30cfc1a190909fab061cb7f837a9f336334b964eb19faa3fe41c88f989cdf3dc47be83911eed394e7588e6f206e0b1c7294e6f859e0b147374eb19d6241ec16190ecac8359f416382cf206544be72a925ea21b44348979105067e4132897c34d0686410a886d115208a0d1c87d50fda1fa44341a1912eab770edcc4554058af61da4a0254cb8a9a1a8c99754c5877e35bc3bf54238b82508a9a6d1bf269a4952a4fc20b0332612a9f4c57f07764fa2a31c42f1f8950fe1b096b8a76318a40198450a4ef4b442bd83c506d21df2330c07b0cc259ca907c2c319f932862fe8ca0a29f09bc31b50f18e861cba31bc0272ddd118e31b849308c61572841c1731c823eb41618f829ffb15c42ae46918c720a6c348449d8af612726b8d0f11d6e0b0c8414d6380a208a424280291069357e31f884a9abb16ecb2081e49a9758ec701475f8ebe4c32682cd051ff934ee83e833f229d34de2b695c09a3f001ca314d1da0ce0d0482c4b5796ae374268dc16f02ce2af2685c009241d341e2b88d030ea61df2682d171085e462a58fc16d163d340e31b8635260d340622396990362542a67cc5bb117933de105964a99ab0b648754ccf843e3fda65ec7690aee57ec31a878496af2d5c8584087810e071a32ec65d08ed329e3a99254994b066410581fe9947063caa34c958b821e242ce9285254e07a493b87a89923608c10d4bcb808e5ff2252c63f09492d5e13d9022953b0eec8b648b187f25a2ca12484f842a527a3efc40929511e1e20c92b3298a218239fc18729951cf61dc96248a1b070405544958f6e50fa116c637306d00be01782c91a1d054e5ed83fb16ad00be68082bf1a52152c2a6822d092a00bc286873c805f125411681531a020afc694854b0a9a1cf490b8cdb1ac6357c31f8d4b1ab600bc37882490cc600f41748ca3199e0434313473d859a358233cccdd1aea14546b8450dab76352a24ac541045a0dcc2a69800845b054c15f8d29045a35a41e5837306ca5a5c16685410a9e072c6ac850b19ba329c6b88d411aea354428a81a5153a0a2c68e422d8c72054c15f8d290466143c28686a11a965a5c11686790d021c4490b86bf07da328c6ad8d5d09022f2a116c2bf2c3e34a20a9c15304ca) (ReplayFast.packedGroup 6 0x3aeab180eb2219131635a86d3265e0124a03932481d70cfc1a18f16809b0cbc075804d098a010c70c954504920ec421f813b026637d270cd55d2aca1efa6fac32f0e461c84ad783b1115254a2693ccc7076256ba690c0070022035a62fc0510c9a564a324d2272cc50136026832f2ad61924912804d24792cb63cb83e48c4f00b431346498c920efc075877e90e7112cbac40c58b36167c06246499b665514124803d000e485c075804d08221b9c07f887304b21924596832f22492cb662f82bf21c6376c59690de98bf36347518ea7165b120c31182810cda490418d487381d636ccaa28249007a485c197804d01fe22b4743911b1bc2426c88f82fb8906453a075c04d065e03ac262969710e653dc12b842902964324596870505f52ece4569124965b0a2c42a48adb1c643aa439d697087e095c0a848558cb6019213ed91105f509c613e8271052a215488b825d2151215612f94e684fb419c827827d04ca373414a902c8c5f09c4833904f04fa3732138c62f1bea09c46f4462f84ee53622fbc5f70d951316197804d066f43acb7991248667112422584c503ed03ae026832f0e2203ac09d843f206a095e14f8cbe81d70cbc38890c9009b0cbc02683eb0f7e095c0759489244a0ff4b2642579c5e01341f5832f217a1c6c88c948881d7013471783eb0f7e0cbcb138e190e3d0136197804d07d653d2026c6b30d6a197c119832f01d60fbc1d8874b08521e5c9e082b917663cb43939911009a556c39082e92dbe057619b923a809b08cc32f83ef0e4e219415c93c10f2e1d2c10c8333065e0504388804d17a222b412b8d2081d70fac1df865f0d661ad4119932f065e1d2c214862f10e62154382815d0a8a15642a5855100d60c0407580f1272918be1198e350e96083410c83bf2bc25a54199832f09f204ec596862f158e15ac62f4b2d830e2cb4557415d8e9610a410683bf0cbe1acc35a8233265e0cbc439934f0b2e16649bc88550e0a1dec33a855d00d205740d080630601215619983bf04661d2c10c865f0d661ad49978bd12bc20cbc3be87210abe0bac42a8133115921563a58429046638d41068219030e0efcaf0839b2d2a0ccc1978d2716d22c4c42a8aae9a4f38d43178b2d95be644c53d462f8c5e2cda439c7770e8654b232fc449089607dc279947886670fac19783330f7e197c4398b2d0e361ddc21f813b29121a2c6d94b2d8666197c43984f30f7e1b5435381f704664a1a439c7bf065e1c7c39182f11c32052c0a698ed2911197eb508333965a0cbc1fe978f0cbe171c19783fd086e0efc4398333030e5784555991315a12cb63a5820d0cbe1ed435986b50b3616642cb833304660cbcb04962707fa02e4090961b01ae04cca1694f726f2556c003800b077e1cb419c81a12fce4e543bd88ad1535197e3cb8b2d0172197c06b4b2d8f2e2cb432fd4f707fa1f0c3a5820d0d661ad43e08233065e001c005800f0342493c1f085ab0b4a1ddc3bc8743250e197cc794b2da9ee1e5c3e087c3165a0cbcb0a4b2d86da5572478c6d50cee1c82439c33314ed182605c96768667172c11985690c120fac693820d03262cb435a86b32d2a23c4398894515e62cf41fd87651c6a4cbc59a94070a12475c59984f30665215e1df877e866743943e0859b08e62194878833328f21514233878110e60e6c42b8394a9af4cbca0353cd8a8a635a478cb2d1a4e0cbc9e694d711e154b6c888720a9af1acc35a82330d1254dc2bd8721265e1e143be82f108521d0caad48f1a79a2cb435996950d6a349c10683eb0c1208cca6b894515e62ccc59e90e5265e38d459a88f116220ed43a8818d11d62192a6bc1930ad2475e2e58b29167a38d426891d6a79b5a54304819307d615a42e58233099e13e42798b3316522cf471a91d788d21d94c028b350bbe1424bb54f8b876a54b2596cd2707d6182419787bf0e623e2c26784f909e604ec0fb948922321c6c9e687950f8616d42e38b2d2f6a5a845884b2d965a475c3458b06a79b1efc119988aa2331efc3a187bf0c86645a7c5c7bf065e1c7c39182f11c32052cb4b94889c331a9c11996093115349e1f5874b865e51c2397cd270e3518261f586088c5f10a41cd8e35077e0ed442a874a8c1318bc35986b504660cbc3cb860909e61c440fb950d265e1cbc21b87850efe0f543da85428e5f18bc304872f29ae5a542b4832f07360efc1da83fd087604ec42a8e189e5b1e5c7964d21ac8e48fc690472f846638d2304c2331c6a535c317832f0e5e18241fe8e198f2e10dc1df91190e952ece3cb836f06b230423a5c1872bc22ecc5b246098e5e535c31786b30d6a08cc197960907fa02e4b0d80d71c3253dc003803902420efcaad860904b20c0438288ad16a91cbe31786b30d6a08cc19793cd018e58241fe80b92c36035c70c94f7000e00e4090839b077e3e2caad860904b20c0438288ad179d1c9e3cb83390e961c9c397555b8c366444180865b0e414f363cb862f2d2a15a419795d1086e0e6c1df885522335854796c36d06ae30469bc87c090ab06440c395e1176621549af881124264f746044855aab621525d9c1671e263cb41648e2490ab06449f5957f104e059c88c933110aa30445d981ad04ce0e62317c32f279a0fac3df862f323253da317c3eb0f7e133c31783f32c9a10ec912813b29114f369e685c707d6)) (q (ReplayFast.packedGroup 6 0x99c42696728a7f0fdc2b484190a7e6122239d32f0b36167423992e311d6186a2afc813080f4a1418b4405880e517a18bc0cb03c908ee20287ad18020c5c11d8c6b166a157c5c683ff26864794568818f2a61157e2af8a55047631ac59a980524ea31c43e38d2518d91f1e2af8a550f5a300418b87c715a20f04c8647c7847631ac2b481671161157e2af98af1719157e11d8c6b300a0c5c3e3880918da17742f095ab0bc631542af8ad1099e135c04e83c118c60714b54846d2ee9202659a927518e20134a008c6e8f8f2cd493a8c712a76227a3d6c3e9076a0c5c96745e9915620349e545e5aa52107429fc5852ea90c5e59a8317185e0ff493a8c71047631ac29f8c6f0f1650045c6934315a24adc45088a3254e4cc4bbf984118da5e5c600453f862e30bc93a8c71047631ac2f2820d042614fa2f2c317185e0fac59a8a550ba303542c6c0cb1d5d14fe5c68d2315a110166178317847631ac65e8b34847714fc568823b18de10146178317171a61449448c70880b0c5c5c698a5080a31b411d8c6f062e2e3498c8c710422133c201957101b603b407d8a5518c61606a4086c5118e1eb229fc317171a33dc2cf98f1062e2e341058cf70b3e06640fe80ed080a31b46178317171a33dc2cf820b033207fc0fe8a5506320b847e24405862e2e3420290a514a9101618b8b8d047631bc2028211041630bc568985118e20c5c97a8b8c880b2cd4a018c5501fe101456880751b76512c0658e44890f519cc174405862e2e3467b859f194a10146178487081e31c2243c23b18de17043c592ab25621cc41cd83a329562f3a202c31731e22e3218bc5e9185e0c5c568823b18de101424343178b022f3c2f48c2f062e295410c957918aa01e42b581912f9e507c59a8c6d099e13c43338c6319da14fc9e3887510f6484c3e393eb071a06b22c0c31714aa17a46178329077e086421e843f07e617a4617823b18de2cd42f283e91801121e638940116690c5e59a84870bd230bc11d8317179e0c7463680ff18de1af406a86b10622032c7414317890e31b407f85e9185e08ec63783170d7a035435880cb1d063aa42188e40890f121c63184ef286a166c59a85b5285a036ca178825250a510a243c5e9185e08ec63780dd090e315427a8b3503a650bc41292851186552c6004487832215ac26a8075090e1994440839b01ba15dc3c28b350ec61744a17423b937e26f44048ad10b022e342f48c2f047631b49f1804d18aa2954a1c985b09de2cd46008c6302ce26ea11dc581171a17a461785c5047662b452a423b8b022e342f48c2f10122b440c8927918e226fc4de823b18aa616c59a8c0102ce54cc800423b90122b442c08b8d032249e463885c50aea5c14af68b3518c6133c0e9823b29bd16064048ad124f231c42e285772922628c52a8c2f07ee160463689890632318c77a970518a9160693c8c710aee628c617876510122b440c983a52922295459a94390b9e4f8c2778c5518c615ac9b284691022204c44992850b1a1604b8e4809ab9630bc40493d3171949e64df89bd29ca30bc4049391171932f62ed8c6b0b7620245c68cbd18020e7493c8a552f9231b497a8c7107ee4fd6bd797bd0b262174980d2852e3932f6635930118e232f463783f710122e344df89bd27ea5f34c2c8ad0a7eb0fb44048b8d14aa035406584091d4132f663583f7197a41ec1868a54a60320245c68c6b082210349c892f518de31b465e8a5511f2138c06d9886a4f332f46378809171a49e49c88c70a4f32cd41ce8c6b10122e341fb9301246a2b4265ed279197a31c293ccc6b10122e3493c8c01166a51fc95b93f515a151fe59a8809171a228c455933110c66104bde8ad107e6626293ccc6b10122e344df89bd2f9a2b441d285692e2a22ac97a88632e3631b265ed7b1180220245c689bf137a6144be68ad090132cd44048c6d0bd231ac93a8c71252a31bcc588ad1137e26f4c338c0110530fb49c548098bd231ac93a8c710b7614dc1fc8765277a4db4b4483df179e227c2b386c52a9e3154631940914a917a665e8c6d28fe31c42f4857703de1044b9893d08bd332f463689bf137a390c59a8a550bd231c48f38829105a202447b92c518de50e49f184cf09de315463180dd29f62f3c8fcc3c31f6517a665e8c6d166a074c7218a55137e26f42f497cb23f2318c5e78c0128be037418983a907e649e265ed47f197a31c2a3fcb3503a6619c9968c01298e31ba65ecb3523ce484c42d83f50ed215dc4df89bd30ce4ef46008bcf077257ec3c28cbd0e8e19f43cd947f1add082647b8208aa534b0c1d28416a9cf54341eb54d9a43e14a2a3dc219256951deaea9476a8f31e2c9b4d8fd257916269b4858928f54d462bc820b0332071a920c01f001a06f40c1523d846608d491e4d1b867641d257fd11515fd2c7e68d8b1f14e548ee701907704f646928ebceaf2356460e16390eaa2934a1c3df414f829e00e40a64df3858e37ca88cd28726a12bfe5dc8a95175e2bfcc2c8bb4a21b10248865115873a0e8454b510d8db656da87dcf2b222a0d2487d50db8f2e5f92831d64121b659f41619062a1cb354c0f64f938b3e0f92026c04d07d60f047c94f2d9e5a452482c834d22bd415670d986b1e19410e7269043059a4152026c3eb00993fe680d83511e113cb67fc9067068e460a6fad5e52bc5) (q (ReplayFast.packedGroup 6 0x6640f08911121e4ac4c4994a707464bec51449198afe24646458a6913ca278c104953123ba5d6460d88ab033207844069893294e036c07d92fb02f6320c5f2989709b20c4c93f49198b7e24648de9531147e30041f9891b2e1a49945b7491b88220fc448d51bd94ca305c18c94229237246ca9891dd237a28fa48dcc1702de0e749748f569233246498e891b23ba227c450921310125c868f38a2092372994c7f8ba6923315fc20882211236477445088ab10c6202448c971a923706640f08a6513ba276c404885d28fe5c845f049198332078448c891b074628bcb90d2fb294e624ab79d2fb0fbd5aa61128ff6aa432eac57495211915562e0b78b16a3b3023c93a958b2d5247641fb97b503a662ec96f8ae2ad53562cb5493eb15c22a3c94a8ae8ad535aa4c2894012afe5c8ab54cda514422a4cabf8169297d562eac591d9288f10441129446a3b32bac6468c8f14d6225c8ec558b88220894b54958b2de60ee4b9083311f895bce20882252fce511e1fb9446ab17144c0c3958b2de55f9e20882250b7e3fa4bf2c3a513fe2b94aacd54f237b2024450501587462d727aec3a325612f66118822f0555146e0e98565202911d6aac851a862b0fe40e998b725da05840c792dc811f3d74bf29275062a31f48de85bf2fce31e43b283df0d864db442d83f70d8a4ef410a926d24fa05841cd884f038a4b744bf8bd9011e065c2788474b0132db4c02c16f2f1d5f9ea328b92afcb49d418a8c7d1eba5f9457398bb28ca2ea2bf2d7e51eb95f162b297c4afcb0fdca3297b52f974db442d975aaf6b0fdcb5a8a90862b3d7493a9465062a26e49a28b94862b3d7418a940128ca5d545c85797b0a22a0a18acf5d24ea16fcbcb97b5062a306c1dd926d24fa05841d1884f17c90c56bda927d073616fcbe9926d062a05844278bd6af6b51945ca5797a8ca49d45ca897931762ba27aed2751eb947863c793329ebb3d748f0578f873a4bca94cc7652ec13d769a2929902de3d74bbad1dd113e2284bb2d2cb250a5cc69d092c29ebb4a647ae92352f622e927aec16f067a144c20881871e12087c20483f71eb94a6620892992a622eb491a96d9073a328c5755299974e323491a929915c95c360e9935f07f24b7c9968c14a6bf50b460b51e1a6be5c34104c1d307ea478496f882d19160824644570d92f24d7a6d2c1d3285a0fd46d28ae4a6bf5c349af97592e622dbc5b4965116d95d665d18bab2ca22ea2b98c5bf2e620fdcbac8561061e615abaccba52eab4b143c588ef254e5dfab98c3bb175a2e9c8ee88a111564a14953886328fe2d7c04d86b12efe1e9c9d0873102c24a04c4b570da6be104410f8ff70822087cabf85132e4605a4b8690f4ae472a34549976515215c360b48f0906ce53eab79c4112db2063cb6fd68b156a2acc557965187ee5942b45c3a52d6a54f4ab8c3f7182d4d7e91a96a908225b64b6f935f23ba227c9658ad7258a2b629afd6df2ae22b8cb45873126bd5b7e0c783a50fae54f4398957126bd5aa620896a92db15ad60b4856527355aa62df818f2d6a5aa4ab8953d25ae0fdc57455718f4a55c42b28ae2aae31e946468ae307ee55c23d2c78b15ca4bfc3d287d6adb3077c204933cad5316fc0c796a92d6b0e6c1d2928115d22b9c39892aaad534ac4645953d15d15a2e2df92ab0f5223a4982888f23ba239c572535f831e4a041cd92b1061e107c42f886126624c149af91dd15c92e3642e8b8cacfb0e8c93e56638a8e156c4e0564d87ea074c63155bba316104c8b652fb82f656ea80ad01525f64e9a404d285254e2022b25c169122d591e1878fb6ac831044c398fb6abcb16fc9af888b911657c2af1c13f0252568a7fad1e90675103e20782032b3a07dc0724203881e16c407d855b04053fb677e8fed0a2a3fd2aeac40d03be0f9aae8c1c11fed17e632585f8ab570e7455755938a26061c208821f2b262a0c0b7839d1df5564e0b483a51df52a7e1d18a9eaaff15842b28a8caae305a49cd49c393864b9637181f725c9556e50e93451475552e3cd949aaa770e8c1ce8bb4aa6f01bcc4b55338bc2227c455921310c6479cbde8b6aa84705bc1ce8739083e508c42e553182de566aa96c1690aca52fa9f5d8bb27d553ee1d28fe8a9cb05a42b2988ca97f0c6440a547f87465c3244bc1690aca225a97fc1690aca16fc97f8813250a4a9cb455467aa3e2ac2a25d867155d50b61fa92dea7d72e8c9e5c19332094e6e1d298c89deb0fdc77a480b875e01cc20f880b02294c6620688f899233244aa95279874a49f2404c5c1101148ce1099232886b0f041fe8434a4df100cb005223813a5b62800c4e90be53b2e1da96a1307a4862741d6b30a0534960a281391d7133b62d685af07c132f635e9166994b166c2d687c08b131dfc3b3876088d31e2c2b584690d8a1d942c44c71ad6a49ba637c167085e0e847a64c6d8222178a635c5bb2a9d318e065830d24453156050964a985f184c011487b87fa21ea600c3192e46553a138c2711d952f3ec0485e2971b0e7420f4b3590fa4a14a228ad18b225c724dfc2c522791a1634294ba937b216c4308853260a4e6c2f049bba97e2182463c2211fed22c626681f690f70c8cc8348758ab615241dc868b0f0521361ff979690135c742c9977e8f8f1e2cbbf45e587ee0e942b485e48a7f0e9429f47ad8f1a) (ReplayFast.packedGroup 6 0x8b493a88950b16279628981870822278c10f957715c2519c54749e388225b640c798052d162ac22c5c22d24ea023c44a858b12574fac1fb8ae130062a3a2c5c4112db2077c20485490ab60fdcb5a8ae112564b5c2c583a3154122566458a69112a477444f921313c6306ca8f92351755278e2bf89e313ca0eec07191e71755225664591dd11464cc4be28ae8862b1a3ca7183c31f4d08b6116808f24ea0c5444a89e7146d29960e983f918c528de18c94c727a627840b78319062e4a145c649e1afa62dba44ac9e1062a08b493a8895146e508c18c97d3114928de2df989301f64c5451b49df89b6277a51bc31907ee601420d8c0b228e216a44ac8953126036c07d8be30632305c64080cb02de136c9d2811893c30c54047822d24ea279c48b83bb0632104407f822107da1e5c7ed81e10b7e5f4c1d18ba712de25c45af856130ae5cac1f9838928a2094c7c84315845a023c93a8315298e144c0c3831901fe16fc065888d02de278458b49df930e1b14bf68802911b03547154315845a0c6493a8a3714ca277c44684e30ac20c642df9857062a0fe4541816f01963572446d275151a0c544468aae93bf299411692750632277c18a4a65a4ea08b451b80ff0822089418c96a7263e102406d818f14ca2f8e271988694cb144c0c38a6515ca60145574a6582d2159490295711dfd28de93a822d146e0c6418a85bf13be5f4c5f14a37811e08b4392c0ff0822089407f879707da5a9c98f81df08120f8c07d85490ab60b5c0fb858b2c8108b604792750e4a08b4a6393d3313628dcc028979142928de51f93451441286e60b9345174d232653289db13ba5a6c5d3422da4ea023c3928a37045a49d444a88c903a60fe496f934518052326c028b64914b60145b44895912a074c9a2935e912b2dbc63f8ba68e0322ac431971a845b49d40478725146e08b438091bd12f2286a380ca6525b65c82116c08f0e4a49d451b9275045a46f41c644b58f2e1d9c19c90f0871b25e45c7422d87da323c8ee889f1156484c431822d096a1c0418f9646845b47744558863113e484c45185610a26142438081e107760fb43cb809b28120c7c5ec85cb23ce25c45c5830f2eb65c6c26e8de107e60e2c1c6911d30fa2254116847d223512d68ee88a5119222ac431889f2426228c2b08509077612d4380d1e728fe2d7a25ac1e107da1e5c04d831f17b207dc2e591e7173a135c187975b2e3644741f9838b071a04bcc3e88951dc2199425a8700991f25e45d34a37a46a624c06d80fb122e28dcc028a6518ff4774187839d114d28de51c8a3f28a628da48bd89301f607dc07b87970812077cc3b819907da0eec0f0875123fe05ec1c1803d312d1c9604792750e49233e36197808e4b144c2088725252250e4a638187119e086c0a2830f1e7205bc0b48aaa919f1c94a639465061e233cb25980513e1233eac5891713fd1c96392830f119d2f8eabf8a8d14d70fdcc2b48cfac960fdc20d8861260a477456947e987ee4e6a2c5c79730ee0fb43a888eb0772162a392c30f062a1e5c20881df08125b64c3b85490ab6592c572893123ba22ac431947f2e362a941cd839d156a0fb43a888eb0b170f8c3c182bb1add0c566d28ba727962a4a104c3a32531023e104808f24ea0c542c5872514ce323c98d8ba903a616fc3f493dc911b0fe40b798b68e4b49d40478209062a162c44689e70e492236392931b175a074c2df91e70fd34c04412472594d64c6c3928a1e8e774ea41bc472587f25f2a2c5d275011e082418a858b0e761734392473b8e4a16fc98d964d17551c96534931b280228722c5c58b0b2b0c3c9ba458b811e082418a92750b164c6c2ca4697901221722cac31924ea5f4c5ca458ba63625e4510455f8b7e223218ac08f062a162c5738a67066b05a42af97c482ab1c942b285cf0b7e1424999873b0f1e233c25e87e90d2e0cd40aa85949233173c28481930aca1d94be2881111260fdc1d288530732194c3eb83950e4a204c33892cb0b7e60148f092c28b170c5493a808f0b1624644f3c5bf063227861fb841b18c6216c2c9933e93bf0fdcbe283a52aa90ebe1d78073273a4d8248cc9fd11bb0fdcb5a458b95d654b45354315811e49d418a8c7b30a20fdc962858b13f50c56baa8314903f032c40f977e862b023c93a89190629223646e888d11cd246693a952d15b10c564ff86b125fd08268ec857f24ea023c48c89e7062a32244f089df14ce477410483f7300a22acbac8c1910c6077c0cc81e1276a5bcc5f14a5fa3ba2284338856118fd0c56047927523b224644f38a5f062a4ba4a11c5bf262b0fdc60052e9b00a305218ad1d913ce49d4047891914be0c548ded1dd1156218c1fb975a98ff231498a8518862b0c641dd841118fe088418a8ba498ff0fdc4eb89d903c215fc0ef819918fe216c9de96f317bd31fe8a389e918fd297e531856123ba5a241fb8765113e287c965958714be27a607d989293cf49d404791d9123216fc6468c8f14d6279c9218c1c93cf49d4647808f14d6323427191dd113e484c8f38bad11564764406831913d2279c5f2c1e10332077cc4987df01b605eca9b811a923324645f292c526ea23d498291dd061a29825f2cbe5237a594493fc9b914712f965f291bd2ca24996a008a1a97cb15fc5f291bd86324dd2641c2d721d52f963c596511237)))) (q (q (ReplayFast.packedGroup 6 0x32c601816f018a07923d2d3d318ed03de93a808f012203dc042478d8d163e9a07bc0f7066a077c3cb80ff081227a43c6987703ee032ca0e85ff0d660aec12380d51cf2397c1628ebc8f1b1a2ca5794ab06423f242ab87670e9a3ecc2fad9110896549c0fb4335866a245c91a85f507860e6c0ef879727a615fc98e8409312606f43c6878f87ee4b5a3c6ca3914520fdc0b7830704723cbc78a82d72bf209149a383e7001651a22fac1df0f2e10244f4987703ee50747d985ff0d660aec12380d507ee394a220c2cf1c710cd691a8a5c81ef4f641dd87510f2e077c1f693ab0f7e168c388833327150216048931b066a49d404280f7088259442fa8091312627a406d91dd1156218c44f92cb10fa02440cc857f0b7e1d941fb980525864ed43e88993181a263c2c7878f0f1a2edc364963f0786297c5fd81612f1517d6c028a3c888311042e692e8888349fc53140f798ee31f4a988c08810b0cd4048808f24ea02144f481f7088203dc8ee889f11564b2c43192c507ee5c7c9c48a2c81ef1024c4981f703c20eec0cc80f714c62f7c4eb830d0746529c1fb80cb02f6442c7498e31312d03de2bf878b0b9a246a042c9e9010a158407b989318fa11ee06d847a81ef07dc220408583c206642ec81ef312603dc079808488f75c54455886308f60e8cb76447b945e1b945ed444183c20eec0ef81990afe1a2c97d83211f921f7a042c0db03ee0eec2bf88c913b6320401180cb061a4bec0bd8be1312e0e8c0378097007a021465c811518c2393cb7288070ac61354730887704c64f1a19ad235012100062fa95910001024604792750882024419a90a5298e2aac56c888b13e90cd60478441012249d4a1c84ef27c64294a63847b0aca0cd42e78a51146a294c3b2884088f7144ca638187214a03540b4960d1c550e5e23d885e8123024404783970f4a217a445c16f02a9217e56b89b915551e9623d8ad71536160e3c58f5c88f716fca37873125562b5a1cbc09124ea2b62048c8bf011e110485292750a26160c1cb8187011e42943d2857710be1a2ca55877d07361d8c2e7856502d261440c983f70122579462d91df08f610247ac4397811e51bc42f40918b9e159428487d703265f141d2876507ee579440888132662224c221862d10a64b2c3388399072e02441ca485fb0a25f141d283f726622f5452d885f2e151e960b485770b7e190427a868907361df42ab91cf093601bc226888b034d160e0b4960d0b0512f62a4855b0ef912b6344857b26751106047844124ea1e942568ad323ba227c96588a1250a12f4bba88b382de2aaa25ec1df0f2e144c3a883ed2a8a168c3df86b3235e5cc428a9195088e535c22e44ada796110493a808f0f4a22cc289818702d2104460183ab03265f143b283f71022204c998885325964a1442f96d908120e649d084ad1dfe093c25e830503f65afa45fc7310fad22ce047875128de14fc5e897c507ee4cc442f93888f4b1e9456c4897831e5b623d2c7a508221f5c39896d90a92156cbcc92808f4b077c3cb83ed0b462b642df856518ee225c23985de8b0753940f24473899e1d441f687bf0d6655140d789cb265e11cca0398be8a6b1b1c36488b28883110493a8583300a14d44c9898f12322aca29ac583300a0fdc3b298512dbe2abc29a935c8b07160c5758c8d183a1c961d5958e8b07160ca9896df03262ad22c1cc1715ca1e949514441a4ea023c2048411088223e407d80db2db21c94495444188121044b6c85d901da0c9c43989e30e621d543a3844110e615642df83f725561f5c4968ae319ce1584c2b88bf0b0627924f1c55b0a9e152443a93970efa597c33f82f9060208cc673920711d523761cd928088831044b6c8ad9031e0e943eb84410e6221d44f1472587ee16fc46e89ef13fa1c9457149efa6ea4ca451b83a30d160c344f749e7924a279ca9e4a378ab61524955932913cf1cc4bd949e5860e2a8a2c1c7650b9e15640c785490b7e1424a6a8875158e1cc49558ae315b62b2c2c191dc9257063c4f2892b074a2b944ff86e515b924ae4958aeb2a7a32324f2c18f13c621d439887d7061a27fa4f1c51b13c654f4ba249e3860e2f82495c41f0882218457293050ac25c5228dc3a507462a92077c0ef2d390f7e3b283de845b5ccc020801901a1055618b830d018b4a1442e84ac8123194c0aa408f811e02441169275018a4f4cc4d94c70a3616fcc02955b14ca2daa28dcbab268a306a062c08f012208b493a851b12560314c028ab131762daa495c92b300a0fdcb5a8ab09257524428981872b1629a42c5c0cb1119146e04794c7012112b61fb97c2818b2ba45d5851b18350246116808f24ea0244062858b125612b48ee88ab10c60fdcb8f492b9916306c44ad1dd080f05bc20388a08b17245c2c583f70b7e31cc392c561061a615a2c5cc8b2e922eaa062c22d24ea03142c589e52a41162e4f1841119162ba460d96d90756063ca9e40c5812208b404792750e4a24aca904091845a023c93a858b112a024406285bf095a15841fb9532895b601460940c58122225491a98051475024644a87510f2e0fb448b84b50b7e02442b095d3172102460f083bb0aaa15fc5d18a6113aa274c0e9936d24fa49b4be98819074605840f58bdd06fa0e0c063802f2cc652f411e878301225144011923f1ade0f4c06284ac8b17) (q (ReplayFast.packedGroup 6 0x31ec4e489cb0632553c27197c911560e744068be51811129e2858591094e32542d945b194ba31dc63d85bb2f920e94bf28aea81d315c428585d908221da498c92ef01b61b0c17b80e90b6206642ae84670986550cac687ad0f8a0c6460084e32f920e24172909c8f8b31e463394cd09b252323d6cc6518ea31cc26d84bb101221fa2d8c0e9081a077c3ce98770ed24bbc2089319044a47940c795432b1a1eb4ac68411044a1da42b885b1081e0b940fb92e70f8a2b5476783191f751f161d293f90f4a5f2462c816108b3116429647ad8ed24bbc63983190b620b9463284db1f7503a63b492ef0d86104498c80db0ae2142c2ec80e90332157423384c32a86296452b8a5309ae52342f140e988224c64112876925de0bc417287e08123519404880850f8a03a21ccc0ed2dd50e5642d976510b903a611d839507324d0436980490a16171c385817701d10e661ca93410da601243a785710822171c385879703be03b420496d923d261dc0cf91ff2b810e563d68395082203b420492352db210441fb8399078a214c559839d22e1214e1fb87c908224ca42c18afe87330fdc3b2818f063e2374559839d2f7a216c42992cb0732233c3e848dd87ee16ecbd8959f146e159c3478aa88f5b23bc3ab84112db223749948ad6872b0e5491a85e595c656ac9944395882223bc5719329153e246cb6c4163a56e228c998889f2596214c2b4876507ee0e940c985e50f4a0e6496196e3072a06b40b187ac92570584380c3f7074a1c023e2c0910a7e1f12056c70b0159246e2ad846a8e035d2c38048738eca0fdc1d298512ec205840b3934118291f16042809104761d941fb83a530a25d840b0934118e91c0695984190a7a14cc9cf4359840e47ba048d465012103be9a0874f0b8e142c2ec81df0f2e4f3c3de9229098a149a074c199040e07742ec81df0f2e03bc07485b3185e12ba056c79703be0fb42d185d90b8e077c28587970b664d0436980490e9e15c41f684b50f8a05e499292292e6a4cbc30d80ad0cf6008c3c180c306b22cb2048d289010a1c044398090923330243928ad8922f012c24f4873847623bc3ab85d9082203b420483272db221cc4f14701a5121c04048cc7708223024c41820715b20eac0484701810a4a2411d88ef122e2b6463d83a50e024ada48bd28918ed23be0cc820702fe612a464c4c703ed22fea05924a88af115c29648a5846208cc17c47a5b2064ada39dc5bb256e17842b38acc88e75dec08a43978f164a8a0aac16124d9024665196d8811f1cec1bd4085811e0214048839708e61e940aa934502aa390c2df964d146905567218b6502de055450c47a5872e023c042809108e61e94ba487a5268a1e941fc81d323ce2094909928510b616fc20881e902c222949c48bb4914b15fc1e194af2966156c7bf47a58f4a2e3c2df8561060e29aa445c09d09f2473a3d2c7a53012222cc028b509117144c20883c3295e52ac398888b044252c40b090c72542259c7d9488b878652aca57855b0afe1a2c196809b0566559c0e547a5aca22292239c091072e021404784730f4a390c40394010b7e593452d47a5900e2e4c3d2885fa6520e8c5aa47a587761e92239c397011e021404884732802569c420c80718e911ce1fb8807077610444208ba523ba4b5c45090150ce211ca420c3bb0b7e06342b0929d26ba1cc4c4a418d900e10441fb8ba5292e4aac99483a311de4dd43988b59250a4a9c43a818d1dc6058416681e4872f49d40478085072e0242368ca5d276a2f5a1cbc6d107860e5c4038b95268a208eb3e8bb88da30e5c2df86d1313658344118b948da30e5c4038a1b172a074c2b088070da24d144ca899717720fd48f38195283a0e8c90994610d661b3c42d84cf082a0c1438f46d18d1652ac19087311f921b444cb8fb2900f1e5c3a883bb27d24f641f681af0cfe4eac3df859f0d661c442d18333265d0e5e5ca8397268a30221cbcb95072e390c0e985bf23ce2094942960d03d51e9e99796548f4b15fc8fd855b25f652ac3aa87670a9a1a2c7d58e430aaa0c847e4951d322207dc390871b25c61a843f085e7245248fca5e808b06ee53a21cbcb9503a60e5ca168c8c88e752bca55855b0e6255840c64397972a0e5c2398561261e5c52239d67d17c10e5e0e985bf0822479c936882502c24a1495381eb031a21d439887a7059a5f4a0c6c57f13820884c2540918122023c0429275031a0e5c239880708224dfc3d2841126fe087c99c4807873610449bf878f151911ce0b4808f010a0634208937f043e144c99c90f4872f10449bf839715262b942b0892f268a0fd40ca8ab508e651821cbd8bb17290636048839b010a49d40c68ad9072e55bc56b439787364ca4548418d81220e6c0429275031a452c2b28091010a0e5c1dc8b932a4a5e5a3ebd851174906362b28169073616fc97e8b948123023c0429275082202440c6937f043e4ce428981870822087cac995770f4b569c9a28aae831b2e54c5d892f12624d1455a8751031a0fb425a80f790ca1efa048d275010a024407b8397317650042afd67d15450e5ebda932930a20cd61d18a8081ef2e54062c1d307ea146cb784091a4ea023c04894ab0e6231f42af8ad88123023ca5587310fae0e5a042c08f24ea024404280f707360cd406291dd1156218c97b40c587760cd43d293d3061a) (ReplayFast.packedGroup 6 0x1d5c25c44139082074cb3e96ee831b05fc2b8891b1381058eaa1818d174d03160748091028e53f43ed81630826130406293bf0abd031694a80c48983047c235441388264efc57596791595104e94a930f0e75058ea7e816309810cd629f8a9082c7058ca7e841310a60e9419a441382c653f442e841326ea146a42ed4fd02c60fdc5498b5f256e205645588632dd9058e19e94fd08d6047c42e816329fa11ac08f885d102a0e94429485d950e159cb914853a5aa4ca45494815a9fa0fdc5ca47db8122051ca7e85e50a611f5e1d28a9e8bcb17940e9927d074a4cb457247ab813a5aea3cdc22f2ea225720d8c79b25c1051e048841b071a1eac0a381b130ce306c94a8c18836306c440a9867183a1f6c1fc94090fad06c694a98671811051e048841b071a1eac0a381b0902b619c404d67d176d06c6c33967d1761051e074841b0362051a3edc5bb243630323ebcbfb032a159c26e94608f5749d43d587d196d62eacbd88ba88f5716ec3718bad16da1d941fb97bd10b6218496593052b0e1f442f1950317361b0c26796bd17111cf6bd88b8a8b072dbc2c18b508dc72e54bd88b6488c70f74ac283e283631da43ed86e303ee102c2eb857101360f0c18f8bd925ce6134b1281b10a5a13f4a3e846305ee052a0d8c09b063e142c0be81b111be093415541b1882206c41f897428dc3500460b46dd96d22e94bd88ba6871b106c0488b8f071a619c609438d81220e3234bd8671829051e20d80910822087c93a8697028e129e36e84a731620644c618c1c8dbb4a54bbc853bb0ce2ad20a3c14709832a4429f8bac828f051c54197b11525051e2dd8569256e227c45088ab10fa4a1443184c116d6059c1d598c311864f940f2841f0a76164403780c7060a051cba680f11731130695b88ab10c622849539285113e4b2c43e85690b761b740b383ab3186230c9f293a103ca107c29d853d0b2201bc3d580c7060a1bb40a881472e9a4064a2c84c117391b76bcb8b6e8d2f11dc298ca8d0fae2e9a253d867156511de93c944a883703a43ab85310835118ec26921f0555106e20d85bb0122118c23b84a7277e2bac57383f70a6e5d6a253c1d30b764a54bbc8ae907ea236cbad4477867a11dc548816382c62eb223bc411043e11dc5478595152511de23b9851175511de95b88ab10c65ffc23b83b929f511dec288b5e88c7024420d80e908c61d5cbbc897923ce49f4909839b0746227c55097c724a6159c56444638ed21f6c371846307722e442dd847715162a0426b89bb28fd118e3b487db0dc61b0c2b885550eae1e0c33284630d2e2a3c4b587a5094e0584bb7469788ee2a2c54084d7096e5d0223bd2b71156218cbff8b5488c715c43b487570f061f6c37186dd0dc23dcc989850b0e7a494c6b78697002a003400f9307034211dc231441b81d21d5c20d85310b1d1a5e2cf859d081661dc253458f92f2163a2f2d27915c5163e93c8ae08a630eec25cd2811011129e98992e50fb5106e0488b8e81d3021411d4091810a03a4048823b075f4d049e998fb298e5db4077417987ee54a2048c085012203a498d823b075e106c0bc447b81aa0fc42c6417982f22b5cc278c0682f34ebc2e181df0eae49540c081790bca1d5c92a816108f62b9c4fe8319072911ee3ab892b24a9106e11d83af08364ebc23d84110812129c39892d8894f170c9b5857724aa46fc69b934d1f2e487c8f48d032e6a1dfc1e283212eee1c6a23dc5c326d6077c2bb87572fba49549aa855b030205e42c7441b875e1734c289375061e27ea1d7d31b25122b6411d847b08364a241d78c7d094e059c60444a78b8650d427784cf26d631740c983a50b8201d42b5936527e2205440888130b2221f494298cb03c90ebe9448c7d03be4a242ec8c0902ce1a5c63d98ab02ce0e942e185770632107c1d794bf26e6216c42e853117ae01bc43e9285094e1a3c0f296af020212e234bcc7b297e15ac62e447b8b864ebc0ef875724aa06040bc847b0bcb4dacbee934d0ab6163e30287de88f7106c9448ad918fa0e9463d869726c1106e9448a5c81d30214074847b03321e5c11d870b268205dc0be86e4872b0fdc1ca841a88f7104411d870b26821b4c056976d1a16012423d40e981d20244042823b0bca21fc42983f70b7627a4c49887314b64fd406d81f707ee10444c88c0d0f8a13642f1889f115621f4965886325864ed42c78bb7288a31545fd485387ee1d942dd92c50b064aacbd8935d11ea1cc42b39305082227a4c4981f710a62374a668bfe91bb288c4838a330f8a3152429c9e903ee06640bf906503c24e14429989690ff0244a2380e88bcb08ec43f85e4919f00fc3ef487f90e621fc2e68c7490ff298cbd88a3890e706643ab817f20ca07849c29897088e214e2ce880b807e1b960ef84090dc9179611d880b10e61792405c411044a214c20896d92d4e246c06d830d26ea2b8c5ef80cb1015214e531985113f120263ab817f20ca0eecc4b96210efd1eb62b8875702fe41941dd96228b6358843c140e9810a08ec2d880e88dcb61dca5445b18e164e444e480ee88f7509cb6c40e9810a0244074823b0b621eb423d989301b64bd44f486e518d11f160bb817d294d11ee97a8411044a31f456c89190ad25b64b5380fb123611ea3d6d2f514b916c697a8c7681d30214048823b01d216c452e8c770b76))) (q (ReplayFast.packedGroup 6 0x58c08f816124aa1d1465387690f3a270c3ea41638412058cc4f818c84a762047dc418d8b8662240c6986731fe28f20c6d1e7105a23dc1fa818d30ce30748f58c0c82c708240e985c331121da40d8879d241634040b187d5303e0bfc1fa937704a50bfe18c891525cd094e4c892e68413479c41688f7032a0fd42e19889023e5f44962986724fa058418c839b24ea208c4278a3e8303170cc4481810412627c3e8420992da25ac3b4879d02c64b9c3ea4181a4ea0604c4f85c331122eb45b6876507ee5ebcbde85930b0a216c9659587173606346318252831b0854b7a4181a4ea170cc4486e282c76204afd4155818a03a42e180910822058c0aa8181031a0824c33927915650826a0092790a7506369d785c308221da43ce8d0719221f547de818c82c7031407485c3012210440b1818199224f3a0b1c15501d203149d785c3012210446488fbd02c606043b4879d1a0e1f540c6d2e7269906063718bac82c70634548984f16d9055607480c501221d5c92a8181237e170c2bb8411256a4a3c648821b02760514a0c94d9264a1dfc1b39488818b0244062816301d20e342dd8155268205843a782ff0a5652b40d88209073a0e54979896e872b1b4c3a7844703eb15c49cb85c7269207d49a0420983624d040b08b6f16a20fdc104438da68205843a782ff0a5652b40d8953b171e0fd420a8c7685ff1b4c22385710e9e4e5c2e3934926824f04bb681f5898a1e5c3ac416381220314042816304760bfc0fa838c82ab05549a0438da68205841c683952f1e2daa1cad34102c20c3c1ca438d83622e5217fc1b1268205841c682fe882b074ca8a9760871b06c42af83f5268205840e9926d0b0a5b3217fcb692f1e2e9a0d8c6d3088e4d043a785c70ae2142c2eb876924e252743c897c1276e341c3be87c10d364a341e390f10c365db41e181b509261f9a0b1c163047606c40fad34102c2618a0d8d34102c214ac3d28a8882c7058c0d881f50a56163a0fac52b268205845d38701151906c60b18c85173e0fd4be58c8682c71e440b1934126c60d9c9314163895632145cf8adf23ce0e94909885b24e20fcc1878414818b031404881b102c607d417f94fd08d6619c51f9295147907d617f869729fa157c37081f524c90bfe5c994fd0dc5058e0428091018a06c40b182ff071a11ac2dd841123ce619cb3e926d242628ec5118161113e3154a818a3285ff2e3c93a87d10b76094c60097c906320fdc1ce89e084a7288450f97b11429058e129823b02c611dc2dd81d30822129ca2f82ff07e64ecc46d97bd123d0bfe2b885d70ed25ce4bcd8f7305fd058e11d8253083653f40b1441b8ae21044298896512ce1da4b9c979b05ff0bfc366433587ea50a2129c253066a106c235c5bb03a6479c412928503d6484c44f8c6d2fa5106e1fa9867276627c219ac47704a72e3c12985bb066a2a3c9218a82866b16ec1d287a52f92059c5b5425393da1c9450a41b1812210440628221010a106c12981b1066a11ac94a98b115ad11ae3e485e4866b06c43e48531066a104ec288a888363104c11d846b0b7606c493c8ad883631d5c2b8850b0aaa1da47b982ff272e06c400a801f03424e5436b949b0b3a0554986446b98ee1d5c2b885550ed250147b982ff08d64e5c3eb81b1121e249c4db81911ff6479a209c4110442104c5ca87570ae2142c2aa8769280a3dcc17f846b272e02ac034879b0361104e93a8ba084a708ec0a3c3bb0afe1d5c0bf9065038a52c42d8411f8b8249b2062c147023e024406284130b06094c39d83f903a61b742dd929511b61cf239dc55b138e05841fc93e10ec60fe40e986970b82499ca124253823e160c0a3809101d20314209841104a60fe439d85bb252a14dc39ed7bd10111cee20882530dbb54ecab786968b07047c0a380c50b061cec048814729fa031408f84130dba156c2dd8155138d1cee04880e9028e0314209811f0b0653f420882530dbb16ec0e983f511b610641ce882284a70c9c2b8809b07861a2c1598bd90562094c3c182550e8a644436e92070c360aec1f892251f263f4a36ec1f709e60cca2c1d4fd0abf619c60b42ff8ae21d4c33f877c84a715c43a997ba849f644417f411f812203140748147082653f436e80910b76047c129873b0b062db480a8b5d2f7a157c430824f260a178419385670f562e222c1c5bb0b061e2c1ce87868e770fdc129cb6f023e2d7c19382532bf20c1c11c904e84a72dbc1ce85bb0ae21cec3be8b6f073a2d7c2dd85571116094a39dcb5f0d12094e5c58567102a178208fc5bb0ae2026c19683c30d160ac4127825307ee157c08f839d16d9047e345929d0e621e0c3b1811f26ba159c39e8b628abf26f420c42538d160cb41e1809b0562093c2dd8b6f073a094c4de97bc84a725c4345832d0786026c1588bd908220fcc12a82530e8a1d4c903861b05760fc423142538d160cb41e1809b0562094c1598bd90ae21e0c2ad8767023e072c0bb817d1b8e008c91f82b9243e4bac1f34413a9fa104c253c4a708ed104e298816382c60cd40c6d7b12f2d058e549872516dd03160748091028e53f4062817f0776550c0c681630abe104c39d967d17ce59e45e6473ba52a59f45eb44138776157c2098bad202a2e241fb85672c51157e04e86892932222a209c85f1729058ea7e818d0826058a260c3bb0973) (q (ReplayFast.packedGroup 6 0x305423a87310f16068c0c38809315e1b82404ca39103e3c24609842f29563d341d38bb483d30fc411d81690b7e15940d181871012064c784821908622d9479c81d303d2206440e9213266250bc0d48107146920261088f088fcf1e1c60183f1256a08445b2880918111e961e595f28f0f0f7c3c383a10fcd1e1e1ef81a30f4a061c3c38167085e3c223f3c3df03461e940c390c48f4b0f7c1d087e70ae2142c1ef878702ce068c3d2842f077e55ec68f95691a3e10842178d0510ba33bc0ad96e52e491e960b381a31e9a22cc833888d0f4a445a459d83f2ace1dfa446c2c9262e3a7a429c2cd1c6d1f9e1ef83a10f0e0f7c0d181670fce214cacb885d1fd1217e133902c90a7083421786dd10a5217678485e528ea060c7c3804105923912429cf4d1d3e213e68591d48fcf068c3f3818718de55ea3f3c3a10b8615b4ae3820928f617bc8338431222e0b24c1c478787be14cc1f88167010a1e1ca488841102a2dca3c3c3f102ce068c948821b075e061c06a88831c551b863708b688daf5fec122804703890f7e36b878710f60f7a28ec6012bad0f7e36b83df0fce14741f585d1147114761ef86d70fce5f5411d816f07d61b7428e47e787be217c3f3878707be2e3c9a186d68fcf1b74aa181d32a911f362b9940b1fa62ab23c3c3df15a51cf60c18d1c8daf0f7c299c0851861147675788531ead11ee4ef8c3887bf217c1ef847b2b962aacae5884e88f711ec299821710ba147451a92330d7a5cbc602451d842e4ad411d920b0b6a21ec42e86d714b2147452d46d7a806296ca92856314a114ce3f3853328f6241411d81870d7a223c0b78f6c8a670354c6c8eaf0dae08ec0c3816f0a651b5e66185770ba6170c10492b52b8e397c2188e9f067e3a1c7478fe1079a5cd491c447b88f6572c2bb98a307d61e1a299d8d9111911ee23d853326862d92299d69f0a661b5c9a18b928daf1b9c35e823b02de1ce435883c11eda474c8c0956706c634b484645338a6649bc5c94533ad3e08ec10b878b2a4a1cf4299856311c24b2c3e683f32c022e44a018b8088f71b5c11d818711661af423d9017111f223c56a48b3920a0354c6c88b31c55223e3588ad691172a0ca928a908e770cfc73d46d7a56a11ee1088a8887bf217c23d81d30e76222c36b83df3136220caa4488bb13e0f7a3ead2411e591cee04281ef03a60fc4458873b118630d42e094788e7702147218d95154e2b0c3ea8abc8a73170428ec6b128f111ee42f808508f61474948820b16e51476445808507e21cec5b08b7d16ee17043c595250e721cf40b785330ac623844748b712596223c3e5851d0d86113446d8b7b0d8a2dd4b7e853923ee025c04e97fb066250ec35e948891b7390c458473b91b6390c2f68085186a2fac11d8c33185a1e2c39d873c91b70fc445848c398661ac461a48b181aa229e4418eae9117627c1f8888b256a021410a85d1142d222e2e18cf688f702145428aa708f6061c58f888b25220fc47ab488b810a083c2c589f288f7170c1d7920b041e021423d89f2910702140658a4290ff41cc75582c321cd21e6a44956b10e75cd490c485f98ee210456c821710ba302410b92b50476572c42f8a5d139e31f40b7873918f64ffc62e485f920a297242ec0ff01965772429d8cd03d9213e1f5873e9083021461b482daace41da411c16110291b863708c14902b074c40a936d10324e8240ac3fb2d990f7e948943903de02149bf821b15820f7c27886c515752026a008c068fcf500455947db97ea50045fb47d7a80230d23eac73924d64e9a29ec8fb0d8a537ca43853d110623cca2c47d183461e6a3d9c7b3144a01e452047b380ea01cc5dd47ab8e9e061a3d2c4311fd11e7e2198ff68f3708ec0c396b68f0f2a0c39fd7d503b51cf639c93fa8e774a6c91841db8e7e08ea0cec19d03b64cf2393c31f0441071e09c8135038d1c968838345209d1c066f081011dc111ce0ef87de82e3032c23981e4806f00dc0b846e3ac7602d4a9782aa8dbb032c52b46d78b7e08ea368d4a331891b367cb95bc81a315b42e195b101a2342ca50436586ca0912365c3fb10f1194632886ca8d2f0fb439345f581f644322f2c42d28c516c601697008b1f0b347244583a7e64d2a2afc1312df1155637796828a7709bcbfa418d88920632298c79d2ba9147e3cf88ea898b1d9c87844ab8b7e57c2253c02d2b65124e022941888ef009cbf1446bae7a514220dcbd92f4d0d961b293ba882b5ea43d9438d8c86147a1b4c6252c9d0c66aba87be86271704a2142ff9c1e61c40838d8084a712ccbb44209a81649a20fad4270dc9073e1b381ce83bb381470341cf86d24952043d41b0332081c0ee8086831b180c30a85f483030e9445341638892112c45840e98f2e1b92062c3f70f164c2a048c74f03e902160428091018a03a40b1823b04a61d3c39884c1031a073c94b818104120fe40e98bd5180e0c4c9bb420984a61cc494b83f903a61d3c2608e43147a28b41839376839f06343e482530e9e13043718b92831b06340c08e4329fa0fd48f3921310b61b420c6d4fd172906062e1936b09824ad42bb868b078652b41909477284206ec7e982b282c710446ca823a82ab086c95a411fa40e073c30d40e9818a03a404881550302058c08f989f18f1047e0b191e7105a23dc2e19889258a047cc338c1a823f) (ReplayFast.packedGroup 6 0x20eeb9489708ca35d1c41d865093970b4c85c49c98dd259b24e1c3692171270683b8e030586115487591ad0d420b5c90c98e51dde1b9c8d2923b0c4a192cbfb95910cd926f631f8dd293770b1cb4b90eb234a0b5c77780af13730414469444d8162380c2268479233a127c3fb871330d218b435e8751235d1fde08787f6936f02bc68b80552cb5265e0a08ff6932b0a0408682bf21d6009c24186232cde317c45d90b90fe25fdc1748eee91a711fc46949938286141a469c6230fed1c3e3738e031322467438b870f11a646b24b2c61f30dd234e8d28e0312ca192c30f848311a65f7a4c8c10f13220c9c5284991890225968ca921f125d02c605880af12c9263e2ed8507233a043c4b8ca5909ba2942014c029166d25b630d87490d7d25ae31e947c911b121424091a504564652341c63327b511760908ff685eb04fc7fb40a58e264692014c0a501fe223427d8e43251e467422e98232af21a0c09c8133024244947018eef009e478c7ab802921d656fc0e191ad05ea42e41338d630582469438291aa8053029422e95790d0604cc701888d09f64a3c72191e31eae00a40908eef0272449423c80b92c36035c83b804504e64654ab997b714de59743f64683814a1174abc82190d0604fc04f912516360c1c5824683814a117444693e309f625ac892814b115a0bc42fcc71f0e420aec31986be88bb029422e8e0312de029444684fb251e11747019441232a25ac8ce8b2908fe4694b4b961488bb029444684fb233a4a3c2fc8b29090a12048d291950d0611724b5c0a5064e22364b6896b224a35a46b6888d0b8a1e5c3e087c30c761aec91486a103c659dc456496f82663fda4b6c0a512da380c4b78eaf014a25ac892897112f304ec7fb4971a51e4674a5a919509022cc437d86f30df246948d691ab0c661a6ca1c86b692df25ac063888d0b8a1e5c3e087c30c7648645d9496b814a25ac09f8143283d25ae052896b12db608c2e2888c92d7029444685c50f2e1f04c0f87c30c764864875896b20ee0b0c7578139027a17c24b5cca11c06639c90f95670d2245b47ab91a5034a604453a4931828a3fda2fcc0a51b522ca453b80791609029659b8a0901aa3abc49885f9224a21cc081919d1fee3bbc2f3805b12d613d427780a519ee03f415c88ac814b0354052803d2c2925ae1888b38926317e48928e0301aa3abc493c10d141124663c592b1073619022fcc919166e0354757892712624dac27a85c3233a25ac8d587090e2633ac8d691a5232a00cc2fc496b81aa3abc5048105058e25966418eee9263249c06a8eaf166e246449887170e2a46948d5832101560b1c87582d321723fdc0e0916d04da2c12498c0d51d5e4a3c8ce9441232a2824594810508fe3bbc7fb91a505ba0a9cb4b80ab160a0704952492781aa3abc59b89191c06249c27a891b2339249e70189190642249a497c2cf20ed246648c8b36925b0b7485c4919911a03542e287970f823abc3e1863b243243ac161907731ce559c6e9916d1eae380c0d298d9303a0cc412d922512320f72495ca0314de01d458140698eea01a2493ca09160a01dc594491f941e2cc403a8a7c9237043c504491985c20b8c16d82d51dde46b485c90eb0d3259a405990cc922b502c8ca42518ca60164128490f82665852483c09f2ae61a34ad648fb85ae3bba47bc3f507f63132479d811234923be2ba900091d758c463248df84c242e246ec9f3156e01dc54b48738222042c089887291b70b0c75748b385be42e2446c6bd10ba46aa43cc7b313e521ce7778d4b1d5d217659c884f8d622cea23ac47518e920b637b88238c3e3f9240ec0cb14b51f9e77b8ef105963c123e8c17320251cfe04285c118690f7e658972d057a59d21d7c57903324fb21d6c08507be068c0f4858b075a0ebc3e881870f0e1cfc5f847d18b1607a41ef93410fa10ebe1d681e90fcd0eb62c581e907be068c0b38f57075e0eb439fc73f0082060ca42815b2a0d205609c8ff68e7f3abc39f96d7064658521d6c1e907be068c0b38f57030e162c1d78787010a0eb498b8eaf0e7e5b5c18f96148e7f46ac3df82cf10590ebe0d181671eae061c68591d5102a1cfc1d748159d5e171c947856d041241dcb0a82cf058646ac875871510e520260b98ff28dc33edc71c82c91ef51b76748905b05864352220cff308823dea2e8ce9120b60b3c8b3458b8dba17441ef81e90fa21f9ca3d83230dc208342c5843a8fcf57640658a348ba31b740f483df034602145f885d10f0e061cb5b8bee8f0f08243c345d1810a174451846dd83d20f7c0d181671eae061c40486dd0ae20c8c40a81872816559c0239307030652141fe859d2d9d1b761ef81a303d2059c7ab87e71a16475436e8eae90130f7c0d181e902ce3d5c3f380851896202462486b10d7a46aa404c08502ce3d5c1d681a3075e0cb434591a5074245b44048815a62e5852404d40b053a55ccc088c24875b2f0c11c83ad20ee4c8c8b647e79a16061c947820920ee1e1c8ea96151d5e0b3c8d587150d791e1e2b685c3251e4ad427d813b028a21e22c5c08508062fc223ac6b118e50ebe0428a49044a032c77e884f1c7107a61ef80850f0e07a41f58bf717e2068c04283af030e2fbc0b4881516c252442c58a30875f02141d7934110462d820f4c3f10fce08ec2df83df02d21e1c0f48c170aca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dec03444618596467a001c00301bd114e23c8460889b120c4f1438f91b24652040c0510a76121445b88bb10d21fc47c48081070e46547ab914d06be502a02bc2e100ad094641f82b6814b013c08480de80bf02e4152916d06963d5c18f91d480af0e248c54033871245b2014c05f089a00cc4de803300be11345fc8eaf016241dc02b919d005202948d282c321d60b5c77781051372465431e8455235a47d425982f51415029683b803300be11345fc86511d5d00a602f844d006600a499a91951652137423f80a51671015e019805f0e2a41dc35e844d0052176c4c98491232a2fe475782c321d6486431d937d235e08ec7fb85151eae00ec0dd8fd52c165682019c44d00be44942d8863f007a00cc8ce887300ae092404f8a0880af00cc8ce8681234a16c490f867680671a048d2844d0b6200f402f863f224a00a46b38d6b099e590c8ca86231b4e3abc019870f08f2279412491ad04b60a2414e86f10c9619b485c916d116a22dc91688692cca09442298057071e1584bb594f28e1f11344cb805f0b6218fc892844d007a092414490b90d02469414e8da71d5e00a42ed84ff09621c3c15f89b721d63bbcad282ed2b762812387c44d0b6200f402f863f04920a746d38eaf224a040c77788ad061a569458d46818b625a5c22645b18b62585233bd19508fe2ca22d8c44d12de0352245c1c10449113602f8e03091616c43228eaf0cee467408787f708f211348ca921705360a148d2914f217119de02f848b0b6218fc38a86bd0d761a7434089310ced1a06b709363281519de245805f0e2a16c431f80290bb61af465098150f460a6c34898690492485c23c833d0ea2011c8ca91af0e823d5a322c63f08aa46b4b0d8043198e594cc1990eb24b6096c14291a5233a1a6477790b90dde094a2d8c48b00be41dc3228eaf0b6219448d245b19c0616c48ce86451d5e043c245805f0162121446991950c7a2702328c7130c664864afe46458b62467470190770056122c02f80d501fe048c777804f0c8a11e432891a52476127c03f80450c7a1fac06b8455113602e48d6855521d51946777919d00be4c0c8d691f509662cca322c6450b63380c83b802b0916017c38a98331d5e16c423c82c3138255d4875863b0c660b5c8d791a524763bbcbfb87ed106260a4c15833d2abe371c7ab45b18916017c38a80290bb624c4283448b9c06017c892848b0b6219448ce87f70cee127c22396e10ade128c237870f0d4222b233bce03091616c47578651233a1fdc02f863f045e449440b814b26060ccc45686a12c3e1afc34686770d024f9caf082ed06721d6c6084817924e44923fbd21f232a120459446518b62122c02f889d0fee13e432847f79c06449424585b11d5e043444e87f7234a0a0402f863f11fe280c4f288ad235a1a8444686bf232a5b84a0588170e1e0dacbd1489d9c0644942d88eaf00be122c31f921f232a1fdc8d289e5235a223637889948fef017c3888651ac3e2eca2d8c48b224a380c02f961b008656bc66390eb2c1250ec77785b10c524674328849f25765b84237870f0d361a7439093630d791c3e31f822f12d91946981828b235a42e4379869909661942314c97901a916c606a8e0312f218a48ce448bac2a380c24585b10e1e1fdc24f804528260cda3fbd12520ee09cc02f8633066e585c6a98d212c1202e435080230d760114ab98b048e1f11e402f9615224a41dc139802b024a3bbcbdb87eb0fe648b444e89db234a189468b966f13be0cda2d8d6150b6219168ce8e030c53223459445b18916017cb0a896b024a3bbc4ed89e12349122e06a961480bf28cc24582f5235616c4757805f233a28cc2458a39053200f4504810513763bbc7fb91952d965b84260922a891746ac2d88eaf00be46745198e031236122c51c8629234a127c37a8b39065a485a314ce03091628e423c805f233a16c475791ab123628cc14d8629242e4652314c6290fee02bc777855f825a3fda245d1ab0b623abc02f919d146600a44c88b2909ba2ce202fca330b623abc8d580290bb6122c0a18971234a187c2af9077053200f4b219195160a017c23c93b110de0b1c45d8dd321d6190c16987bf21722cec32686b10cd1017e05580a700be42e41368a1a8abf16c475782cf2355122e51989310b623abc701848b1dde0404504448b9c0628cc24591a50abe09bc496455f946600a42ed855f235a122c8d291ab0c3e1c3c23c8a391c0616c475789c9116e22ec43487f127624654322804b049a09241428297217245b40288081070e3d5c1af914c8e1f28cc2d88eaf235600a42ed870f0a0d122e51c8e03146616c475780291ad235b414d871705ba263c85c848b14122c14039826b1fee29dc8b68775037128e62d88a379d5e24bc8d54a338b6228be75791ab059a449242cc12f1fed16c68d58a2d01aa04f40918135233a3bbc70185b12c36594c87591a50c3e1bd4242885921720a1490b849f165116c67019077058a43ac05c82d901ae46b402285b1232928b6514961b299d28a689291ab14470b2c83b4a1baba245b24fdc6fb0c9127e634d872093df380c8ca981113c5279638393da93c700b431197b72b2259ba4f0d0770c4a380c892827300566044bdb87eb0fe60cdc916889d1a2e59bc4efd0b905d646b24edc6330e22275e35d86a1066d25c638b84991325) (ReplayFast.packedGroup 6 0x1ffc06f80b3243243aa528c9fb147360cc757810101620144b3988390fe21ffcbfb80df08f212c47fb81450a0928ce02b863308aa1a0a4fdc26104d641dc8b683b530d11a0e50190b91c0600a4042912504ce27ec34191ad1436467472d8a2d80ae2eccb0f96148d0742e450189fb224a015c341874185e20cdc3a088ac9453015cb89807f1d5e00ac663907693f7380c89282670052021402b8eef13f646943198683235a5d1c50d8839233a1fc44f18cfa93f74494701810704ce00a40428d1713f620e48ce87f1144e589ca384a279c063abcb0a97f7242e6042341c68300ad288e98180569437044c4e04a0fa7b6015a501c31d2365036606c86bc93831bcc4e049e388f2123cbdb802d23292786179843a93bf002c0208d1a9377246c4dd49db8bfa181c35f49799dbe0b0c76b494d92f236320fcc1f9043d245648a894c939358dc63948f791ee2de24ddd1971bf6120c8c648eb98a623aa4bccddb0586370a497d0e3058641ba48ac085134d2326224844b119123ee31986a104661a2c33a932f2bc2186c971851e902b02e49b847e399fa34c41648cba805f00bc6984741ab5e5404663470f9c4a3a8c28a8eac84cb099413491648e03153c0e54189801a007c0c4453b8a76198a336cd29241e32ea06cce830cda166c2d680d886331d0c18c466d8d761a7c741462b8c7660ea30fd06f1d4e0b0c87143b19f8238e217ad5bf0f81089e00581a080c318ccb758cfa80af015c11382f523560b4c030912485eb41dc8d582f50596449217ac22705a6015a141c2831375089e02b82f5044e611c8d590eb058e3abc1b4c0430e1d089e02b822705eb611c14294ce844f533cc2391ab21d6015c1138815058e3aba113d0eb23560c9c1638eaf196a33fc2fe8258810325e46d8405785ea46ac02b8081224a089c31591ab06d2096c85c9125234a1bdc30f8eef059658ec83b8e03056223641d889148c3f00a40428649020e042c7018ccd23390da68d5912505960ff43a09076844f533c040c057063a0bd202bd1ab010244943158057234a46ac04091250dee00a404290b905ea096c1b48227299e5e34b1d80ff0c923bba113d1ab0102089a1b4c057234a46ac04091250dee187c85c82f504b6382c7014081a3560bd41b48eaf01020a64497408186d23abc85c8057234a46ac17a866d0102460c8d291ab0dd20b648d64081852e45b4701802904b6032c040919d064224c44b8466d946e0da602b91ab05ea0da409a829900724824c224369a34a187c85c825b06d2010c92d8eef11f619b437a87008cdb19343f1866d21d622d416c922d2cd246b247dce03090a1c06c19919c86d3469485c907706d21ba48d682d930850da638082c521d60b648d6869311f6096c129976906d246742588479063e1412380c32d01a9015e8d58057224a18ac02b8a2c8c570b3475742279446449202bd1ab05ea0a6c83b8057059e3aba02fc4dd1491015e17a90b900be0a9402b916c80bf0a6c83b82a71c0600ac8d5862b04b63bbc16290eb05b246b402f82268207040c38049c1a44e5d1a4dcd0e12c1e3a924dbc7f90fd525e671c81011d9925c6507808514950bd617a9125235628a4a678061859a586c757405d80ba01824b2c03d2d710bd64b88eaf05ea25944db832323560b3c83b8029010a2f144bc86b1178d26de17a89711d5e26dc014496585ea00a40428965065e2ef24b2c2f5005202144b88eaf23560b3c83b8965137228944e489ac9373032c01449b78196289a328c0510ca125963738eaf217246ac0148e03004e25948d2861f242e032cc088c5e92cb3abc38b8965233a012c08793c92329259631c824885eb25c475790b9235625944e08e03136e0bd44dc91ab1d5e27044d68e02936f46ac85c89711d5e25944e08e03254a0bd44db49c184d645b47fb89b9028a04b48ce8eef0d2a46b416c918293733fdc219833092cb25c475790b92356270470182f5137242e4b4b91a504da45b44b289c9876a5fea4e0c029010a3abc8d5826f04d646948b687170e1a46748d6810f0d2a3bbc7fb8433025a290a4ddc79f22d926e685c9077254a09841318e03234a1c5c386919d235a1a547778129136f3fdc219848a935b374cb4b86430efd265e7318e9104d636324cacdb11c72043c7f74993963e2a9a4c8c08514f9263e0cc820492f31efc3a88db289ff13fc38c4971924e20544b7c32301a9205640a833092db31240428b4692cb122c7fb492d844a0802493c32701a913862708c5691a7515cc53427984f2234c8b2825f20dd246e48d918f090a37e248dc47f090237f2446c88d233d244e489905306823c4a489c33f06963cf2469c8d304f11fde3fb919891831fbc46048d384da098c82d48bb8afe0f12439c87316ad22a67768e15059e3b5a44ed06923120b3c750488da0de0b14871487390e6098c1378dc290e741bc6fe8261216120c62858ffc84f342c481182792145205e8cc906d059e3a923fbd0e1058a41b23bdc0af02022592380c7011cfd019e144828700cd1d6e3a292608e830a7c21b470f997e091412483b50eaa1dfa340d5810f0903f64358ec880cf22a421b406381fa018c0334677922626b2328c02700fd00be0178cba820719446c681031b311946083810d1c2916c6349825280c7018c07e453b8a8a1df2248cd651ab6145466d40698cb6)) (q (ReplayFast.packedGroup 6 0x3abc112822103f602d48ea920280bf00a4c19858c8007012c00182dd0006012c0198029010a019c8ce80e1235a017c83b829b234a1bbc2af8a4a80bf380c12d804b00060b5c85c80e1235a59cc41c87f100ce467402890eb006600a4042802b00f601fc02f8a4a81c3000c172804a80f7048c46d40678096000c0198029306604c44534003809600cc7018029010a3bbc00190b90522469403d91ad00ce46743778485096602c661391f51875019e03d804b1262019a03dc04b1166000e7018eef009e096c025807b234a02c48d69669147220e48ce87f10ffe1214259800300fd02c6777804b1c0602c48ce8cd501bf1214326804f00ae485431b88391d5e19143f89077005601fa058ceef0162012a03dce031dde013c12d804b00660a6c83b802b01be467409291ad096659a441c87f10ffe01ec07081a31fee07bc10f41258096015c319845481bf012c14d907704b6380cc198a391d5e46b41618cd4809700cc7019125009603fc083811304e63bba025c125224a00cc7018029010a012c06f90b905ee46b412891a505021bc45e242518096049406f88552171037e0198029010a0494701912504ce28945e18bc50096037c8ce84d701e22efa06fc029010a2164512404b824a44940198e030052021402b804b01be46941408bc50de246b41758a2c81bf0494892805701be331cb0f88ac8097380c777804f024a44940198029010a015c85c8267178a012c8d28d170de220e48d687f1144e331c9ed90770c7a00acc08807e8097380c89290b904ce015c31993db0095049689280331c06094409280ff022609ce8ce8ff7044203ec281412584a209cc174827311360bcc092919d224a469437d803300520214701848511a6309a139c05705e604948ce9125234a1bec0198029010a380c2428c27093e18f412d827285e70944179828b05d20cda179c0570c6604948ce825b224a380c014808504e742e450d8a0f235904961289125006600a4042812505ee46b413991a50de22164525427384a20494174812505160cda092c251224a015c13982af2c3e22b405a81252a5d09ce02b84a504a2449490c8337115a0a7c09286e284a309448d291251c063bbc083825b0052021402b8273235a1bc44f7831b0c7a211441e8a5f21d60a0e34c80b3056d09ce13982eb00ae1a6c501427384a246948928e031dde041c12d8029010a015c85c84a50c921bc49ed91ac84a3096c02b86331446012c14589d681bf015c1ae83368097449477791ad00ae18cc7018107009e00a404290b92cd2270441c919d0fe21ffc4f1921921d602cc4fd403380960c94025803305ba012c7018eef01b200cc02582d321d609440258e0301be0a0c8d240df81be00cc7018d6d1ad2015c31994db20ee09dc3a042519c0600cc02580df1dde09cc8d68251234a013c179919d090a15544608a2885e7012c139832300cd094602780570c664d6423c82d321d602cc128919d096628a44db80a484a302cc23c98331d5e5fdc3f6869904a109ce02582df0065037e18e804a81b30424080919d30663aba033c0d900ad012e7018057224a17dc025806704e60a0483b91a50e0a1c441998cc711f622b2033c04b0bee00cc0338eef13c20bdc42a8721025e0ba489290eb057e5762033c04b0bee1b9c8928e030052021402b810700ce46b418d8847108a1fbc3fc80df234a27bc90b907700565edc3418a2681bf013c02b86330e2246742598a2901be11e424080af232a51f47574067820e013c3738029010a015c3838705233a46942428a290fe2212418d404b80660bcc12d85f70dce44940198e030052021402b8eef020e18a48d28067235a1c844f7831b14a2211c3f7804b20ee00ac16497b71d5e1a0e23c896a80971a8431e828700965b8490f843f086e557435f852b09f2100c10e40678c52019a2fbd1250066380c0148683234a0a042fb88b901b60bdc4f091ad0de22f745198a2b021a044c757919d0a0e555cc079482946708341098b5b154206442b4942a917317dc8928e030d064694140803300ae3bbc45c91ad13de18f45198a5fa432015a519d12500ae28b68758337057e331c75748b985d60cdc02b8cc7145917de01985f705e70ba4179843711370a1c19b45f7a24a380c34191a5050200cc01480851dde041c51991ad0c961bc44f7831b108e211445c889b14be467424284b30bee59ba52fc0570c7a4864528d125066e0a1c4569627087d28ce34180670065280e02b961d066d019e1758067066d1d06034916c8d0700cc02b86330c5228b466389d68c530a2c149843705ce0cda019c033064a00cc37390b91c0600a4042912504ce1a0c3a091ad0e425d1c9168845063604343148eae8e8342e47018033224a1a0c8d282670dce00a404280570e0e467408986490e823bba341c2670052021402b87050e2246b450d919c806742e47018a030d0600cc8d28a51235a297c77782d721d60e3c5198eae871f0b0c83b9217071d297e13780512cd228e441c919d0fe204242428a2894a30b94701826f00a23bbc058919d02121214c6e8a28816360cc75780b11c0604041378051045218dc41c84790ffe27ee06f84b109f900ce34190b9006627ea519c12301a900ce170918b1fee10cc01949fb80ae18cc34190b91c063bbc51991ad14a246744fd84b30212014402b96731072) (q (ReplayFast.packedGroup 6 0x4f7491887cb0bba2dd43618b7101e25baa088d275186e0e6408892b70933228495387c6873330dc619878b0b720e643588ee311c24b2c918849913d22c7224cc5b90d623b8c47493052f2229ca1ccc39909821f1c0d388e111d24b2c982949707e662648ee8a5487331e2c2dc87650f8e069c47088e925964c1491887cb0bba4adc55d86c3156e0e644f9448f87721d54a774469810a2cea0c0c56903025c5222cd1dd0475115e2b0967a884716dc35891fd23b90ebe2dc928a874f53ccb0c86fe872f15c43be4375846a08bc1bf4371924a08ea1aac42508463efa148cc4b010a2d220fdc4df183d073e1b882b2834f1704aac412b8ade1162070c173202d037615f90f681a315bc22b407b9d3e445c166918080eb05a4713405ba4ea069c59e81a701ba04ac03a805b256a08ec284941f25222ca45798b3b1412158c27894c91665016e03a805b0432282203ac075241616d495a823b252204ac5798b3b00f60a44588407580b6085c53b81cf01a2016c218821701fe0374594807500f60e5c11d86cd062237a2068c1fb039e016c21883eb042e03fc06e812b15f2247c0c8807b162a505411d86cd01a21af442e820901c107ee0e780dd02562ca45798075032201ec588941504764a3c27786371665073e02d83eb1675037602d85770bb6273c0e781fb01ba0dd4a0f9291075a0ed41aa868286eb07ec0e7805b139e085c1f5868281bb037402d89cf141103760d380dc86ab623c1ba93d70f021264a4740dd86aa07ec0e7812b00b629dc5798b39042e507c47784cf166603742c0435583f6016c53b95cb167507ee0d3805b039e2ce44e78a0907d62cec0fd8b332e0a170c11d83e9072d07ee59d812b15e6136c06e853d2902161c47081fa839f016ca01842f0c8104ae02d82112416167cac1812b00b6084459e80d52c1a3912095c12b034f176c03d81e880e701cc495807714e904ae2bb805b31462cec3c5807b1622084495a823b24de4a8c53b407b87d2016e1d7805b298e18a202dc3af010a30dc1d785db03d20ebc0d385ed30ca617c03d87390256016ca0641a7875e021455c83af06aa069c2478085074e16342348757039d17b604285cd8fae2dca2c6c0853046170c234c58d280231121d3c3af06aa11a20d3c0851b2a069c3fc8ab9010a11a42c68c23134626940c893dd0ad61ffc4138bc126620e9cb734469810a54d45b941a79b2a021410d94030476069c55c4355875e02141aa848f0bda6094107941f099e2ae40428c33183e30d42348c2c891f0ebc0428ab9075e173424787ed0476073e2bb85c3039e4d54681877e8b9b1cc43ab85cd0475123e3f6823b251e073c8df848f0efd1fb61d78169010a290c6198c350f16207a1aac3af010a0d5455c87ed214a08ec0d3c1a70e6217364738891104205a42e641a7a8de02143d98169010a17dc0d3881310174a142e6c88303c90ebe59e8b1b075e1734a48989b101621141fb8839255d21161d2839d14e120e69b68af29017531c1d7cb3d075e2c6a3ffc4fb0d160cb4a3783b91f4a47ea3fcc577214a390c6ca84fb2f9e190434483b924ee155c24d957d19d604fcb8743af8b9a0ebc10a8e430d7a217480b43af875e2cea3f8c195258d1ce6c32807b0e72527a3f6c1cf0e831d5c7dc4073834601cc49543678e2e1dfa1aac577318e4dac27a86410d1216741dc836706aa49dca0d855b0aae473c405849a8b9b1d042e68b3d14ee2c6c50493d315e603661fc80d88e83068c2e685c50aee2c6c5048b3d0e822ca403a94c716221fb4369874f0d9a570c90f8e0d1bde0d1c6e647ed8756068c11d818702da368c7a680ab05460c3479c474194122c6ca1c93e309d22ce44c48b32875f614453b4397967a0e5c588405b8776617c1d7807b00b60dd4a55967e8e730dd424c93d68b9b2cec58d8a090b9a2cf2371c513010a05a44c946838d7a035444798d91d79192678498eb203519166278085169918de1d088808c53176c0f445cf83a606442e7437386e634d22fbc3a71779173e2b2938702d23e8a139c27315f916365bb808515e915e650b80851401157e5b8808515e115565208085140d0e3e4178e4086bb0e84587431ba8022dea116c31101963bdc1168e3285e7285c5278a4d14aa4d4c2de98f685231ce463840e5ab3a0392128c3f504a109ce1fa819504a31ac4187975b25da161c99541fb909e3b8a0e1c40b2195049626d980680f7082c03d4111a8022a12070d6ff1bcd037e2e7876528ba4b1206cc30d30a502d608581111af902c60878e1080cf019c6c5407b8af24d441b3948a80cf37cc6ec40619b0636441628d8480bf05cc6db4057810a2c349ba8b0a8053013c0e140038066380c025800300520b5c8758057234a0cc416e812321720e3c75740578096015c01480030066157c64c4029809600cc7018029010a3bbc02f919d00c246942428067235a12cc37780b080cf036416f82d9217243ac13780de80c3017c8ce8e0300963bbc06c80330052021451191ad096601845248a4523ea5e12030c05f233a3bbc51191ad0966015c0018033005202140308c2c80bf012c0018033066224c40254003809600cc7018029010a000c07f80d91dde019c02f919d2fb6043c24f95db1d5d017e025805f0005019e701804b0006036477780ff006600a404282a500be4674bed810f1fee) (ReplayFast.packedGroup 6 0x1312299c0352ead147e01a97a889e700d482b44d5806a5ac223ec035245d11ee01a8d6c849f2294127408f806a023a211c5532995104e1a6986087df38742c743ed8ed64ee21f4c3c30f1903be38580ee875f0fbc7ca43a3877a5a621c5ce771e2d0dfe2e0971c860f100c18384e304a24adc455880d076a038c4c380db2502513211fc571076a00d420181df06e25cf41ba855b265e5134c50823e86eb147c6b78782860f5b241838a5c86e703ec0fb94a6860f0944b6492b711424a9c18343718f425382183c7c714b5094656a81e504a10b4606d898684a35b2412881a715ad0ad633d868484a3100c4fe89ff0f161f1c3b288e111d24b2c982923128b227dc36180fb2b6e133ca2d41e5806a0ffc0ef87971d960f8a0ebc0db0b76032c2719602806b0fb401a417583325df40ba817b294e1b420eac52b1885073e34493d8829f14240b484ab112611f40d4414d864e1754a5284f3286603c42a5859b0b5a05340a7925083030fe40c04035806a11a401a83e91869051e43a80e38e621d5c1b840bd95f605a45484035a4ea016c01a80bd04a202f493a805b006a0fa462640bd80b600d41f480bd0846038c08ac085166d038e02d9401164102f605e83e9006a0eec2bf805b122a051c0718115010a4dd41868a0c822b0eec2bf805b122a051c071819903be07845908a490b82032cc4989e90fbe036c61c817b25f6072c5e1806f012e0c24612811509aa200c59a8804828f253c04289a8817b0fa405e8035074502f61f4803500b614ca01ac035017a021408dd275167902f693a83e9006a30da038cafd010a2dfa01ac071006a16e405e811b03aa0fe429b907b2e3e0c1c9568731010a0fa402d81cf028e0884582809b10ea1f4a0e7c1cf259229520e7c5b907f214dc20c839b20f60c149568731010a4b24583809b0d1621d40e789c683ab046c1f494011635046e01a811b02e30214579411b806a0fa45b94071806a01c402d8411043e16e420983f920f611ec77182cb059a05cc1e48e3b2c363df2038c03507d201c45778d2314e501c601a83e90b9900d693a803500e203160428b3c80e349d401a83e9186d00d601a80c500e207840ef89e9081207dc08d83bb03321d5c0bf9065312e0dd401f94a882370fdc9ba959f061a14e2062d23500e300d4208878b0b7202f402d96d93092021495593750e620c1c43a8a6e806b00d42b8875703be01c40cc83bb03c205fc83281cb06ea111c467407187d200d43ab80bd00b6046c1128071140a29cc3b2856930ba5c541f988a323ca4cc443a8e3d160101c602d83e9044a1d5c2b885b900e24adc06288a107924a9c47c91e501aa3b8c43a86ad0b060b5c7ba411b87d22c6c1f480350eae15c405e805b00e215a495b88a326625b640c7855910ea17dc5de81ad00de01e460f84f92cad01c61f48ab8806b02f42c68035047601c40f081df0afe066402d856123ba22ac40681d502e224ec49e959f07e623e44f487df01b62c740bd92fb09b2625c580806f0612046a0b8c07103aa16e48ee88a1254e3b8c35688ab101a4a1444f92cb0f1615841d787310afe0eec0cc80cb03ca0584c4b817107e60f1c9ae837f0ec60dca0b8c19900e2032c0f28161312e01bc2bf83bb00b623e4a3580db099e137c0b8830506121d943e586c30e3a1a2c3448bba83ab16e48ee88a1254e3b8c356878b0ac20ebc398889f0a1207840ef83bb0332016c484890b0eca567c1f988f913d21f7c522817b312e58ec04b803d14820dfc9b783cb0716418a038c3bb1f4100d62c6878b017a016c1f48225006a29cc11d8a050ad24774acf83af11460fcc398933123ca38fc43a8b00806b08ec3c585b90a1215848ee83af113e228445188ab0e621ccc9428843254e4cc44068ee30d5e05cc15a83c907964794ad1818f0ab621d406d82e905e200d40b4953d03ca06a41cd80cb25a221e201ac78b075e16e42e589f31242248c54b80cb2e3a0c243b28eb103ca0b440ea81d7022a224c32780710069163691a98af163602f4c57823b0f16016c2b083af0e622ae40b49393177a21d4b6c458784e25a143174585abde3f84c5a88988b033f84c5e95ee8a7b399c81798a88a73158452a447b91c240dc47442919cf20b3c82040c58b724adc0b99900817b016c06280bd07d20a4205ec0c524ea016c05e83e9189a09460428b4a817b031402d83e912da03141f486b1017a094421184c10a721e2c02d8b410b7a4da2128c0c5017a0fa4211805b280211ec0c88251164111ee02d8a7a8847016c1cccb79010a2bda05ec0c500b6108c4b6805b018a108c1cc89d313aa02f2211c05b07d20e64062989313d248d406d8595164211ec524439987d203141cc83a380b62c84c288a7a8733016c06283e90a65060642d853724264b2c2c385852d1903161f480c5030209ce0428c3483030fa40628469164904464c88ac0818b04440c080c50f164b0c47a93050a7e02141cc8a7c830304440429275169e49d40888085061e060453f84c1168a09cc2bf81e1010a256c4ac85b903325f3450997c908460e8c3c48b0d09e34bec3724399898247745a1411187d249d41cc8c3702222dec179d4011645044693a8c370f160e642dc81110d623b8c47092cb257a2bba088d275186e0e6408884c10f1616e493a87650d621f1c0d382f311c223a490992cb260a)))) (q (q (ReplayFast.packedGroup 6 0x16ec2f188ab101a032c025989301b60464184889f10fa10241f488a1250a07dc0ef840508b64d9cb1f445b8f2e61dc04291f9177510160488085028e03fc1ff818f0b76178c455880d0196012cc4980db02320c240ef8797081261dc1f481f723f22efa1bfc04b06fe063a1f4c091028e03fc04283ff0b76178c455880d11424a1444f887d0096624c06d89871876309c568963e831f1f240a3809708120fc4b9e4091809627a4025819903ee10143cb83e9080a07dc0c787c90122045a202c7c9028e012c042809704e748d4484418f809627a4025819903ee09cc3cb818f07d3003400f86e4831f063c139804b06ff07dc0cc86d3268201240bb847284e7051c04290810f92012c0cc85bb012e26844cc8909135626bcb16820729a2227a0c7c7c9028e012c04281171342268c48489ab12f6514a08bc117028e02140c78a55146205bc8ee880b1141063e91a804a822f025c3d18147009616ec04292351216291c4148a4b0eca045c2b085db28a61b1426b80db259a0fcc47c412b87e6525a068d4e307d252b204bc147010a30dc207809701ee03440a3827281a3012c0c69893080a1f1406d89e90dce051c2dd8085031e0dfc23c8689185a266c4ce84d90f9e178c36486c711424a9cbc187310e6e1cd409580d10bf622d433483f1049a48421bfc0ff0b7602141ff85e3113e228443e9285185a0dfc60f418f828e063a202c147010a10145fa88951889101611d81472a62063a1bfd63f0b220dfa08bc9e91489025e207804b246a03dc02583bb0332025c0bf875720ca1014bbe92170705025e0a3804b033216ec04281e1312606344f4847301b605ecc4b806f012e115c1ff85e1022e22aa207c0850096051c91a8a4281ef051c04280f7186e012c4f480ff028e176c0428503081e30ec26c83f12339103e025989301b627a40a3808518d6138c44f88a1300e4a9c3e38c3c86b3310c5f99531189d03de0a38085009616ec0ef989313d20d6406d8a45149e03dc525440d82fe0eec26a440582fe0eec3ab9065243e0e0a1ffd78718410f8626b8c2c86f708d4117837a86eb008422386d3031507962f281e4862f16ec26f85e911790bdeaf58fd884073fa47ec83871f39067e374912c828f4d0c025c04b30f2067c29b404b809653f418b404b8096067c2ed8147044a021418b840d2632274417b837501b64d6c2ac86c314622a9c95b88a3266238fc5d7889f10fa260c101840f17da140cc5c944f17d10dd60428aa70326061c5f786e32a7a642c77f43178812012c0cf80850bb6051c1128a31154e4adc44f8bf7062e2fcc45193311c7e2ebc34581df0326260c4c281ff0a92156c4f38bef01220fc406a9236862f5a9c06d80fb024a2fb20cfc40500960c5c1f5819f2faa1e6a18bc19f0ad24adc45193312a1e0c5c0258c06862f067c95b88a3266215a4a878375033e4adc451933111424a9c942804b0b760f841ff8e3f17720efca558731062d0ffe0cf92b711464cc445092a705a238fc0258bb087c3012c0a38a3486eb067c95b88a3266215a4a8783750096069c6024375833e4adc45193310ad2543c0cf92b711424a9c0a3804b147e1f1c51d43178f52164c1bf42d1877e6154a55419f87fe517c025819f07d65f540ed819f07fe0fac0ef879707c25f5411d8147009627c48ee88ab101a0b4455894ff064a03546d9961485a3012c37384e305a20c647fa419f833e2b5a15ac16f062d067e0cf81a7056a2b640a380cb06ea1cc49fd88e9260a516c26784d90bea2b3a1bac32501aa3abc7228e87085e0c24a558a9a856b051c2dd8ae92bbe516c45092a7111e3b8a0cfc14713e90676344970e828f051c2b498af256e228c998950f0096063e0428bea828f62bc29b40f78d8a135c3e740e3806a3fda025c1df0096021407180350bb6063420496d906e20674b9e8549031e067c07b82b50ad24adc0a388a3266212d43ab83751b9206b40b0852d261a485c2ce846b0256011422d87b30d7e168e1939488896b0dd4a9e823a86eb02142fb40f7806a1d4425a939701ed0ad604280e31571012e02585db01c65b642ad8549006a1024b9e81df06e202144cf83b906ea1d1cb7440ad8b3e4cda025c04b01c61e5c0ef80350bb65b642ad818f0a92168c9c880ad0ea20ad429b45edaa565bea15ac03503be10241b885ed256e228c99888a10ce2227c2b485cb010a25dc5e48bc10eca54f40a7839b056a2eea2f6d39302d208ea15ac2b50f0514de0428ab8860f1e4429b404b8812038c01a85db00960cc4af1800280970c1c2f6839b0bb600d495b88a3266215a40c981ad00de012a2f6c307006a021407188c30bee32f2183c08501c600d45618ac1152e1ac418586bd224109462199614847f05a418b40e3909a038a0f2c79f2249038e202830704a24adc451933103ca38fc07188a1250a2f4c18b816102d208ec2b8823f088e14b2183c1e52d9229620f2c1e5060d01a614980688b9b0cb448343ef859a0fba01bc349006d170601a924c8b7b00d43f24415806a10522dac085108900a608480288b2b23ac4e444e181fe13820f4c03503d1113602d878685030a04226458f806a448a2c6c0351f3d160e3b3875a8a7300d4aa24537806a4d8a1c0c03507010df601a837c870700d41c1437b806a0dea1bcc03506f10fc601a83f0831b18640c644c58f26) (q (ReplayFast.packedGroup 6 0x37c89d932d286e0164329816502d607640029666896b10e403f821c89570e84aca41f5857207d224cc85b10c221f49829658881f0c142078434822b045461843e189ae0f840428b3288d7012c49d445b9306021449c444592ea021449b444396a60214576419f833e44a489986eb2269067e0cf86f50dde44e20cfc19f225510d678c86f30df2472a207c6f10df6470a203ccab192d10164198d1287ff0354a4443e9885a203a1d9d8f51f610ebe7c39827057a3ec21bfc6df30190b467ba82d11f7d0d6616390ce862f10f413981330c5d0c4ea05903e85a302e48ea416385b20b5c0b142b58d621c0a139c585086d09767c39017059e391211fc3ad1625075e0eb883b14ad08b633e97a283cf1714a1e95530a01076e4ad805313b9075eb9484e118e5073e8548dd504ee40b20d7c67d2f5503e62c4878481eb03d407c938283531dac2bd97a0831f097c6e6417580960eb20b4c2190875057685f826f2381053e0ae814f3032217a0aec14f1b9a09746ea414f9bd26064827412b8c020cea092c72d2da103de26b84e3141502f67bb83411ef1025e166911c80a702f404883eb110a176c0258091017a025c02980ff0476049405e80910bb6012c02980ff012e5a5411d804b0bb603dc0b4815d1505025e4038096817b024411d879707d602f419e816f02560f041fe923d063223147ab84630e6205d415d814e82eb003c1ba412b8476014c09580bd80a608ec2b080bd03a616ec40d85e0829f5fa43bf952b265d02f604883eb04760ff418c80bd02c204746e388c526f253c208ec3fd07d61d447c596a1015a17b205ec09107d602f41e083fd086e0c741828319087248f402580530f2e08ec2b085bb029e257c5b5846316a2178427180cb05760c5c45088ab16c619c4406811d00de480c28b93c52501053e1f587512d4206bc1c1961f2b7d02f604883eb00a603fc11d804b0bb6087405e83b5259d04ae0b7833d01fe063a05ec04b0bb62a0c0b480f6812308ec2dd80910ac2014c20385e0812302440a7823b0ac2012c2dd8401017a04ac5b640bd847615842dd80530bc22284942831301220c94200823b0ac216ec02985e111424a9c0a780bd00962dbc2bf83c105a253dc7d58b510196161c184847d1d0d0246949814f0122012c5b6823b0ac216ec095d5d318390246949812b029e0244604412b829e012c0958b6a829f4a4c0ba8091029e31f20bac175029f053c05e83b32a31053e0d4804b172204ae0d38052817b02f411d91dd0ac2014c09581a92526053a0d4c23b00a647744509285062504ae451933111424a1444f921303a605a40c8942f2e32079a05ec04b00a608ec2b085bb0bc2228494280bd047e2a0a05ec5db0096014c07f821d076a64342ed804b00a603fc10e823b0b7604ac54880bd175208b48f6831d16b904ae11d85610b76014c2f088a1250a08fc02581a7151d014e11d81a92a3e08ec0d4929300a604ac2b085bb2ba628fa0d4c23b0256012c0298a1502de4a4c510890112061584a928a1f07d6063c2bf83c107fa231439887bf015a1e04bf5862b265d063e02585db01ed014e11d8053025621ec8ee88a1250a4a4c9fe815d8ac25a24ac5414fad122baa029c12b04764a4c029804d10f6158402585bb029e178444588a1114605a495393312a1e012c5b6939305a22d42029c05307d610d402983eb025608ec0ae812b00a60fac0ed415d80962a0c0c9953d073601fa029d293025608ec0258053172a05740bac04b172505761098561009616eca92878b16d60c8c3e388e111d24b2c98292310bba2d9c9118b6280a7158402585bb029e178444588a32662014ca878b6c80a724942dd85610bc2228433881690a3218b43c58052829f012cac58b6f2b362eb20a3c03502b904aea8d823b02564a4c52e95a7006a012c0a38a1f0ea23e2cb5080ad2a5659820a3d2930096288450e85610b7612642f040538e66014a047c235045e023a095c3b5006a01fe19194f480a715842dd85e1114219c425588a3266205a40c981a9005a4e4c221889f2596142402585cb0eca053c3e588930c9e014c03f87eb0fe6111436289690a6904960b780f7830e08747844097809a08741d74091ab4e08ea025c091028e021402592f5186d012e20780ff009606640a385d90bb6021404b80f70ed24c64977883101b61b0c23384c3186602142718c6b113e21f425d8c2c81ef02440a38840812f103c07f81470bb6021407b93912632025c1ac80f7028e176c20780ff2632036c2718c6b115620344c340978ed2025a08bc755070503de2078091028e16ec0428c4718a2158427185df11424a1407b82b517ed03de0a38091010a31442b089b1136603dc20780ff028e012cc49840902ea61cc0eb40f78122051c04280f70096103c62884e30b7615842ef88a310ee1e5c2bf8c2b022e27a461f411783c226cc0cc811709e22f2208bc0773211025e01a91f08123012c048818f0f2e077c20489e930ee0dfa048c04b13d208ec08b91dd11424a1404b804b0122051c0428125039e0ad45f54125822e477444f804b028e0214c4980db185a049461940978f92051c04280971346477444f92cb0ac21f240a38085012e26bc3c588ed130600d4095973c822f1f240258147010a09cc08b4091809627a4048411987865072048c091010a051c07f83ff031e) (ReplayFast.packedGroup 6 0x6260c498b303860744167873b1cf90746880833f2221070e1648d08831334bcb1a4183868240a20c0c42f1ee9058e2168f2c81d703ac6fa40f794b2032c59c40e981d2319c07b84d918e503de52c80e981d2135c26d8a5681d3294c2718c6481c7016c97840cf87163a14826408382e6402200ac0cf010608cc11a801508160fc41ee4015819e00540c18083135e11ac4b089b1280224ea041c015019e260c0c1893b009625840ca80f7134605bc04189b124e20fcc0f9408392761584025968912c100560418183002a16e40b180e3010a0e7449981952a9a5ec40ec856712b21cc4a02893e810708d41198531002a058c04297b112b1005600a8270803f3ec47c382c31c8900560b180e90306068c042822f003e003400d8235002a03dc0c4808302da3d1478d8347118903a604281811266003c042801f001a24740cc80e8830303dc0c18163010a25242b0954c81ef058c11782350e9e4d043ea824a81c7033c22d81db030616e404280cf12a203dc48e856907561784be4889f115623f49098863083e106418283f3114a038c06d80ed038624cc0e8971081ef02141198235030224cc2989235312627a44ac80db128e03dc5e74181810a0e740c083f5032a256493d81d1038708cc11a81c283b7076c138c08512a9092e117823504633e1c7ec83472035076e0ed9275010a25440b180850306033c4ac89330303003c1fc8181010a185c309822f073a0cd469193bd083a23f448e8445060a026c1e1841a83b708cc11a81df21b506361378dbe830749d40c141858e2a57d20c1c0cf046209c412581db031a060c067845b060a0614067845b00b608bc11a98132abe1d3c8634185810a24cc4aa878b073a105c95e4183819e116c02d822f003e003411a81850416060cc094185a56a016c117801f001a08d40c5818520e909c606782708497033c1258271936202144ac424b819e0fdc118c3ad1275080e8308ed2831b033c0c6891483ef4a44b139438831b016cb0b818c83b7033c48a418d846608bcab541858c2e1814948876082c7033c22d40e3846608c407140cf819e0fac91e40cfa47a058c91e80cf045e08c40c28973031a10bcbb1418d819e06144b9822f046209c20c2c3bf17b204740c2843d07e608bc11983ae830b003400d9884823b08bc119853c819f061408e80cf077e0632067c11d077e033c08e8185001a006c21e988517b1033e08e8185247a08bc00f800d003608c411a8421031a033c1d1873c831b08bc11882ad0c2608cc3028e4b0d161ae208ec3fd247a047402d897d12fe24dc025895d03a64cb4a2f8980823b08c411c8235045e04742178e6e830b48f40b1c42d086208c411a8202823b08bc118823504720e7c82e91532041038e30680f105f102fe0078233017d034e88b90dd05824602048d5e1048a010c864407597e202145894021801e1efc31585c50aee195a00ec5850862097200bd0490475003e00b86110c060c3c35d9609001e01d41ba830e801f0c3c191800e802f197c007c30f031a003c00e80cf03ee1844301829501f6100cad1944d0042005c04883eb0d76092a048c6110c2a180c35c824b006a10bcb69401780420a540fb80fb0806007400780e3289a15240b1818d019e005c30886030eba1adc03ac5850495008614a81f701f6100c010800f289a15240ef8017088e180c1268075030a33142ce852880eb180c007824d031a04741da829503ee03ec201944d0ab61524acc88c9099e112422584cd0d86034c223807506c21e0c29686650476076c199809111fe254c4ab8311074d0cce4ec89d509861ac437e4075831a1844301801d001e047435c8035052a07dc07d95990806033c00b844726f2542cb48823b128a014c48680751251038e0c686110c061aec007801d019e180c0714295801e0074067860306660ddc071c0e3063a0a521bbc18d0c22180c35d4333831a005c308860302c60dd435d833286eb003c301824d29ba0922199c00f003a033c125805b043a3dd20c6c00f003a033c00b81f70c22180c19286db031a0ccc277821d07fa38bc8d886bf049a3dd214ac249049610c484140e3801e180c8648e4b006a0932069d4ed03ed005e00b80e3061e034c1e08017001e1854010833b06ea52c40e297d7052a080a069c0d3061e0f0400b990c81a7005c069800f0c22180c35c8ff7006a093484181631ee90c3e4cf80851289005e0fb89e9002e085c4e680d3088e003c949830f0da60fac11d81db06ee0dd42708911129e262c06597d886ef184430196a1100e1aea187c017042e034c18789cd088e419411d81db06ee138602985612ba624d21bbc967129e50044ec430f8c06184435f800f049a092c2188584802f005c110424babea058ca44401781a607dc308860309c213bc35d8016814f15fc92b9648802f07dc06984e109d213bc02d857f001e008400e860b002e0c3c0b195f50d22029c278824b0d020eec9eb855b06ee072a278c00f0c060f0c3bf9649049a0ddc2ad9896814f003c00b8299014d0c3e069805b061e36f44c6430f83ee13842779691061e44f2270c05b03ee184430188c9066650e436d82f105ca1adc864430f8cee0c44187890a89871d944ee44bb9f1e3e3419f8f7083b30fd4471416b89f25e520b2c1812759037ec0b8f8680b30ca415540058f16159428483a50d96))) (q (ReplayFast.packedGroup 6 0x1e5c11d86151fda10ac17a46158c2218fc22585850b7a0fac1ec82d527025bea308d6a10b091836b598e8301d23fba2c2c3eb1b65112e1f5876f089657843df444b8ede0d5c1f583fd26f24d3a1aad0e92d561c3c15f8f210a2a437a138c1d9047507d60b98f8283cb037402680d483b35aac38782cd1ea6464428a91a88313466483682cb223901667f98f7b05963eda00ec0dd065e01640ec805906aa01640c4801d02c203741978cf51c9600d443d843d303609c409982c52d022aaa0c4c18901ba0cbc02c81d88313037419780591c96354c00e803519ea0d041a78f3b2c7a422a02cc01d02c20f2c0f28d1d00b2079406e887b065e00742c2840103ea18241f580350c16419c0d28dcc80b30f240f280dd10f60cbc00e8585080207d43048d2107960fac01a818900b2182c22591808c1729c45598ab500965722225c1a51c11016606e832f006a21ec1658aab00b241440d28dde80b30cbc305916f072242647da80590895182e1c281a51bc50796305842f202e0b2c0f2460b885e3e1a139c7450ea6093a00ec0dd065e00d443d801d085e09ca18bc2eb05261c6a139c60d1ee9007643d803501ba0cbc30583cb0792007443d831704e64c5c68e8bb08c1b4c5c3f3401d81ba0f24197843d003a0166197813302760164175871e8c17392c98b83de83eb08640f48b36801f003c0fa40f5801e03d2043c00f010d0466007811881cb003c0724603801e23ea2fdc00f27bd17de007954a8beb003c3d3424f801e093a08fc00f023d17b600791488bd3003cc4545e5801e44622f0c00f2839177e007932e8bbb003ca6245cb801e2332211c00f084511ce00784728b27003c3b64591801e2192044c00f0111162600791f88b0f003c3cc4567801e20a229bc00f297514d600787588a63003c6b74529801e48fa28cc00f2719145e00793e68a13003c97144f1801e4a1a270c00f1195136e007861a8047003c01144c3865e0372148d8f92f120b14148446b9622012c5b242198646086402d947088c315042a781cc88b741bc230911e88970bac68c871a889357d416c9488888f0e7c88a417182e22dca222d081184a30e42698c48883b141c0eb9612883747a4b1e40bd883634cc05e441b9df23bec19f8ef0882f231458443ef80b602141f78bc283a307446ab44139b8e3cb21f9c22107e63fa21fcc39d073e2c021f9c22105ed0fbe042823b2a3e2d4a1dec0dd07e10c3e6ab8d13067e351a0e8cd13069a35ea067d563019e03ac1a7834d1b8e0c3c0e88f0c87670ecc74e83471d110ece19f834d1d190ebe02981e887170ecc7e243879b8e3dba19ac431003d0c3e6e3833b1e3e3c94005834d2aba3c2a0e7c2851969063e0e791b704d6063a125ce4b2ac61edc0678413069e41520e8c2bf1c35070e46d907681bb0ebc19a80dd0496070c1f5888f077a10f41e48172838707441d0830f0386068c01a9317307e092c1d7833501ba502c1c3829d050e40446dd900511b23e721c3c8531f690c3e01a81c328160e2c187823b01ba1922187c38b066a03740e880350386502c18783a102e6586c1c3437786923f9a125c33501ba070c23e837704950c3e825852d0ae6223a125c1c3006a0cd406e86d704960fac447424b81ba00d40e186d7048a11f4ba983af07160cd40e8817307960fac187824a875f070c01a838b075710b41d3d8690efd0e8e1d183a706820fbc78e43a7a07a39a21d1ce1f05820b1c1a08e7a8717003c06e81c32ace633c0048fa9006a005400595e9306e0cd40e883eb111e0e841c3cfe906ef10b47e282cd1c890dd66c982cd1bd10c4673a834506820c42156c2ad06ea45141a4917e86eb0ab41a7834122b50d168808e8b057e434219ac0dd2c72405a109cf6d0682457206ec1d1038658e401a842f042622648c080dd1eda559c42591d30c020d0c6e3915c81bb00d41a7834123a64574c1b83cb01ba3af2109c3eb086210bc21281d1038600d41ba833529d603546a9961b0c02084c19d888f0742600219ac34506690dd616382cd0f4a433a1a2ce871d660b041c28e7907963a3a19ace9f059a445a199c3411d150c4670f8f22855b3dac7a083431e91092e12583a105590c3e2b888be855b38841668f2a83a30ab401a83eb180a573c0e1963903a20c447d498cf077e00f41998ebd23020afc87b830f239a0ac4175980a866700d41f595cf11310c46b1c81c3006a3014156803507d6573c0e8913d1d7a0afc87b9017085e46043bf830f806a5ff486183cb070e4572156c00f038611f401a983729d617fc300801529890716821910105923a2a0e1d639038600d460281c5055a00d41f595cf04e3423489e82bd21ee0f2c1e49031070a46d20e8c305113107160e19639006a30140e2803507d6573c8c041c5838600d41f58c052b9e58e42179016838758e415681d1038a070c1e09066838709c416282cb0b02070c8674271a11a160489e82bd21ee070e1e598b3038640c20e2c1d1055a58e41cd827101aa084c7df98b30c1207120e8c2ad2c72074418780350b024c5c68e83cb30360d2c1ef41d1ac7210bc07080352c720ab42c09317085e0f2c0e8430f855a58e467a906703130f2c0c442ad864658e406a801c852b0d3c8454271ac720072125c88f03b705b411d41d9885e3efa0e8d0311f0e070e1a298db1e71060e82181831e35) (q (ReplayFast.packedGroup 6 0x29c38d865f07420362116c37500f60e6cc67803d006a60dc7d480752ace08bc3db865d244a0c44354822c8cbb1ee43d887b706ea01ec01a98372ace48941cd807506220e8c1e885b31a860d0466f43a39a820d0466e43338666389a1bac3750d5a01ec01a983700ea559c321922507450dd61e5807b006a60dcab3807506ea0b340d04375873657cc03a41a19d1e0d04715407b8d6e00d4c1b98cf007a3ea40d0807b050e0a7c1ba940b226e197489346b7806a60dcc67803d1f52068403d8287053e37a41bac6b706ea382235bc03528161adc75e810d2186473417d91b88d6f0b3475d8eb5059a1abe46c8e648cbb236485045cd9cf20b0475e45a580f610bc01a9837034212fe7229017059a3f1203dc035306e068403d422d845a13c221ac5410e0106b625f8fa90b9a10d20d0c7b7034216942e681ac816b58ac05a45cd8f6e16741f884251e2248941f345a5897e10d47d444bf8f6e1af221ac5c1077e64320d0c59f03421edc0d6c51d07190686c67859f0016001c01a940b306e3ea4ab387312a161adc357828707860efc3b9877903be068402d81ac8343077c01a805b0e361c8c1e885a50b56068421a855d097e173432e41ad843e06b2357c035306e1aba35bc7770d5f0f4473a4307853a5fea0d8c3070361092e09f813304951a0e341912e8c8b016c32246858f7a1a0e2e390e48d030e6c796464f8766193a33ed1711a7601d233bd1bb12ca072a334d63d06c65b720d6c0750cd22c7c7818f051dee1bdc06c81ad16463f0c5bd42f785ee3fa2334c07500b602140628af714da4b0411d46658cca1bcc37c91d08ccb471437691c68cbf197c332911122020d0479946658cca19a41a08f350dd23cc2334d10f0dd2444a332d1030dd243fa32fc65f0dda1bdc7b39157068245ea32fd17d0cbe0d047b286f11ed1197e8aa86f122b1195e32180f88b970f0c01a80150b95000624180008ca71dfc45d877c8c9f39341a18e5c8c933cb403a4645837608921aecd1d00e9042e08581051b0d044e084835c8163385c08980b08c6f01d43db820286b74104793835121f107fe1ad83cd078e07fa317d04f1e720d4489f43ef80ea0fbc314caed018a2c021a3c075006a5fbc68783471af112fe2ea84be8c371cacbd646198e4a3ce2222c203037a08c2101c20320b211148af461780ea182e7fc8f868bf7450c82f834722e9134e84291c906a23d8a222c3511e8907ce222808503e5134602d8445018a134c6398b8709a22e62269c05b0c1617ec2698b848c17137426b8b828bf7016c5cb80c5187116de02d8b8f018a30c22dac31f02e60f2cbc6858b81be01d22c3c58720760b3c7394587858a0b1c72c44b9a1b245e41638e96886b088c7cc4373a1a60d1c87c41a787525dc20b2d1dd25a65ee403a40c58822031493983f0818b01d41ce81a702ca03120f8c08500b62d2a0d3c1f1034e021402d9273169507c620883f0834f1d943f88074833b0c9c2bd868909f2067447886b5032b1acc2fd4075832a016c01a8075032a00d402d83eb16264a4c2c54195832a00d421a8bea832b4a4c01a8c0909720dcc1f58035032a21ec691860a832b00d458884b906e60fac01a81d3032a28fc9968a3c832b12e41b981d30b7606541f58035019607ac40c9285242622849ee81f129be33e460e80db181e2ff40d394c3180912e601a81ef08d50e9e01a8fa9074d12ae36c8586886b00d4207c08516210dce01a8b6486bb58ac70b81011d010c6e2da835d14e50bce0ef84092b1107ce0f98b3f09a62cba0f9c4dd09ae2caa0cfc19f081e1bdc21a41d586d60d5ca0d417b9d1e38ac1a48ebe82233ce48838349227d03deb9a86be81b303645749293022103663e480539672036407b805303aa05ec63d83fb1a4650049f093c315cd05ee0ea817b180a036407b80530bb614ac25c41d581b203dc0258b9082f7036407b804b1722036407b817b18f612ac0e985bb26da500440c8ae72e3a21ec533417b81b203dc0bd934100a505ee06c80f702c2012c5c880d903e603da06cc61702f62c8c06c858b0c2e2c8c06c8c4f0b6e012c18d40d98c2e05ec5f98b230b6e03640258b7b03a6476c1fd8825250a50449d38c4282f7185c59185b705e62dec1b9817b03a6348c1fd92df03aa2b021b9c61716460bcc5bd85b706e620ac47a43738b6e185c627878b05e64af45bd42f38c2e2c8c025817b81ee036663980d90c8a531c07b86170c31036607b8c730b6e03640bd808515f2614498d811082f703dc61941798416527cc3f985f02f60dca06cc0f702f216dc17980d90b6d149e94792b5237e495410d817d037a62721d2c5c300b64d043a786d301c61efc02487950a4e4c920d6cb43010a310a0bcc0f712e2185c07b8c7318a22c8c1d68179298e313a0bccb23280251945bd400583221e2c2b283a526da1b2c0bc8005102206b230cc3ad164516de6288085169d03de639821901ee016caec452d863a0bd20d6c267035907ce0ca81f307f631ea25cc3c1097208ec30c80530ac216dcae98b4e84e314b41384619968e322ca008c888c2f021459c46159a5234c415e8cfc8c2342ac6fb918511b2461a2dec3eb018e1616b0a82f585ea112e3a895f885eb112c90b83eb0b0a184431f8cc7049216f4023904b05ea10dc11d83d306a90bd690b86110c7e0924023904b07d6) (ReplayFast.packedGroup 6 0xfac1948ca505ea01341068211017a0c9416b825086531a8431d86bb064a1a8431d86bf1e2201342018437084a3c4421e42f58d420bd435f863f03ce02f41948433087d0ca635082f50c561afa17ac1e7009a0fac20182f529fe0c942de42f58d4208ccaba8ca10d7613c431585dd086616f210ec81d1675013602682f5043a1af217ac05b017a0cd42bb86a1046618fc30186bf0bbe0bd41df8784843b171435086bb0c764d3a026c6a103ce02f4026842f07d63c4421886bf0c7e0ca2026c3e9065e1a8431f86bf03ce013410e82330cbd0fa61f4832e895b343c68985b2887b02f4b0a432f83ce013410e86a1087a1aea128c2d91d0603a475c404d8d42013431f81e7017a094435e832f087e18aa128c63f07d60944315404d8d76013435f443f885e5852194d61500ea0f2c79641e786521a840f386bf0c7618fc21f8075079608c221fc3290d42079c35f863f017a1b840f38420887b0f0431541e7865238bc06e80bd2c3e10f421d81e705ae103c16c83230c19079e16b80dd081e4a0c10c81e70a8a0b64266443d85aa58521f4c0bd066b0c94b0a4329866a0ca405e83e90e2a2eca1f4c43d07d20efc31f9687065202f421f832f02a110fe19287e0887b0cd421f832506510fa621e8335866a12b405e83e9066b1b6431380bd06691b6631380bd101d189e01a83292bc20cac7d744ad806a12b2194c0dd017a2ecc06e86bd017a0ca4aff443d817a0ec2212c3bf05e90ca617a832902d320bc72240bd82d203540998609026a02f421f8d27066d05a64b780bd01aa0ff40b4803288430c9435e43819a3606720f2c38120ea067205ec0352b5e01d406a887b262e108405e83cb1e22379205ec421006a035443d93172b5e01d47b780dd03ca147406a8421006a21ec98b832f2b5e01d492c863b0d3a1a6c313896b2f5a167c21e83e7084a02f221ec1e50a3a035431d80dd065e10844ed83c7087a048412744218db23c4421046d9885e00d406a887b262e56bc30b4421884203740f2851d01aa354c01a887b262e0cbc92c863b0d3a1a6c313963d12d60f9c2cf97ac8da30e0c7a3819c8d9b459c1638e908d9705ccb6340e9899e03a48fa81d68d930bd4a9146c79bfa37c41368dd08d8b45ac7ed46b981aa57d235bc9791c2913ae31f80470491103e35e869f194a18ec35d4185830a55aa200c6a10c7e1afa11fc3bf0edd067620783fd081e08fc0ce80ff00ea13ac2008437077e03542bb9489281657e4ba9827089d7103c1928075081e067407f80d5086e5854256c3bf2bc104ae1228247001604aa235c6b9066d1006192840e847f08fc20783c100ea53dc207423f881e10041df823f033a03fc03a821d2d8110060ce840f047e10042358309064a03fc03a821d1f6d11ae5da8b51213e2a5211fc1ef080211ac11f44018802103a22bc4ad0d1213ac2bd92a9007e38d4b9d440f881e2faa0cec6b7146a103c03a8015161e1b143638bf100962d84a7e8e35033a2fdc22b96888d8f1b148138a348d8b103c35b8b0f0d8a176ca7e83ac8d8b53f420786b7161e2fc402587db16c11ade51a86b7120a0cbc03a86c5121e00ca362c0750bf200ca35cd4cf2b5e2eca35bca3500ea1d2a32ec6070cb9197e1e085e08cbb183c1f2462789f24ae228cc0150a31186e67f938e8c2709a4416453b8ed614ea007c233001d17c602185f082d3016c0b4408f811e00522fcc3072a09163e2c78014881b103400a437b86f6005226ac4d5002908d611a872b09b517c619e89de800b021453b80050be20c340428ef5165117c648c93e308d117aebd88a10800b02140028a088b9302145044005a14a13ec721928f287211a411d808514ee2bcc4a089430009168e31f86390e31132eb8496e1296a168a24ac57700b6038c3df93970f2616421f2c5910a2e1f0a1c6c715146d0e162ce8f9286eb181411786130d7e40d21a2d40113d901ce07f8333010a01ca199c7b311b90ac6177871c834b035451b41138c7e5852085c5eb136a17c205ac4ef0db60ac40d240b18162381c08580b51b2d02c608980b0862337fc6f082cb1b850ac627786db05ae50e42fc428b877617d20d6d195233a3abcab68e02834b132c26485452a2d03660258b0080f714a41f24001aace190c01a98cf306e00f41ba822d28aa0a2c06c88e50e5200040d2807b1b42324c1c6861a834b1474799407baace00d41ba822d01b256e44728001034a183c03d839b306e01d40d6849506220f241c28f5a835b0004116803501b22394adc837500f60e6c7d4825b319e00f4a05983700ea559c373868b0562147419983111ebe3d9408682e90c4e3b020d2c51d1e810006116803501b22394394860f2b720a2c321945506ea01ecc1b80750682000424a83451a860f442d9805b0b910006ab38fa9006a502c1ba822d01b256e4472807500f60d040d6865d034a096cc1b86e70d161474199915522a20434000465d8a3a44020d6c22d01b256e4c67803d0cba377a06cc22d07e2037401a940b2ace542c2cf81ad06ea01ec1cd98cf007a60dc7d480750d160ac491280d90621197614580350c8608b4a2a8375319e00f4c1b95b911ca37b464e8d890e520afc6eb838d87a206b42d9428b845a166c1c6851d0515186e6ce82bf1afd0a2e116859b0c86559c01a940b0c360dd403d821300e903661cd828b05d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1d401a86d7074d05ce070816586420c9419380f305b9017e0168325064e03cc0d3803500b60c84389870d0e2e4d1c0b2805f05ae0634070405f83e205cc03a82dd00be0b541d3c3cb073612ec1c48fca85bb016c0c6c0d9044105ce16982dd0319017e041817300be0424768418d80b60364110808302e6017c7d687d100523b420b2c321006a4d1c38b870d0e2601d402d8327064a08e40c682dd05b623e40b2418d864200d49a38f610059036606c8bc2805b0c9401680f3006a069c0ba8b1a82bb42140ae97fb1c0d059606a8164805b01d41908325064e03cc0d3802d177a08e40f8818d01aa38b40658b1a87474224816826f1b9907a606a9082805b07a4016438f82e60e3a0c6c325064e06321d0c17b058e474c1ced15d06923db216fd0d31e4e0d2487c41e986420c9c19281e9006a4fccbfd805b078a0884a5c41f18326293a0f4c0351f5261a4329402d806a0c8423e95e12ff6485cc34805b064e0c9401682d303d2088436b41e984463f8c7ef8f8f11b236ba0d3d39903d1059611090831c5a3e0c7c28f8105ae0b4c76286951ee103ce192832705be0594079807504723e1c0c6c05b0441059e00a85df0ca503ce19380d502ca01d416f83a90472419c192832700b60b7c03a823902ca102447c82d705ba03ec0c683f103be03cc01a8321034e0f143cb940f0382059c35987bb095e12b20d3d00d05210636356829080c3059c0308587058e063480e4165864207a490b8fa927e6412c0d382df02ca08ea0f4c32507e1069e02d80c5034e0c941cc41a7864e0e740d3805b03d1069e03a82df07520c94193832103e2069c0d1803500b6089420483c507ee3f720d3c07505be0c841d083a7034d0e8619283f10f2e10240ef832700b623e416b83e705ba021453d931d03e20b7c190848b00ea08e4042803500b604ac1fb90251b8a09bc03b90790d122cba0f8c1f1073b0c949ea83f085bf02141908b048507064c52780851425059e815908704de372a030ce591c8e09bc0304067a0720b1c72b402da0c612e473a839d005a019c2798e91058e4352016c39d074239d4831802d09060e8c14182c72762424c43890d5050a1fcc03a93f31e3e0b7476e8101009e1dec0b3807c8507398473582851d223ea49f98e9d1c46480416e886705be384c41e82831d350e8e1ce88d90743418c1d082c721ae0ecc86a43a1a0c63a5473583b30d990e7673a90631d32459c27983b300ce45cc2418623073a45fc7d48285214e11dc114439da2ce0ecc8b9862300ea00d4398839d27e604ac156439d8906096c14290a70c9a19bc45b88691f110dae2f9813901a90d1627d8722865f0b64afa42ff9226450205ec297017902c605885e705fd0876b9c82ef28bd040e0818a5483270874197836b07d6064c4f589fd00960d120c9c07503260e8403a832f2a8e28221b5c36b065e012c502832f06d6012c10e853f13d50dae1b5821d065e285c29f89ec86d7087419780c51a4627ca10ec32f00ea0dac504804b073a08742bc8a4d2a3e0feca088a54843b0cbc504839d009616ec1f58a1f26da074c40c821d03d50e761978a090096500450c436b810a01d42f5832f018a10442bc8085006a005403a87c907ee0e744f498931416036c20c92d70932135c52a839500a50cbe02d87c903d307a450642718ab611ca11fc57700b60efc2199489047e485c991827086531a9c38d42f58782160c20694ad0d160cac3a99911009a1c6a128c08b0045073e0e7850b0475079e6508690839f35a40e780350a9a150412898690a661e0a0e7c50b0a22073c17a81cf0a16079c90e8329065e0d8424843358576136a197c5110a1e0cec0e74329839e143c288803506750bd6023835f0315073e12881cf1aa2350417a807507460d0cab38d7485eb35840e7c1cf05ea0a141698d291ad201d49f98fa9058e0ca217ac50b0a220bd4023832f006a062a197c251065d0bd612882f509e60cba17ac251086a142c0f3921d065e00d403a986905ea353464f8cd91a9e120c0b68ac485eb0e8417a834119ad0bd628581e7243a34f464d8d3f09062b120e7d65304a215342a081cf2ace1e0a0e7c0430a16079c90e82f50cf2633c0e742f5839e094402d847d09e616d421a84312fc1073e128850b03ce48746a484911a72190c0e7983484a3094414b847d245e0d5c2d585a919a5094614b850b0b56153c1b595e104a201d47d4842d2ea60bd419a82c71a520f2416b8205047605c42db80c52a3e2c6a19ac0750a1e144419d832885eb143c288833b05e9094614b836b2bc2142c28882512eba0cd2128c5a90b32190c128436b806a0dac1b683358a16079c90e833487d3014430943b3806a502a0f3cd5903cd0cbe6a498351a71079e0f3832e805f00d401743358a16124411d432f865e5c9c2a685412a7e150419797270a9a1df2197c5410a9612843479346865332b46608349196d0bd666e8d7506923502128c7c328a9079e01a8d688227043417d40bd85361e12026c1130842079c08980bd009a10c429695fe841b138c50441138226013410683eb08d508360f38113009a02f435e846b085e14f4af080012955044e05e804d006a2eca026c1e7017a1a8417a8329009a1af435f863f041a0c94089420d80ea10bc1e5864f0766393a026c3eb009a100c1068437017a0efc2c2420d83ce) (q (ReplayFast.packedGroup 6 0x181419283c503aa090c2bb82710ef900de015832706420b7438a8037253e02aa01bc2dd0e2a00c402a802d006e03cca1a403785ba1c4c0b9802d064a0c8418282d310e6069a018c03700aa05cc016832506420c1402b80312d460672018c325064e01540168037067a00c4c2382d505ae23e2018c02d064e1c4c38491a5235a03540184037864200b4015863f0c8618e401b80b480af015c06c40378346485c9eb812b2ea600da05ac0b5064a4fba05ac321064a00b401580550c72190c31f8605016a4c7c2a4855b0f060f1412180e505aa202205ad31d00a9017e0cc81fd05c2503a02ac055005a0c9c19288c680ab0c9c06a810b035a00b402a95f500be1b7202ac10b035a055408d802b0c3a00b419383210dce0b6416b82d3016a054c389805f05a600b48b1827900a9054e2e88817113a22a40a981e91cc6394412f81f083d30414167982d20e5054e8d390b320e212cc12f8152821700ac0aa811b005a0c9c192810a835b055408d802b005a0c9c19281ad0217168c16c95bf021506b6016832701aa06b43898a36835b00ac0aa8321064e03540f4802d0c7a507c94f850d035907a6016832f0e3105560aa87170e2a133c08d802b0bfa00b41938325064207ec12992172646098c0ce812b2ff6091400382590c2207a414590b9234a09bc6cf83491bd50a2e8d18e0104de42da131c57707760d5c9bc93d084a715dc3be854d0c8e13bc27a85d30a4e035422f95f503ca54341ed83d90b66179c22041fb8056190c1c641558e2a00ac016832706ce190c0d2411b805600b419382d505c6055408d81fb04a60d9a0fdc02b005a0c9c0fd871884a7190c35c41fb8c721ae20aac327064a07ec129857702aa086c4b1415586420c940fd8327078a094c0aa802b0eaa19fc17182d5005a1c6427a8263296e57d2131c1fb0642094c19283c50aee0b540168357070a4f42129c32503f60c9c111802d1fed07ee49382d5005a0c841dd95ff2bc2475a0c6c02d2bfd05ce015802d0bfa180430285910bfe17b201bd1ab229a46bc8ca80371ead00c675795ff20ee0b5c16980310c4a3bbcc3690b88237017c0c6402b82e607ec23d811b0056098c0fd817306d500ae1c78253023607ec0b9828b005a2a7411b833d005a0c9c190836d2bfe611c37387130e1246b48d2864b0c4a186c3358e03116e00acba7436d810a0c9c192832105b20b548f98b0d044a4afa145c1fb02e60a2c1b5c3bb03190a2e08d81fb08f605cc131c02d22da00b411b832706421b9c6b4828b015611e434491a506d6098c4e595fe86d738c466889c31ddd0a2e11b923b1c0601a446f4253823608dc0fd802d064e0ea4129411b83f605cc0168327064a0c841d3811b153a15dc145836d09ea0dac1cf8b1a86db0ccc0558dc28517485c65a9687049249a402383e70666367c6fc8df106da0a2cc748e0087cf13d4bca411b874e07ec0b9802d010a046c8b683bb00090ea6a1c87152d2506b6bca81ac874f07ec0168327064a0c8483b96870492011cb5483bb2746625a0fdc321048e07ec1c6439f910639421c6c02d064e03541c6919c871f0c941908bbc83f70c84193802d033a091c0b9801503f6094e06a95ff29f228da0fdc02d1c6a41dc11c81fb010a133ca1c832116120c1420f8861260a11620fdc4cf287200b4193832506422f0c51284d9185a115c0fd4055805a1b9c16c82d705a645a477290a300aa094c7f2869322ca1c4c8b3418d805a45b20b9c02d06420e6c02f8173048e063416a9846831b05cc1cd8321048e017c01683270d7205cc1cd8321064a0674123805f005a0c9c16980d5031a22720f8ce631d5616c4754418d87f2220c1c48e6282e70e6c0b98577071e08bc0f882bb0be905ce1cd818d064e0c94112839b00be00b40b982d503e2249cafa41738736063402f802d073e374c0dd892706f257d41ec8172873f0e6c0c68327064a0c841c78249008e43b4c4b438f8736017c16ec02d124e28da0b9c39b09aa00b41b8817283e30c8412480472d0e08bc0c6805f064e0c9416e857f0396156c0cc822102e65924367871703e250d216ec3210492001cb438cb5045e063402f802d064e0c9411292750aee19042fa8fab0d9e09640f894350e2e0a2c16e80050a350b7658083330d8d0a2e0428883066636320f8c59b0d55063602f83270642063465a838f06425a1c016822f05aa0b5c16985931fd600b419283212d4e1b140f4c44307ea0fec5e4418d80be00b4493844082cb088422040a7844a110202fc3250642017c11982d30d421c2438995090c56515c2ef818d0cc614240ce405f924e059402f802d064e0c94190871328ae18ac38a8709060a276c2fb95ff242e26b42758249239e029c003825903d23a947a798df1c0d07a60d3891b132e1b1c0878554834f015c5de418d888e177cb2441738afe0a2a0b2c02d064e579c11795fe80bf00b402f916c81e71024adf405f805a0c9c192832100be16340ce405f91620fe2016c327064a0c8401a8075002a00b41cd805f09e603cc1f884470bc20aec35981e881e70c9419380f300b60c840c68075073e00b202fc02d00be0e7c03a405f80be00b41cd8325064e03cc0d381f100b60c845e1816502e61c5416e818d178615f49908bba85bb0e6c54b945726ae473c5dd416586420c94016807505aa0b4c0b284470736) (ReplayFast.packedGroup 6 0x1d406c8239019e00d4a2f80530616413c0d3989920fa344c6888d0d068e02841cd857f047601c42b0816f0eca3c6c0da81bf2d8a03444578055205a1dd41c883930aba0d4c233889310a103ae03a80d9047202849a081bd1f0d036606780a10736019c1f5807500b606b4075945f01b218a422180852a3e33cca088bc081b300d4a2f806707d6016c0d6801501de05d4c4c80d9160e61cc65740eb80ea0f1c22240d180ce0fac2bf80350bfa181c32c8166819f00d400a857f272e019c1f580cf0d661ad42c88167098a1c14c7283cb078e5cda067c035002a0e54067807501a2439410183cb06b640cc015862e81a3033c0158580819f019c03a803508fa57840959753022600ac08840a180ce15fc01a80752fd21dfc940876701422f2c20940a187d601d401a94b103965c9c6f283cb0676092c00c810b034e033c11140678afe01d41e1806701421dfc94081cb05423dba050c0eb0142034404d803507e217e43db80d50b0103460508067078601d401a9493032e58f40008d1c814303ac033805b025e0284a4981990e4d028603380d10786026c05084f300ea016c20e412f878661d443640eb81ba034603383c300ea00d4a5994af0d16156c3b389c701a20fac218800105ea5e7c3978e4b19ea0f7cc66834106763cea068c15501a252bc2a6855300ce156c4e3805b2966088407585cb07e103ae3458035002a0fc40ef87b909e21edc3d885b30d4612a4097406781d60c740ac806707e1056607583c300ea00d4bf4877f0ece0a6c2094067806a016c3a787b70486019c0ac83cd0316011c01d8315033e52bc06e81d703e6078c28341d78f6e019c3a78243006a05640c580470076067ca57831500b6078c0eb41f381d60c7c1e181df04a5067e18a83cd01d60f0c02d948f086200ac18f81df0a0e075c129406781d61ee41e1874f0f62090c01a87b702aa0054278873102c2016c18a806705361a2c15380dd033e175425485b308c207cc0a2850683e7152c263812d022a08ec0eb8672833f0c5402d84fd0b2a3b0a033c31501d61ee41e1874f0afe1ec4121874d0f6e055401a801509e2016c3c2854d0aa6108c2d986a9095204bc27e85952f4a019a097c05b065a13fa075c3c3064a0c9c0cf80eb0ee208b415940eb864e0c943b380351b8e05541e1801500ea1dfc34786870a62145ca69812f0b3e05643de81ed1abe1a84075412f806a0f0c3bf868f002a0c943b38155064e1a1c28b94d31e8614c43b494ad033e523c1f58dc70aae154c2a6805b04be0cbc0f9812f06fe13f20f9c7bd0b36014c02d82831e9607ca197c7bb24510a0e03a90fd006a199435397a50d0a03aa12fc3eb00b64754141850703ae56a20cfc327064a1d9c01a8dc702aa0f0c03a809b014202540cf94ad0efe0a84340825e833f1da42a9854d006a005402d87710e9e1ee427887b703160564351871b0a0e067a193c3c3065e06ec193432f865e52b41de432f87860c943b8956705650c9e7d783f0864b0c94a5783bc864b538c2bf83c30f0235cc01a86d31e86497c01a857f07861e040aa801509e21edc11682bb1c950c86119837485ff0a74b4342dd86be5d7a168c26b203d0a7e01e955c852b0a5414f8f0706823f5a14fc343069e3be2145c28b1e063bcc6cd88d91e010a2e14f82d106923e6c1458db885a336b47c688d91f99018611c8060855b01d401a922f306e0a5c2da82ac85930a5c9f941db963e02140ed429fa01e0d247e842959f8e0ddc77d428b91b2400a0edc0c503b629b213cc57f033219da138ca7300962afa137c07519520f2c2034263827203820f1c31f0b01030e0f18e550b66030c148422384c633d2105c2ad04160b3411190fa84c70a541ef4183830658d2105c20b1c41097e03a805b0a0e075c2fd425380ea016c1108fce849b072c09f92dc848700d487241c5873638a41a783431e7d044e1828fe102261734757803500ea0004a058ebf0486071475a824d0c720f2c75d8e8f06863a7c18382870d5e364a089c305059a0afc8d590f700ea00048e98113008e0f2c1ce4113859a46ac01a940b23720c1400091d300ea0afc87b824d048a18e41e591cd22ba0d0c8c08307050e382408990c2838b01d402381c4848701d49f981c5879605ea002c0051679003e01a81df0812051c00783e28307060c16482cb1d320cfc0e2422384460d3c1a0910484473cdc1a18f288417082c74683411d39082e1a783491d1107f614f934682bf0a1c0954093806a005402d84d1093e126c0e085590446057c049924483e316cc256835119c107a61d082de80cf35c40f482cf00cd07a672b8eb7058a39c20cfc19f00a5064e0c98a1281e703cc3db836f2ace07a40de81f121ca09720fdc02b322907c63a780f283d303cc1b787aa81e70fc4216839b0b4a10bc079804d05a107567e2901720223e741f48dba835b2f0c0428b08834f00ac19841558afe05520b9c3bb312e5a5c1c14155878606ba0a9d7030b65046e14496848217156c2a3937123aa072a082c8c3010a2172079c4c3009a000400e40e5807a245a015d4fd005501e64418b1a80e701cc19989f50aaa021403c892a816b010ca39405785fe0de40ce405584720e8a01bced5020a3912018c221076100ae02a80310056082ca88805e805700ac01b86430c721dfc0188321006e00ac31c864300aa))) (q (ReplayFast.packedGroup 6 0x1e5c071400983ee00140339291287200240a281a700b60c6400a85c50aee1e5c3e180e308c60b8420482e304360f0c049869f062a14042668557017a57fa004c05b08d5001602d80092872015c0058185002a12543a685c51b66197408c956709f638d493a80048017015c00a805b001212543a685c50e860f9433a85771f561daca1c84ef09f64a0c03385d32a1a07ec38a87af0e0e002c3f185b30182077c1ea821b00c60f0c0dc806b0601002e0048577002a125402d85c500ce38646d9800b0b124f44b1e82f280af07dc004c02b001100160ce806700b6015c042800480af01e458f8e248013002402d961501620024033805b28260104036851d0122031402b86d1078a390c06a40578e561ddc02b406d816201b4289819d0186021c3b0867f018b0d1406a40c3816201b4289819d2f3e021a058c06d0a26002402d956b206a33c428e979f018501b6004801500b601b428e89db016218f426d86a12ad633c446a896a816301b428e800900b602c4ab580c32f3e113406a40c39aa646fc872805b070102c603686a10d7e18ec8df823a810f016c2f8941280db002402d90352912504c02080450012016c910806d1e1e021c27d83450caa1ddc33f823500ad024602d9489206a1a2c048872e80db016ca4490350da201b43458091862e0d1440a82ae80db019c0438e43078900262bb806700b60824a0585f900124d1cba995e1245e57e43bf83c51c86030c38d809103b20bc40814009841215dc34580c5052e033c31f834501aa15dc10480c5052e1a2c1e18009019e18fc38d834504821df42ad93cd050e17e400a805b21920bc4177806d09c2061ca05820900ce016c0ec8a5501624f42067c5770d1608240628297078600243be940b002a016cbd294eb0bbe033c35083550475033e19490c880130824033805b0ba63c3cadc88e52aca190ca2a98370d7e1ca400490c90e461c6c27782ef26f2054c0ef93d0818b1a2c07c86432955030e0d39869052e195c030407181963aa2033c07100cd028602d85c52ce101c60388247077e016c18e94f4812706bc278408780b60ffa038c05b00ce190c31f86392816082430085ff002a15dc2ee877f06d208ec095975303b208fc21393790bdd019e026805b04320692032c0352b5e63bc85e40618536635200bc5250a42570c1184013810e019400b80670afe01d401a83632c7a5e741e583c70026002c0cb945f2d7202843db83eb0126030c1268777038e394c20380712dca33cc11c8061027e07d2061cd531c950286050887b07e1028600b8067006a0194b1e800b2d72065c1e5836307e25254c668431009a392a043c08726860fc2043c08700ca005c01a820703fe19a2043c067002e00d4032808701270fac3db80352c7a0f2c0d398cd1c95021ea1f82790016493a032c035002e01943218067048d0196043801700ca1ddc1e08067006a005405087b70e9a1d0c06181bd03f6024a061c01701421edc03380650782021c0d38f75002e02843db806700ca0f0404381a700ea58cc8ea80de814301941e083f08127069c03a98730c31021e03283c107e2005c0328777006a00543db874d0e8607ec00b87b70e9e01943bb83c100ce15fc01a809300a657e4079805b006a005403a808701425c1c1e480c3047206b42218629018a547c5e040c3a1124234c0d86e905c6423a050c07500e2042c67982391e3605bc11d4093802e00d428c4065a4ea019443d801700ce15fc01a801500ea48d4afc83f10f721edc3d8874d0e860c3c68e80cf0186497c2c0829107a20b54169811f0cfa0fb40d4807128da063c6794065814203642bf80931f56005c033803500560ff4068825900ca066c0e582732d890346050809307fa00ac01a801700ce57e406c80d10afe3eac3988015025e066c0e580eb0e8a1d4c19a827c825f02840498035002e019cafc80d901a201d468e83fd005600d400b80672bf215fc7d58731002a03ac3a2875302ee05f412780bf04f903ae0b0807500b608ec1d78193082e0c2411c904505a23702050c0d90afe024c7d5801700ce00d400a805b2a2600ac1f8874f0f721d343a185e501425b14c8882bb0812643a06cc035002e019c4b2835d006a005c0338965012601d402d81b303764c7cc8683f281a3024c01a80150955033e03a8d0f1a8a0cfc6aa40a1802e1edc3a7806700b615fca8991bb006a08840e6815703da069c7ba409380ce01d406e81a730e657ca00bc035002e019c1e0877f268e5fa43b38075070e00d43bf93470c91005e00b83f080ab1bdc8794029873a01d200bc03500ce00a491586d308fa08dc06780a107d615fc06887972d5a0d94af0812b060e07f4ba982470b36167c00380090226015432993cd0bfa005c45782d905ae52e40d39899099a0514049815d07dd034603380d10051015623e8075006a0152068c47d00ea00d41e383c900ab5784ba981e88053033c050806707d601d401a8797068e036411c8d1301d60f1c1e48203036a06fc06880290d0614f2014c075047237348208d13034e0b6c17082e300aa3b6484787750052421409e849726220a42075c07501b208e4067806707d6016ca2f907d00a60c2c82781a7313201c447b80eb021501c606283f700e1042e59383fb15dd03ae03a80d9047241f4a2f83eb010a03ac085951f19c9042e075806707d6) (q (ReplayFast.packedGroup 6 0xa6014877e80770ed41dc81a6806b000402c402980021a2c0148cbf005640d405c925f0da100a633f868b005a09249a38029008e0df2016c001146d00a633f837b0cea1a2c9a3801d06720cd200ec00123ad000e0008002802f0004a0b4013945e000603a8035002e0fc4009801d00021edcb6b806d1e590006009802900020a44ab3809300c24fca00ec0130052000400e801700b6004c016968f0052000401a96d7003d00b6009801707e2021c01a8015005a081c0778186805b620c043401d85220b240494013802e01b4014801707e21e5c04380ff000201d4016801d0522024c01d8fa9052e3d540d080130162084a01dc00103d201d200ec075006a016c3dd87b70c6e5ab400e955d0c7e0cb414b9869025a051422a86bb01ca1a7c264859500ad00b6014801707e21e5c03a8035005a1eec3db86372d5a007414b8294805b00040704029810e00d4016803b008260dc05480bd005204e4156402980ea044404882c1005102f601a804129d602ce3008d53067502a601d8035008260dca7586011aa6000403a833b05bd01060168087000202a201dc02d1a42005c1f88797000200d400a851f00821a0c87293170a52165c2d08d2b1aee1f3416284ac805b005c1f88075006a016cad787b7005a10542ec81d12d1e33ba016c01707e21edc3dd80352b5e1e5c043800100ea18dc01d835b2d860f34678802d017656d425880bd0182048409d813909a618bc15e8ed920fe3c6c05980a5090203f43fe40c1802e0fc401a95af0f6e185a05ec01707e200d4ad787b7000201d41ad808721220af431781390c1500b603a802d0b6607c46bc40a984c602a2032c14501c1015e0e29176803b000402b8074802f021c43d803501ba130c026801d01264c5c0328016810f035404380bd0862013404940bd817a021a058c3b300020b1c877803530d243ccbef88710fe6120c12d82850ca2425a009c013000237741638e08810f0354000801f01aa021c000803507e20e2c0709869034e1edcc6a4087800200d41c580e1003e578419580dc8077004c03a8dcd1b460d447064017800201d401a80e12b5e58bc21680c4802701d401a8017010e02c406080c30076004c92482f6818701d406080171a3a021c03640c18162005c000803509e656bc06980b1006a56bc279983701225c9c0008075069e033c06180c1058243ca061c035016256bc2799837010e005c03a8f39018657ca067c075016200d4ad784f3306e02441a78343010e3db48ae80c387e20f3c34240c180ea02c401a95af09e660dc048834f068653ac2ff85fd010e000400a82c10dee3c9c86983f1079e0b74be0853500a502c605880c1002e3a7c03a80351cbe0d2c19f8e2b1d1e056cc488e44810f00d42fc80868123000487c91d3058244fa043c04d000202a421880e0802f021c0488017085a10bc06240a98002606c05498c0802f01d404380c3002e0244036813301bd03160008fb1018a3e1a061c06d0185031615e8fc48187021c0618091002e162a061c05b0915024601a9716810f030404880c5010e07047224091800200d421683070a7900ee0998644802f06fc0008035002e10b41df97fb262e14f200bc0f3037e5fc401d80350186033c9238d1f030e005c0ab85710ed21df42ae848d0121033e0df8035078a031600082a3053a14f2061c5d7002d01b61e3806c8183031c06080010a7a00ac0608001018e0a4429e80d1018a01d406782a301ba17040618f6f058619147c340d1818a030406380010a7a0a441538713019f03740d340c58182031c000853d027e007a061c001208201d401a837321f20d6c0ad834d21ba3b1c09283968183031c058c4f3007a02c205ec05b00260892058c0352aba024a054c001303640cc4df4093800201e6089913d06b23a1a02bc2df02f60afc088402d80ea35ec256835119c5000602b8001005a0372000c057009a024c03c8001030201e40008093002600d400a807507d60f2c1e483d104de060c0c383bd0a16160c29185710ea63eac08f409380f2000400e80a900020f2c05c80928153000421780f30796162a049c07523aa3472048c2a9015101e602b803500f20eac02b807901220f2c03a80930efe60fc10540938796015c03c80350bf2502c03a81fd085e0efc123824527e617f400382590515024601a847d31de215a03cc057079601d403c82033166160203cc16300e901b6a2f801680af087400bc017006a005402b80ef07e1015e00b8013006a016c0ba806d00f202441cd80930162015c5a240b1806a05d402d856501621fa45a540b18aca016c8ee88a32662225c0d5409394f629e43c78a7e8123004c01a818700da005c0ba831b1e99021e01a83c480f300d400b8175002601d402d8271047654e4590406d80ea004c58f8035002e05d402d806d14f629e453f831b0f1d01b601a817500ea016c0b6973f00af14fc5a04017802601d401a805b043e005c0c381db1e11005e036801700ae01e200bc01700f34d041f8401780b6004c10f857100ea00d400b86d307e1015e02d8013043e00d4a3a804702b63f64ab28d5f00ea00d480d806106863fa402b8287053a0752036c05b0026087c1f88571002601d401a874f0b8e1b4cae1922b046101ae2ed8063a4ea0eb202bc0472ff1002e02292088013028400486a1000a002c3a686ba8017) (ReplayFast.packedGroup 6 0x3ce18680e281a3034407941198ea20022079c02901e649d42ed8b19075a03cca6380291632046452080cb02e5046601480f3023251945b84119805230a401492751856500458c40f3825600a4079855f1632266408c94fd18565004002856718510466014815d18562adc079855f023215a4bb9415da4e600a46148b1901e6157c93a9401185504ae014812b242603cc58c855f27ba49d4615412b8052227c6138119163216ec02685e2823300a46128085165d044e014822480db00a403641118e22044a07ec19302de12040e640f3805203ca05ec02919650016002802b00cd00568608483217500160158015000a03f4af0868b0222162401480bd04de5b6407684090472106c25e40fd805603f4b0d8012821b038c086812482270754072848100b5044607e8401001502f601480bc820700a413740d980522c6c025811480ff04e4020404d80525d9c26e80d0806707dc3bb867b0a2e07a2014c3fd00660c8c088804d0256040c03f80290232044c3b781d880ff00cc19183fd02320484081961b02ba0be406c807e820700cc1918102825708640194103809a01c2033c00b00e100ce026803300cd03a62ff983080e3038c08181b280cf0354016403380e200ac0fa812b06d2019c2bb80410422085c0fa8071025600cc23d81cf076a08bc15d820b0c7214dc12480e90cb1082e3bf87850ed61422038c12b00660ed403841f5809a04ac1b4801c81d3001c113406782561b240148041002610ac16b82d9041603a4741805a8067019c917803283b3485c214932303ea0764297823a82e70354092412b87fa044618e83bf022500a6019836100520134c8d402980660d841ab835f0efe4a040b9807100520ff403f812b04625714a26822d05ae234400e40298efe1c4c014407187fa044a019c11120ae00ca000c00100e109ce000832084df00046674265800221fa131c0012d25097e00089b8814f000405341658002059212ac0010c3d094e00086e084a30004454424f8002132a126c0011299092e0008310848f0004446424580021fda121c001081d01ee000807a848300044794189800206220ecc00103b108fe00095888473000417942378002112211ac00108b500860008020838700040e14231800212d203fc00100fd02b600080ac845b00041b842238002099210ec001125d084e000899481030004040420b800233b2104c0011765081e00082748407000482341ff8002373a0fec0012c2107de000952a83eb00049bc41f38002398a0f8c0011d4d07b600090b083d300043e041e580023a8a0f1c0011dd1076e000916083af00048c241d5800246520e8c00121bd0736000911a839700048c741c9800242b20e3c0010f7d071600087c2838300048c941bf8002466a0dec001234106e60008eaa836b000485a41b3800241da0d7c00120e506b60008e508357000483541a9800240d20d2c0011a610686000911e833f00048d1419b800245920cbc0012135064e000911c831f0004857418b80023a920c3c0011b1906160008f508307000476d418180023e420bec001214505ee0008dd082ef00046d8416f800237820b6c0011dd5059e0008ed682c70004773415f800238520aec00107b9056e00090e082b3000484a41578002438a0aac0011cd9054e00090d4829f0004772412f80024422095c001087104960008eae823f000485c411b80023bba08cc0010875044e0008436822300040268a2e82170b3406141038596030a07ec00108d5025e0618001012e3a92019c001006503e6000919681e730940258b18803f087c00f40ef80021ada018c001006103ae000887281a700047f740b3800219b2048c0012bfd021e00091ac804b0004674400b8002002cb0a83370c12053c012804d00d9018600083370d4218cc35f87050016585411980b901aa497c2f4806080db2ef40428b0480c300040f283d308ba0c02005c001004a585419b86a1046602e46b6800b0c66196c04380b309b60674075872b00d2497c7a3400b80020cdc17482eb2c2a1c84666806112d613e400540258002585419b86a1046602e4012809105d20bac12a80b30c7a18cc390806d01a902ce35f84db24be1a5a048c6a104660244ae68609055612941db86bf09b64f048f1869681231c44059402580020cdcb0a80250e220244059cccd055d024600080252c2a0cdc350819d012208cc17482550166000435f84db0e920354678806c804b0004b0a833701721a840ce809124be573401282eb0e420a4c06986d0804b0004ae6819d01220cdc350961501de08d40009615066e067405c925f009a3d1c31780d501ae182407f8025055e1c14bc981a31c0646b402890b881df1824252409180020242075c001033a5784048d55f0122604a072c0011c05038e000912481bf078412840a58966029206ec48103925fda06cc35702bd034e31a823480a3099c028866081a3021459440cfa43e5b844e288d6818b00f408d82890bfa0922061c00123550306000822f04660ec205ec0012d5102c600095f681530004b0a4093800226ea048c0012ace5854c5980012ace0cda043c0010a1e185411986a109b501d600085c726f6150c23d8313199501b600087070e2204dc030d195224a3bbc8d291ad0502380a02dc00123390166000833680af00047f840478002533a020c0011fed)))) (q (q (ReplayFast.packedGroup 6 0x8a446c883701ee078c41f81d105ca070434c82b680af03fc09881e302da0bec0c1403381ca001c01880270202085c0198093028a02ec0c08101229e015a05dc027042e00c40718092806703940808217008a00cc03ac0270c7e0a6c08c8cfa8067009c022986908f60a6c27580e50202085c03a80db0c7e001c0e7822f0062052498198e50d7a33ec181814b287212740199229293207e203ad61f008b001c0728031004e030c00e8045012601d405d80f50212038c060410981ca001c0188045004e030c00e809300ea02ec07a81e501c603da07ac0f503ca07240e580f701fe453a07ac0c101fe051407a805705f6060207ac6af03e103060d382d905ae03d40dc815f03e207cc374804f018103d616b8217008e040407a40bb80620114049801d000e039401380bb01a213dc10b82d7024a011c08081e301eb23640c140bb808a007401380e5006202ec0f280f501ef085c08082d703c503d60188093004e038e0a281768177001c0188045002a49a400e80e5004e120c0f8804704760c7c043826b03364c8c3b78184810f02ec0134047842e040416b816c808b00740618007004e0a6c0d382d9008a1c5c092811f010e016c34a812d02350116061800301420412003c027050a0b4c0d3800700ca009c1428031012618e4a6d4007804e0a1431f8249000e00ac6508258806303940188047024900c60228217020200c401382d7023500c6018804700390306349825b2ed212c4282868f044502de084810f02bd011e06a8045804e00ac018802703ee011c022813d0272000c36082871296030c10182d9048a1bd4123408185b200ea023c027008e07dc01880c3004e08dc01d86eb1d8601260a2825c807706e416781ae806300ec05b803100924d02018c075006200ec0a5816f2649011e18f9216807701d435e403180ea1af410b80e3016e011c0138031010200eca0580f7049900ee2958021022500c603a814b004e038c05b804700620304010c03b00410306295821702264d04060821301ea140a018c50b0c7a502c20286bb24520e940ef803081ef03bc08081c302a9038e31e8075243102ee18f806c8173056416181f2816f01d4023863d2dc2486404840b5863e009a03ac02b004d011e013896b008e01d438a8713257501d635e814b02de0352023ccf10a1625ac022863d004e1544237802b0d7a5b540a5851724a1009e0138047017201144b5863d19e215bcb0b80d7282602dc05d8075016a038c2a8846f091203dc9bd810c80eb1af4650851700e9038e0138047017203544b58cf10ade02d4a6a92bb197e002a05ac027008e02e44b584f9016902e607180b90005044613e81148173038c05c8047004e044409d92910d7904462bb804701c603f6af686bc81c702e4023811102d6034205cc217020e009a023c02701aa011c0fb80e301a2015406180270172054490f86f901f9038e02a804701c6030a0a8c0c303260624160961b02b5038e00185752bda041205cc0d1004e092c0c48187090a08ac11a405580aa011e01380672c36011a02ac0b9000613dc02a40b9804e124c071813b018607dc358818b1aa60544664802901ae02e40d482570d95062e01380430069038e0c580c280ab0344061802703ee038cb0d921f00aa06920c5c003303e171408240e3818608d437b80e2830f092c061820701f9009e013801282a311a413a411989ee000a010c1190041052e2e28002821b27e435f40f78b3a1a7428b80f6804f0824013961f0151009e013810d00a213e40688067243e0442028c14b05e21c82013c0e50d42043401380d100a2052c174815082df608c00141518c661a8435d868d01c6047c133806c80a318cc0b740278c661a84086802702de052a013c0e3030e043423c862102a203b417880f105d203fc0288027243e0182028c4790d4208540288263049d061e31986a102221aea028d4392611009e10f85950346063c0df818b004e01420b7c7110d75043610b810d02de061c18680cb03e9041e07f80d4816b085c07180e500ce041c05a811a80ab0b0402a4177aaa205da0d2c16f034a0682111c82303e1067e0b6848303c504b60968040830b067c0c2420783120b2c24081aa833f072c28a819e832f088c0f6417d84fe09b40cb412f833604bc134817c834b120c0e6417b840e0692088c1110481005600a817a850f1b04b704283834e485c0f8813d026a04e424f80d105060a1c2408ffe850f069c0f8813d0272401a141c1a703e204d409c8db4842f172410b4225b042034210cc219042e138c11241f796720214112402994ee02140fb401f8052007a018c029006107e601481f884e300a4138410580520412039c02900e5029e01480a682cb00a40b2428180520e6213ec02907c105c60148170822b00a408a427980521cfa13ac029118509be01488f884c700a46ca42218052088211cc029134d069e01481a6843f00a410f421b8052086a118c029186d08b60148c2c844f00a45b94225805230ca10cc0291861085e0148a42842300a4620420b805230d20fbc029157107d60148b1a83d300a45f841d9805231320b9c17301a10656344857b0ea2098c29c93970329075604e80d08127024c24f80d08367166c2d681c482e74044805847f200905760ae8d25226105767e2900b027a3912095c029131e24b2010c37b0041) (q (ReplayFast.packedGroup 6 0x140c1378020802f000c0098017027e034a00bc1430005005600a8055063e01b400b8013026a04f4021802d05a6007c02b81dc805b005c0218055027a0c7c03681f700260914650802d262203443338074802b015418f801500923284016931100aa07dc18f806d002a012401680d10cce005c0398254805b03c4276802c80e700f4001405781d263940334055802e069c009800900aa0264001405581aa069c283805700aa07f202bc2d905aa0b5cadb80218442034a00bc015002e01cc06a801300ae07f428380098042002202bc017002a015c039c0d1002607dc18f806d0cce01cc650931100ea581412a4075b06603e2039c0130092031c09e824500e60a0a024c01304be01f41484017802a004c00b80f109da039c01680d704bd005e00a80d50122012406a846d002a005c31f84e913ca1aecc0680fb044205a2024c0d5034e005402a8290802b0054024404d86c25592024c2d705b213342a2855700925b6c90c86330ef90126026983305ae0b6403a804901425aca03ac07d009b0b6416b84c8802700ac00984cf03ee50e40264073997e0072033c00b0f2e0712016c46d23ea4f6c2bd96f6803f0b5c16c91f4802f11b42ea81a700e60a6414d80cf0a924aa2009c4cf2872004c0158219010a045410681f68027004c00580172419004e0058013002f04fc0014015848606ca009c02b03ee04442678013289247d42d782d905c6080400a8135013a007c4de8016802b51242d685a708da17540a4828f0939004e01581f701e20442005c59b0b8a019c009800b005607dc08896a50099002e01685c700165b84033807500fe0054068808108fe020e0f2810b039902060d0810b03e10056033800b005a01d400180130b36171403f84bf024e01e4267859f013e027400a821f2892081408882b103ed01fe016800b0006004cb0d813301c101d60058037ad2e000a009c02d0b8e002cb708067099e171410b80d5006e03440098073834e0a6414d849e806f137c08a402d801618fc03385c50b3600b401b806980d2082201bc4cf005611540fb811129820132016c00b0c7e019c2e2859b008650ec01984cf03ee4f6c26481108017019c2e2859f0b3600dc016807300fe04e4090800b00e901fe04880a905ae00ac03ac1f702225124026407381aa088404880a905ae0b54095402d80ce17142cd8071005a01cc06a405f8266000a01bc037006a00dc03384cf0b8a002c054805901aa18240fb9431022100de03384cf0b8a166c02f8037005607dc088804d2982512422a9303025207fc24f4037842e035404882d7006d017e03385c50b3e166c03980d502ca017c0534073899e00ac0fb8111009a5304a248123046d0136026811480cf01cc0638067005a016c03a807d8006050c14c81a680eb01cc03380c70025019e02d8073018e17142cd87b50006019c4de863f04125a1c17f94ab2c3d019e05480910e2a050c033407380e601d406a40778272020a03ac003026e016a039c5c500ea01cc1108e4480e7171403a80730b3e166c0158eb90a0603ecb5982e3025501d6039830502b901ce2e28013041202a4034c0332c3d019e28182d705b25aca02bc1a700ab0a640014051812e050402a404f967602141054047842a085a022c12f02fa065c0d0403b80ce1004009403380661d44002403380760354015803b038e019c104811d0c0600143bf987b07760654019403b838e1ad4015806700760824301877f05fe01443838005038e1acc35a822f0c061dfc056853706ae14ec173823e807756bcc3d8cc6806702ac0d3821700da044c0398daa80630a7466340278c1e1a840fd40158ab2152490b96970935001e04a80de8007000c06a800300fe009a001c03101ca000c3ee8007002a049401980450356059c023803b012607f431993db04ca1204057804f020212cc05287fd0ff6200443587ef0fea2224228844f00fa0334272862d124900ee0228003008e0494072803302ce040410b803b004d011e09280e50066000c02281670202085c01380150d420c7c169804700d9011602b806d016a01a40228033024a0394013821702020b4c16a8183029e0e240b14069808a00cc09280e50062009c0348217034e03dc08082a5051a060c46c816c80d3021c02bc015008a1a84001802705a6011ec7280ea808b0494161800301ca02cc202804504f609dc130821d02a601a405c4045824a0394019800301de040410b82c30062074431887dd004e03740fe803b828a6382019c003004e0b5c048401581ca00c400187dd004e030c1488015008a3b0c240803b05ae02dc019403b81860a4401d810f094e21ac443848109ce0202022c00301ca009c09280490522085c080803b85ae0942019c251009e06b414880c305a60b640f9803b04c220d4b39401583ca0b3c0d54007800600b40188007004d000e0188027008a000c003c7150e26024a001c125008a001c07280270066005414d81a700ea009c0728007008a00cc00a81e70af603f400140158062009c0498057002a011c098819e808f00c4013821700ee032405d804702da055c17280c11b1d02ee0188027034e0a5c24181e303b60b841c481d680af015c0d3825b017607240c181ed0c460b947c481b510de192c54c40bb834e096c10b80c90176011c0b6815705ca06f4060c699219a59ca05dc2170192) (ReplayFast.packedGroup 5 0x214031400f80760214007806384e2040a007c085001e08440318065036211d40344065810a07640328281075a14aca00804e80cb13040ba4063810a003c108806500c601d414080850a56013ca00927503b101d62b980850472066403b92fb03c211ca032c085001e0844032828100ea01de97a817480eb00ac0bf819900da41943d683bb312e58843b5968500890196042800f000e53f4027940103b100e61828039005601b40fb800300ca0132007c00f047500ee0d1803b0096040a01dc03b050200f604280d88077068c0f78102803b00ec01e96a6800b001401585770016005439187210d361b54284877d279a00742ef405d80561c8a00ec63d002d0046008805d00390186030925c80e7002c1124069803e030a033d6e1022e1192032c5b90569017e01581f680b70144020405781fe634a02ac0ff0145014e07f97f280a303fc110404d83aa085a024c13f042d010e0a08216807b03b410b403b841e085a01cc31f042d00de0998216806b049c10b4033800e00ea013c233004d00c60038104801f012c007402d831a14f2012c0070d7d00860038272803f001c35e401d8946034200bc49b01a1005634480d080270264068401188e20342007c00f009e05c493a8012801f003c0d885db0066014a007c007009e003c0088013810a500411840118f3a102c0d887690fb25efc361804f03a61b9c2ed85bb010a044411685e3096e228494281eb0dfe1af4085400f8bb6021406c8170801713d406840098136085a003c0670012007c08e800300161e5c00a829f007a001c00882b900f6013499340078006005414f803d0f2e002400f811d0c7e0924003801d001e004c10b821b2c3e005c243401d8012007c10440178d66000c00a829f0c7e00f412487970012007c08e800b011a005c00e82b9298612ba00ac015003f004c06a40178572005c011401d817e0bb40a34015801202a2009c01300be00240548003002a004c0a09438802b00540048068802b002400a801f038e160400e844a803f002400a85810026034490f8083003e00dc040401f88fe014200ec09f0005005602f8013802a038400a80130012586c01a401788f614441eb8146802b004c00181370072504c00a863f198e027c0049697006259140b9401580120162009c009097e004c0048017004a00541c5401788f60a7c001401580260024005879700060ae431f811d2d0e0a7c04481472c3e0534a73401384a60026015801500120074c198017002a002400980d504bd005e00a80090026005c03b825e802f00540048064802b00544de8002802b002400980913066016a004c01705ae0b5400a80130012))) (q (ReplayFast.packedGroup 4 0x600586e70062007c0838000801700240fb800b005605e400d800d2cd60472005c003001207dc2bb800f0772014c039800b002a170c00893cd002e33ac02e40118012014c00580730b3200542bb85d30ee6004402a800d0009003e0fb80090aee3eac00785570ece006434594ab091e1d5c2c784db0026017c0139911020e14f468a823d00ad004e005801308ca005a00cc00f0aae15dc0298741001600543bf8017007e1a94033400f8aee47ec3c2805300290026001803d0076002402d804c8013006400781f709ba016401c804b0082001c027803b00061ac405e80090086030cb0380b0801f016400c8039001e47744508671009600ec2bf8563000e013c9fb85bf033a11ec1dd808f008201440368003036e06ec05e8023005e17f4b4398d080a3014401d40598032012c02d40398096001c027803b00b600e200cc019005601160fb8007009e1ac40344019808200ec042800f0ac6001c02793f703d20eec23d82390afe00640368003036e06ec01185fd0c0e5a1c03898d100c205ea011c0232d2e03140224023870601c428486a100b1006601d80230032022c0014023807602540014019808200ec011801900a300240014019803200ec042823900a206642394023807602140078563000e013c9fb81e904720784011403b8076) (q (ReplayFast.packedGroup 2 0x1b9c0184009805a07da003c6e7003d001636781f6800307d4000806b00110006000810701960492000c009000201040018045009200840024001801201040238001010a001c001827900de089c014800b03a606442b5856d0b864be4aa0816124421d7c229400b810a089c01485cf04750006000801d0011) (ReplayFast.packedGroup 1 0x1000e002c06140018002017c07980410006017c01b8035001a017c0048079001e18fc0028024801f017c00480c505f9003601981f68017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37252 : (runProg 6 (evenMask 217) (s37252,get4 s37252 0) p37252).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6345 := (m.poolC false [17, 63] [40] 0 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6347 := (m.poolC false [17, 63] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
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
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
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
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h38 h64 h78 h87 h91 h93 h102 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37252 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3390,(R Z7379 u16 16),(R u1 Z3 1)⟩,⟨Z774,(R Z4751 u78 78),Z774,Z774⟩,⟨(R u93 Z1602 93),(R (R Z5626 u38 38) u102 102),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2508 113),(R Z6854 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z165,Z3683,Z7474,Z165⟩,⟨Z1008,Z4921,Z1008,Z1008⟩,⟨Z1850,Z5846,Z1850,Z1850⟩,⟨Z2666,Z6976,Z2666,Z2666⟩⟩,⟨⟨Z354,Z3982,Z7639,Z354⟩,⟨(R u87 Z1199 87),(R Z5078 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R Z2098 u102 102),Z6318,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨(R Z2865 u64 64),(R Z7181 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z505,Z4310,(R (R Z7765 u64 64) u128 128),Z505⟩,⟨Z1358,(R (R Z5277 u38 38) u102 102),Z1358,Z1358⟩,⟨(R u45 Z2298 45),(R Z6715 u16 16),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z7301 u16 16),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,Z7401,(R u65 Z32 65)⟩,⟨(R Z827 u78 78),Z4783,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1652,Z5754,Z1652,Z1652⟩,⟨(R u49 Z2524 49),Z6906,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z187,Z3759,(R (R Z7511 u64 64) u128 128),Z187⟩,⟨Z1031,Z4948,Z1031,Z1031⟩,⟨Z1887,Z5992,Z1887,Z1887⟩,⟨(R u113 Z2714 113),(R Z7001 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z381,Z4081,(R Z7656 u30 30),Z381⟩,⟨(R u87 Z1234 87),(R Z5152 u78 78),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2199,(R (R Z6400 u64 64) u128 128),Z2199,Z2199⟩,⟨(R Z2891 u128 128),(R Z7218 u30 30),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z559 u91 91),Z4562,(R Z7788 u30 30),(R Z559 u91 91)⟩,⟨(R u27 Z1416 27),Z5302,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u109 Z2319 109),Z6760,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7321 u16 16),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3524,(R (R Z7422 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z925,Z4859,Z925,Z925⟩,⟨Z1678,Z5774,Z1678,Z1678⟩,⟨(R u113 Z2556 113),(R Z6928 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3821,(R (R Z7560 u64 64) u128 128),(R u65 Z237 65)⟩,⟨(R u22 Z1099 22),Z5017,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2032,Z6094,Z2032,Z2032⟩,⟨(R (R Z2786 u86 86) u102 102),Z7049,(R (R Z2786 u86 86) u102 102),(R (R Z2786 u86 86) u102 102)⟩⟩,⟨⟨Z397,(R (R (R Z4157 u38 38) u78 78) u102 102),(R Z7688 u30 30),Z397⟩,⟨Z1310,(R Z5178 u78 78),Z1310,Z1310⟩,⟨(R u107 Z2226 107),Z6518,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2972 u60 60),Z7244,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z608,(R (R Z4632 u38 38) u102 102),(R (R Z7836 u64 64) u128 128),Z608⟩,⟨(R u124 Z1458 124),Z5376,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2339 45),Z6781,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3207 u128 128),(R Z7340 u16 16),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,Z7448,(R u65 Z118 65)⟩,⟨Z992,Z4894,Z992,Z992⟩,⟨(R Z1780 u102 102),Z5810,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2617 113),Z6949,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z325 u23 23),Z3873,(R Z7599 u30 30),(R Z325 u23 23)⟩,⟨(R u87 Z1182 87),Z5047,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2068,(R (R Z6230 u64 64) u128 128),Z2068,Z2068⟩,⟨(R u87 Z2831 87),(R Z7109 u30 30),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z459,Z4214,(R Z7734 u30 30),Z459⟩,⟨Z1342,Z5237,Z1342,Z1342⟩,⟨(R u43 Z2243 43),(R Z6586 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2997,Z7281,Z2997,Z2997⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4716,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1515 93),Z5411,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6820 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3320,(R Z7356 u16 16),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3395,(R Z7384 u16 16),(R u65 Z20 65)⟩,⟨Z809,(R (R (R Z4760 u38 38) u78 78) u102 102),Z809,Z809⟩,⟨(R u93 (R u87 Z1612 87) 93),(R (R Z5631 u38 38) u102 102),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u113 Z2512 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z173,Z3696,(R (R Z7482 u64 64) u128 128),Z173⟩,⟨Z1018,(R (R Z4929 u38 38) u102 102),Z1018,Z1018⟩,⟨Z1866,Z5864,Z1866,Z1866⟩,⟨(R u124 Z2671 124),Z6982,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z360,Z4010,(R Z7643 u30 30),Z360⟩,⟨(R u22 Z1213 22),(R Z5083 u78 78),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6336,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2870,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨Z509,Z4448,(R Z7772 u30 30),Z509⟩,⟨(R u27 Z1365 27),Z5283,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u45 Z2306 45),Z6720,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3105,(R Z7307 u16 16),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3464,Z7406,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4794,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1657,Z5759,Z1657,Z1657⟩,⟨(R u49 Z2528 49),Z6915,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z191,Z3763,(R (R Z7530 u64 64) u128 128),Z191⟩,⟨Z1035,Z4982,Z1035,Z1035⟩,⟨(R u109 Z1930 109),(R (R Z6028 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2726 113),(R Z7005 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z385,Z4104,Z7673,Z385⟩,⟨Z1244,(R (R (R Z5157 u38 38) u78 78) u102 102),Z1244,Z1244⟩,⟨Z2203,(R (R Z6446 u64 64) u128 128),Z2203,Z2203⟩,⟨(R u113 Z2924 113),Z7227,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z587 u16 16),Z4572,(R Z7792 u30 30),(R Z587 u16 16)⟩,⟨Z1424,Z5308,Z1424,Z1424⟩,⟨(R u109 Z2323 109),(R Z6766 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7326 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3550,Z7429,(R u65 Z70 65)⟩,⟨(R Z932 u86 86),Z4863,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5779,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2575,Z6933,Z2575,Z2575⟩⟩,⟨⟨(R u22 Z250 22),Z3829,(R Z7569 u30 30),(R u22 Z250 22)⟩,⟨(R u22 Z1107 22),Z5025,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2046,Z6112,Z2046,Z2046⟩,⟨Z2804,(R Z7055 u16 16),Z2804,Z2804⟩⟩,⟨⟨Z401,(R Z4166 u78 78),(R (R Z7696 u64 64) u128 128),Z401⟩,⟨Z1317,(R Z5185 u78 78),Z1317,Z1317⟩,⟨(R u107 Z2230 107),(R Z6534 u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2978,Z7253,Z2978,Z2978⟩⟩,⟨⟨Z614,(R (R Z4646 u38 38) u102 102),(R (R Z7842 u64 64) u128 128),Z614⟩,⟨(R u93 Z1494 93),Z5381,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2381 u78 78) u102 102),Z6788,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨Z3211,(R (R Z7344 u16 16) u30 30),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3633,(R Z7453 u30 30),(R u65 Z128 65)⟩,⟨Z996,Z4900,Z996,Z996⟩,⟨(R u43 Z1789 43),(R (R Z5822 u38 38) u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2649 u60 60),Z6960,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z331,Z3878,(R Z7603 u30 30),Z331⟩,⟨(R u87 Z1186 87),Z5053,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2080,(R (R Z6258 u16 16) u30 30),Z2080,Z2080⟩,⟨Z2841,(R Z7138 u30 30),Z2841,Z2841⟩⟩,⟨⟨Z472,Z4237,(R Z7738 u30 30),Z472⟩,⟨Z1346,Z5242,Z1346,Z1346⟩,⟨(R u43 Z2249 43),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7287,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4732,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u93 Z1546 93),Z5608,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨Z2479,(R (R Z6828 u64 64) u128 128),Z2479,Z2479⟩,⟨Z3339,(R (R (R Z7361 u16 16) u64 64) u128 128),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3432,(R (R (R Z7391 u16 16) u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z813,(R Z4766 u78 78),Z813,Z813⟩,⟨Z1625,Z5642,Z1625,Z1625⟩,⟨(R u113 Z2516 113),Z6889,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z179,Z3715,(R (R Z7488 u64 64) u128 128),Z179⟩,⟨Z1022,Z4935,Z1022,Z1022⟩,⟨Z1876,Z5962,Z1876,Z1876⟩,⟨Z2677,(R Z6992 u30 30),Z2677,Z2677⟩⟩,⟨⟨Z369,Z4032,Z7648,Z369⟩,⟨(R u22 Z1217 22),(R (R (R Z5119 u38 38) u78 78) u102 102),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6347 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2878,Z7192,Z2878,Z2878⟩⟩,⟨⟨(R u43 Z519 43),Z4462,(R Z7778 u30 30),(R u43 Z519 43)⟩,⟨(R u27 Z1371 27),(R (R Z5288 u38 38) u102 102),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 Z2310 45),Z6727,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3134 109),(R (R Z7311 u16 16) u30 30),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,Z7412,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4828,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1665,(R (R Z5763 u38 38) u102 102),Z1665,Z1665⟩,⟨(R u49 Z2532 49),(R Z6919 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3773,(R Z7534 u30 30),(R u1 Z200 1)⟩,⟨Z1040,Z4987,Z1040,Z1040⟩,⟨Z1996,Z6044,Z1996,Z1996⟩,⟨(R u22 Z2749 22),Z7012,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z389,Z4120,(R (R Z7677 u64 64) u128 128),Z389⟩,⟨(R Z1253 u86 86),(R Z5161 u78 78),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u43 Z2212 43),(R Z6458 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2946,Z7233,Z2946,Z2946⟩⟩,⟨⟨Z592,Z4586,(R (R Z7802 u64 64) u128 128),Z592⟩,⟨Z1450,(R (R Z5344 u38 38) u102 102),Z1450,Z1450⟩,⟨(R u109 Z2327 109),(R (R Z6770 u16 16) u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3191,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3563,Z7434,(R u1 Z91 1)⟩,⟨(R Z959 u23 23),(R (R Z4868 u38 38) u102 102),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1754 u38 38),Z5785,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u49 Z2588 49),(R Z6937 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3843,Z7584,(R (R Z295 u78 78) u102 102)⟩,⟨(R (R u22 Z1116 22) u30 30),(R (R Z5030 u38 38) u102 102),(R (R u22 Z1116 22) u30 30),(R (R u22 Z1116 22) u30 30)⟩,⟨Z2054,(R Z6136 u30 30),Z2054,Z2054⟩,⟨Z2818,(R Z7064 u16 16),Z2818,Z2818⟩⟩,⟨⟨Z405,(R Z4174 u78 78),Z7714,Z405⟩,⟨Z1327,Z5195,Z1327,Z1327⟩,⟨(R u107 Z2235 107),Z6554,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z2985 124),(R Z7260 u30 30),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z618,Z4692,(R (R Z7850 u64 64) u128 128),Z618⟩,⟨(R u93 Z1500 93),(R (R Z5392 u38 38) u102 102),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6797 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3236 u64 64),(R Z7348 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨Z147,Z3641,(R Z7457 u30 30),Z147⟩,⟨Z1000,(R Z4908 u78 78),Z1000,Z1000⟩,⟨(R u107 Z1819 107),(R (R Z5827 u38 38) u102 102),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2653 u60 60),Z6965,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u87 Z336 87),Z3883,Z7619,(R u87 Z336 87)⟩,⟨(R u87 Z1190 87),(R Z5064 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2084,Z6296,Z2084,Z2084⟩,⟨Z2847,(R Z7173 u16 16),Z2847,Z2847⟩⟩,⟨⟨Z483,Z4252,(R (R Z7747 u64 64) u128 128),Z483⟩,⟨Z1350,Z5268,Z1350,Z1350⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6638,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z3080 124),(R Z7293 u16 16),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4738,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1571 u78 78) u86 86),Z5612,(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R Z2485 u128 128),(R Z6839 u30 30),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3357,(R (R Z7365 u16 16) u30 30),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3451,(R (R (R Z7396 u16 16) u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z823,(R (R Z4776 u38 38) u102 102),Z823,Z823⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5648,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2520 113),(R Z6901 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z183,Z3722,Z7502,Z183⟩,⟨Z1027,Z4943,Z1027,Z1027⟩,⟨Z1882,Z5984,Z1882,Z1882⟩,⟨(R u49 Z2694 49),Z6997,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z377 u16 16),Z4046,(R Z7652 u30 30),(R Z377 u16 16)⟩,⟨Z1221,(R Z5148 u78 78),Z1221,Z1221⟩,⟨Z2177,Z6364,Z2177,Z2177⟩,⟨(R Z2887 u128 128),Z7200,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u107 Z545 107),Z4554,(R Z7783 u30 30),(R u107 Z545 107)⟩,⟨(R u27 Z1385 27),Z5294,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u109 Z2314 109),(R Z6739 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3143 109),(R Z7317 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3505,Z7417,(R u65 Z62 65)⟩,⟨(R u22 Z894 22),Z4833,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R Z1674 u128 128),Z5769,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2552 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3795,(R (R (R Z7538 u30 30) u64 64) u128 128),(R u65 Z226 65)⟩,⟨(R u93 (R u87 Z1082 87) 93),(R (R Z5013 u38 38) u102 102),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z2018,Z6062,Z2018,Z2018⟩,⟨(R Z2782 u86 86),(R (R Z7026 u64 64) u128 128),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨Z393,(R Z4138 u78 78),Z7682,Z393⟩,⟨(R u93 Z1287 93),(R (R (R Z5168 u38 38) u78 78) u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u43 Z2222 43),(R Z6498 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2965,(R (R Z7237 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨Z597,Z4616,(R (R Z7829 u64 64) u128 128),Z597⟩,⟨(R u124 Z1454 124),Z5351,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2332 45),(R Z6777 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3203,(R Z7336 u16 16),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3613,(R (R Z7443 u64 64) u128 128),(R u1 Z104 1)⟩,⟨(R Z986 u91 91),(R (R Z4879 u38 38) u102 102),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1772,(R (R Z5792 u38 38) u102 102),Z1772,Z1772⟩,⟨(R u113 Z2604 113),Z6941,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),Z3854,Z7592,(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨(R u87 Z1178 87),(R (R Z5035 u38 38) u102 102),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2058,Z6194,Z2058,Z2058⟩,⟨(R u87 Z2822 87),(R (R Z7081 u64 64) u128 128),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4186 u78 78),Z7727,(R u65 Z437 65)⟩,⟨Z1336,Z5203,Z1336,Z1336⟩,⟨(R u107 Z2239 107),(R Z6570 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2989,Z7267,Z2989,Z2989⟩⟩,⟨⟨(R u45 Z633 45),Z4704,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u93 Z1509 93),Z5401,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6808,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3261 u128 128),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨Z161,Z3656,Z7463,Z161⟩,⟨Z1004,(R Z4915 u78 78),Z1004,Z1004⟩,⟨Z1837,(R (R Z5833 u38 38) u102 102),Z1837,Z1837⟩,⟨Z2661,(R (R Z6970 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z3942 u38 38) u102 102),(R (R Z7632 u64 64) u128 128),(R u87 Z345 87)⟩,⟨(R u87 Z1195 87),(R Z5069 u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2094,Z6310,Z2094,Z2094⟩,⟨Z2856,(R Z7177 u16 16),Z2856,Z2856⟩⟩,⟨⟨Z495,Z4280,Z7759,Z495⟩,⟨Z1354,Z5272,Z1354,Z1354⟩,⟨(R u107 Z2275 107),(R (R Z6710 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 Z3094 124),(R Z7297 u16 16),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z753,Z4746,Z753,Z753⟩,⟨Z1582,(R (R Z5617 u38 38) u102 102),Z1582,Z1582⟩,⟨(R u49 Z2496 49),(R Z6849 u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3382,(R Z7374 u16 16),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3392,(R Z7381 u16 16),(R u1 Z4 1)⟩,⟨Z775,(R Z4752 u78 78),Z775,Z775⟩,⟨(R u87 Z1606 87),(R (R Z5627 u38 38) u102 102),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2509 113),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z166,Z3684,Z7475,Z166⟩,⟨Z1009,Z4924,Z1009,Z1009⟩,⟨Z1853,Z5849,Z1853,Z1853⟩,⟨Z2667,Z6978,Z2667,Z2667⟩⟩,⟨⟨Z356,Z3984,Z7640,Z356⟩,⟨(R u87 Z1200 87),(R Z5079 u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R Z2099 u102 102),Z6322,(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R Z2866 u64 64),(R Z7183 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z506 u78 78),Z4430,(R (R Z7768 u64 64) u128 128),(R Z506 u78 78)⟩,⟨Z1359,Z5278,Z1359,Z1359⟩,⟨(R u45 Z2299 45),Z6716,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3102 124),(R Z7303 u16 16),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,(R Z7402 u30 30),(R u65 Z34 65)⟩,⟨Z828,Z4786,Z828,Z828⟩,⟨Z1653,Z5755,Z1653,Z1653⟩,⟨(R u49 Z2525 49),Z6907,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z188,Z3760,(R Z7522 u30 30),Z188⟩,⟨Z1032,Z4950,Z1032,Z1032⟩,⟨Z1888,(R Z5994 u30 30),Z1888,Z1888⟩,⟨(R u113 Z2718 113),(R Z7002 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z382,Z4083,(R Z7658 u30 30),Z382⟩,⟨(R u87 Z1235 87),(R Z5153 u78 78),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2200,Z6404,Z2200,Z2200⟩,⟨(R Z2892 u128 128),Z7223,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z565,Z4566,(R Z7789 u30 30),Z565⟩,⟨(R u27 Z1418 27),Z5303,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 Z2320 109),(R (R Z6763 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3158,(R Z7322 u16 16),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3528,Z7423,(R u65 Z67 65)⟩,⟨Z929,(R (R Z4860 u38 38) u102 102),Z929,Z929⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5775,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2557 113),(R Z6930 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3823,(R (R Z7563 u64 64) u128 128),(R u65 Z239 65)⟩,⟨(R u22 Z1101 22),Z5019,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2041,(R (R Z6098 u64 64) u128 128),Z2041,Z2041⟩,⟨Z2787,(R (R Z7052 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z398,(R (R (R Z4159 u38 38) u78 78) u102 102),Z7691,Z398⟩,⟨Z1311,(R Z5179 u78 78),Z1311,Z1311⟩,⟨(R u107 Z2227 107),Z6520,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 Z2973 124),Z7246,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z610,(R (R Z4634 u38 38) u102 102),Z7837,Z610⟩,⟨(R u124 Z1459 124),Z5377,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2356 109),(R Z6784 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3208 u128 128),(R Z7341 u16 16),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3619,Z7449,(R u65 Z125 65)⟩,⟨Z993,Z4896,Z993,Z993⟩,⟨Z1781,(R (R Z5817 u38 38) u102 102),Z1781,Z1781⟩,⟨Z2626,(R Z6950 u30 30),Z2626,Z2626⟩⟩,⟨⟨Z328,Z3874,(R Z7600 u30 30),Z328⟩,⟨(R u87 Z1183 87),Z5049,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2069,(R (R Z6232 u64 64) u128 128),Z2069,Z2069⟩,⟨(R u87 Z2833 87),Z7112,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z460,(R (R Z4224 u38 38) u102 102),(R Z7735 u30 30),Z460⟩,⟨Z1343,Z5238,Z1343,Z1343⟩,⟨(R u43 Z2244 43),(R Z6590 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2999,(R (R Z7282 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4718,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1516 93),Z5413,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6821,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3324,(R Z7357 u16 16),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3397,(R (R (R Z7387 u16 16) u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z810,(R Z4761 u78 78),Z810,Z810⟩,⟨(R u93 (R u87 Z1613 87) 93),Z5633,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u113 Z2513 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z175,Z3708,Z7484,Z175⟩,⟨Z1019,Z4930,Z1019,Z1019⟩,⟨Z1869,Z5865,Z1869,Z1869⟩,⟨(R u124 Z2672 124),Z6988,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z363,Z4012,Z7644,Z363⟩,⟨(R u22 Z1214 22),(R Z5086 u78 78),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6342,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2872,Z7189,Z2872,Z2872⟩⟩,⟨⟨(R Z510 u78 78),Z4452,(R (R (R Z7775 u30 30) u64 64) u128 128),(R Z510 u78 78)⟩,⟨(R u27 Z1366 27),Z5284,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u45 Z2307 45),Z6721,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u45 Z3108 45),(R Z7308 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3465,Z7407,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4795,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1659,Z5760,Z1659,Z1659⟩,⟨(R u49 Z2529 49),(R (R Z6916 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z192,Z3764,(R Z7531 u30 30),Z192⟩,⟨Z1036,(R (R Z4983 u38 38) u102 102),Z1036,Z1036⟩,⟨(R u109 Z1931 109),Z6032,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2731,(R Z7006 u30 30),Z2731,Z2731⟩⟩,⟨⟨Z386,Z4108,Z7674,Z386⟩,⟨Z1245,(R Z5158 u78 78),Z1245,Z1245⟩,⟨Z2204,(R (R Z6448 u64 64) u128 128),Z2204,Z2204⟩,⟨(R u113 Z2928 113),Z7228,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z588 u16 16),Z4574,(R (R (R Z7793 u30 30) u64 64) u128 128),(R Z588 u16 16)⟩,⟨Z1425,Z5309,Z1425,Z1425⟩,⟨(R u109 Z2324 109),(R Z6767 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7327 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3553,Z7430,(R u65 Z71 65)⟩,⟨Z933,Z4864,Z933,Z933⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5781,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2576 49),Z6934,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3830,Z7574,(R u22 Z261 22)⟩,⟨(R u22 Z1108 22),Z5027,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2047,Z6120,Z2047,Z2047⟩,⟨(R Z2810 u23 23),(R Z7056 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z402,(R Z4168 u78 78),(R Z7703 u30 30),Z402⟩,⟨Z1321,(R Z5186 u78 78),Z1321,Z1321⟩,⟨(R u107 Z2232 107),Z6538,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2979,Z7255,Z2979,Z2979⟩⟩,⟨⟨Z615,(R (R Z4648 u38 38) u102 102),Z7843,Z615⟩,⟨(R u93 Z1497 93),(R (R Z5382 u38 38) u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6789,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3232 u64 64),(R Z7345 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3635,(R Z7454 u30 30),(R u65 Z130 65)⟩,⟨Z997,Z4903,Z997,Z997⟩,⟨Z1807,(R (R Z5823 u38 38) u102 102),Z1807,Z1807⟩,⟨(R Z2650 u60 60),Z6961,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u87 Z332 87),Z3880,(R (R (R Z7604 u30 30) u64 64) u128 128),(R u87 Z332 87)⟩,⟨(R u87 Z1187 87),Z5056,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2081,(R (R Z6260 u16 16) u30 30),Z2081,Z2081⟩,⟨Z2843,(R Z7140 u30 30),Z2843,Z2843⟩⟩,⟨⟨Z474,Z4238,(R Z7739 u30 30),Z474⟩,⟨Z1347,Z5243,Z1347,Z1347⟩,⟨(R u43 Z2251 43),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7288,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4733 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u93 Z1549 93),(R (R Z5609 u38 38) u102 102),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R Z2482 u128 128),(R Z6830 u30 30),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3351,(R (R Z7362 u16 16) u30 30),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3433,(R Z7392 u16 16),(R u65 Z25 65)⟩,⟨Z820,(R Z4767 u78 78),Z820,Z820⟩,⟨Z1630,Z5643,Z1630,Z1630⟩,⟨(R u113 Z2517 113),Z6891,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z180,Z3716,Z7491,Z180⟩,⟨Z1024,Z4936,Z1024,Z1024⟩,⟨Z1877,Z5964,Z1877,Z1877⟩,⟨(R u49 Z2682 49),Z6993,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z372,Z4036,Z7649,Z372⟩,⟨Z1218,(R Z5122 u78 78),Z1218,Z1218⟩,⟨Z2155,(R (R Z6348 u64 64) u128 128),Z2155,Z2155⟩,⟨Z2879,(R Z7193 u30 30),Z2879,Z2879⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4463,(R Z7779 u30 30),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u27 Z1377 27),(R (R Z5290 u38 38) u102 102),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u45 Z2311 45),(R (R Z6730 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3137 109),(R Z7314 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3495,Z7413,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4829,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1668,(R (R Z5764 u38 38) u102 102),Z1668,Z1668⟩,⟨(R u113 Z2549 113),(R Z6920 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3774,(R Z7535 u30 30),(R u1 Z206 1)⟩,⟨Z1041,Z4989,Z1041,Z1041⟩,⟨Z2006,Z6052,Z2006,Z2006⟩,⟨Z2762,(R (R Z7015 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨Z390,(R Z4122 u78 78),Z7678,Z390⟩,⟨Z1254,(R (R (R Z5165 u38 38) u78 78) u102 102),Z1254,Z1254⟩,⟨(R u43 Z2213 43),(R Z6460 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2952,Z7234,Z2952,Z2952⟩⟩,⟨⟨Z593,Z4588,(R (R Z7811 u64 64) u128 128),Z593⟩,⟨Z1451,Z5346,Z1451,Z1451⟩,⟨(R u109 Z2328 109),(R Z6773 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3193,(R Z7332 u16 16),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3572,(R Z7435 u30 30),(R u1 Z92 1)⟩,⟨(R u87 Z968 87),(R (R Z4876 u38 38) u102 102),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1755,(R (R Z5789 u38 38) u102 102),Z1755,Z1755⟩,⟨(R u49 Z2591 49),Z6938,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3847,(R (R Z7587 u64 64) u128 128),(R (R Z296 u86 86) u102 102)⟩,⟨(R u87 Z1175 87),(R (R Z5031 u38 38) u102 102),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2055,(R (R Z6168 u64 64) u128 128),Z2055,Z2055⟩,⟨Z2819,(R Z7065 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R u1 Z414 1),(R Z4176 u78 78),Z7721,(R u1 Z414 1)⟩,⟨(R Z1328 u30 30),Z5198,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u107 Z2236 107),Z6556,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z2986 124),(R Z7261 u30 30),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u45 Z622 45),Z4694,(R (R Z7851 u64 64) u128 128),(R u45 Z622 45)⟩,⟨(R u93 Z1503 93),(R (R Z5393 u38 38) u102 102),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6801,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3237,(R Z7349 u16 16),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z158,Z3642,(R Z7458 u30 30),Z158⟩,⟨Z1001,(R Z4911 u78 78),Z1001,Z1001⟩,⟨(R u107 Z1827 107),(R (R Z5828 u38 38) u102 102),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2654 u60 60),Z6966,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u87 Z340 87),Z3884,(R (R Z7626 u64 64) u128 128),(R u87 Z340 87)⟩,⟨(R u87 Z1191 87),(R (R (R Z5065 u38 38) u78 78) u102 102),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2085,Z6300,Z2085,Z2085⟩,⟨Z2850,(R Z7174 u16 16),Z2850,Z2850⟩⟩,⟨⟨Z484,Z4262,Z7750,Z484⟩,⟨Z1351,(R (R Z5269 u38 38) u102 102),Z1351,Z1351⟩,⟨(R u107 Z2272 107),(R (R Z6688 u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 Z3082 124),(R Z7294 u16 16),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4741,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1572,Z5613,Z1572,Z1572⟩,⟨(R Z2486 u128 128),Z6844,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3359,(R (R Z7366 u16 16) u30 30),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3452,(R (R (R Z7397 u16 16) u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R Z824 u78 78),Z4779,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5649,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2521 113),Z6902,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z184,Z3737,(R Z7503 u30 30),Z184⟩,⟨Z1028,(R (R Z4944 u38 38) u102 102),Z1028,Z1028⟩,⟨Z1884,Z5986,Z1884,Z1884⟩,⟨(R u113 Z2708 113),Z6998,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4048,(R Z7653 u30 30),(R Z378 u16 16)⟩,⟨(R Z1226 u23 23),(R (R (R Z5149 u38 38) u78 78) u102 102),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2178,(R Z6366 u30 30),Z2178,Z2178⟩,⟨(R Z2888 u128 128),(R (R Z7201 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4557 u38 38) u102 102),(R Z7784 u30 30),(R u107 Z547 107)⟩,⟨Z1413,Z5296,Z1413,Z1413⟩,⟨(R u109 Z2315 109),(R Z6748 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3145 109),(R Z7318 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3506,Z7418,(R u65 Z63 65)⟩,⟨Z907,Z4834,Z907,Z907⟩,⟨(R Z1675 u128 128),Z5770,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2553 113),(R Z6924 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3799,(R (R Z7551 u64 64) u128 128),(R u65 Z227 65)⟩,⟨(R u93 (R u87 Z1083 87) 93),Z5014,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z2020,(R Z6066 u30 30),Z2020,Z2020⟩,⟨(R (R Z2783 u86 86) u102 102),(R (R Z7030 u64 64) u128 128),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨Z394,(R Z4150 u78 78),Z7683,Z394⟩,⟨(R Z1304 u91 91),(R (R (R Z5170 u38 38) u78 78) u102 102),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2223 43),Z6502,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2968 u60 60),Z7238,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z602,(R (R Z4624 u38 38) u102 102),(R (R Z7831 u64 64) u128 128),Z602⟩,⟨(R u124 Z1455 124),Z5373,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2333 45),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3204,(R Z7337 u16 16),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3614,(R Z7444 u30 30),(R u65 Z115 65)⟩,⟨Z989,(R (R Z4881 u38 38) u102 102),Z989,Z989⟩,⟨Z1777,(R (R Z5794 u38 38) u102 102),Z1777,Z1777⟩,⟨(R u113 Z2605 113),Z6942,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z300,Z3861,Z7593,Z300⟩,⟨(R u87 Z1179 87),Z5040,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2059,(R Z6198 u30 30),Z2059,Z2059⟩,⟨(R u87 Z2823 87),(R Z7086 u30 30),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4188 u78 78),Z7728,(R u65 Z440 65)⟩,⟨Z1337,Z5204,Z1337,Z1337⟩,⟨(R u107 Z2240 107),(R Z6574 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2990,Z7268,Z2990,Z2990⟩⟩,⟨⟨(R u109 Z657 109),Z4706,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1510 93),Z5402,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨Z2435,(R Z6809 u30 30),Z2435,Z2435⟩,⟨(R Z3262 u128 128),(R (R Z7353 u16 16) u30 30),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨Z162,Z3660,Z7464,Z162⟩,⟨Z1005,(R Z4916 u78 78),Z1005,Z1005⟩,⟨Z1840,(R (R Z5834 u38 38) u102 102),Z1840,Z1840⟩,⟨(R u124 Z2662 124),Z6971,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u87 Z346 87),Z3976,Z7633,(R u87 Z346 87)⟩,⟨(R u87 Z1196 87),(R Z5071 u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2095,Z6312,Z2095,Z2095⟩,⟨Z2859,(R Z7178 u16 16),Z2859,Z2859⟩⟩,⟨⟨Z499,(R (R Z4284 u38 38) u102 102),Z7760,Z499⟩,⟨Z1355,Z5273,Z1355,Z1355⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z6712 u64 64) u128 128),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3098 124),(R (R Z7298 u16 16) u30 30),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z755,Z4747,Z755,Z755⟩,⟨(R u27 Z1591 27),Z5623,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u49 Z2505 49),(R Z6850 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3384,(R Z7375 u16 16),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3393,(R (R (R Z7382 u16 16) u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z776,(R Z4758 u78 78),Z776,Z776⟩,⟨(R u87 Z1607 87),(R (R Z5628 u38 38) u102 102),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2510 113),Z6869,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z167,Z3688,(R (R Z7478 u64 64) u128 128),Z167⟩,⟨Z1016,Z4927,Z1016,Z1016⟩,⟨Z1856,Z5853,Z1856,Z1856⟩,⟨(R u124 Z2668 124),Z6980,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z357,Z3988,Z7641,Z357⟩,⟨Z1201,(R (R (R Z5080 u38 38) u78 78) u102 102),Z1201,Z1201⟩,⟨Z2100,Z6330,Z2100,Z2100⟩,⟨Z2867,(R Z7184 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R Z507 u78 78),Z4432,(R Z7769 u30 30),(R Z507 u78 78)⟩,⟨(R u27 Z1361 27),Z5280,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u45 Z2300 45),Z6718,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R u124 Z3103 124) u128 128),(R Z7304 u16 16),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3462,Z7403,Z35⟩,⟨(R Z829 u78 78),Z4789,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1654,Z5756,Z1654,Z1654⟩,⟨(R u49 Z2526 49),(R Z6908 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z189,Z3761,Z7526,Z189⟩,⟨Z1033,Z4951,Z1033,Z1033⟩,⟨Z1889,Z6010,Z1889,Z1889⟩,⟨(R u113 Z2719 113),(R Z7003 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z383,(R (R Z4092 u38 38) u102 102),(R (R (R Z7659 u30 30) u64 64) u128 128),Z383⟩,⟨(R u87 Z1236 87),(R Z5155 u78 78),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2201,(R Z6416 u30 30),Z2201,Z2201⟩,⟨(R u49 Z2902 49),Z7225,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z579,Z4568,(R (R (R Z7790 u30 30) u64 64) u128 128),Z579⟩,⟨(R u27 Z1419 27),Z5305,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 Z2321 109),(R Z6764 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3163,(R (R Z7323 u16 16) u30 30),Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3545,Z7424,(R u65 Z68 65)⟩,⟨(R Z930 u86 86),Z4861,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5777,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2558 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z244,Z3825,Z7567,Z244⟩,⟨(R u22 Z1102 22),(R (R Z5021 u38 38) u102 102),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2043,(R (R Z6100 u64 64) u128 128),Z2043,Z2043⟩,⟨Z2795,(R Z7053 u16 16),Z2795,Z2795⟩⟩,⟨⟨Z399,(R (R (R Z4160 u38 38) u78 78) u102 102),Z7693,Z399⟩,⟨Z1315,(R Z5182 u78 78),Z1315,Z1315⟩,⟨(R u107 Z2228 107),(R (R Z6530 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 Z2975 124),(R (R Z7247 u64 64) u128 128),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z612,(R (R Z4636 u38 38) u102 102),(R (R Z7839 u64 64) u128 128),Z612⟩,⟨(R Z1460 u91 91),Z5378,(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u109 Z2358 109),Z6785,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3209,(R (R (R Z7342 u16 16) u64 64) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,Z7451,(R u65 Z126 65)⟩,⟨Z994,Z4897,Z994,Z994⟩,⟨(R Z1782 u102 102),(R (R Z5818 u38 38) u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2628,(R (R Z6958 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R u87 Z329 87),Z3875,(R Z7601 u30 30),(R u87 Z329 87)⟩,⟨(R u87 Z1184 87),Z5050,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z2071 u38 38),(R Z6236 u16 16),(R Z2071 u38 38),(R Z2071 u38 38)⟩,⟨Z2834,(R Z7128 u30 30),Z2834,Z2834⟩⟩,⟨⟨Z463,Z4234,(R Z7736 u30 30),Z463⟩,⟨Z1344,(R (R Z5239 u38 38) u102 102),Z1344,Z1344⟩,⟨(R u43 Z2246 43),(R Z6594 u30 30),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 (R u27 Z3018 27) 43),Z7283,(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4720,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u93 Z1517 93),Z5414,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6824,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3325,(R Z7358 u16 16),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3399,(R Z7388 u16 16),(R u65 Z22 65)⟩,⟨Z811,(R Z4763 u78 78),Z811,Z811⟩,⟨(R u93 Z1614 93),Z5636,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2514 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z177,Z3710,(R (R Z7485 u64 64) u128 128),Z177⟩,⟨Z1020,Z4932,Z1020,Z1020⟩,⟨Z1873,Z5868,Z1873,Z1873⟩,⟨Z2673,Z6990,Z2673,Z2673⟩⟩,⟨⟨Z365,(R (R Z4020 u38 38) u102 102),Z7646,Z365⟩,⟨(R u22 Z1215 22),(R Z5087 u78 78),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6345 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2873,Z7190,Z2873,Z2873⟩⟩,⟨⟨(R Z511 u78 78),Z4456,(R Z7776 u30 30),(R Z511 u78 78)⟩,⟨(R u27 Z1367 27),(R (R Z5286 u38 38) u102 102),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u45 Z2308 45),(R Z6722 u30 30),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u45 Z3117 45),(R Z7309 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3467,(R (R Z7410 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4797,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1662,(R (R Z5761 u38 38) u102 102),Z1662,Z1662⟩,⟨(R u49 Z2530 49),(R Z6917 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z193,Z3765,(R Z7532 u30 30),Z193⟩,⟨Z1037,Z4985,Z1037,Z1037⟩,⟨(R u109 Z1936 109),Z6034,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2734,(R Z7007 u30 30),Z2734,Z2734⟩⟩,⟨⟨Z387,Z4114,Z7675,Z387⟩,⟨Z1246,(R Z5159 u78 78),Z1246,Z1246⟩,⟨Z2205,Z6452,Z2205,Z2205⟩,⟨(R u113 Z2934 113),(R Z7229 u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z590 u16 16),Z4576,(R (R (R Z7795 u30 30) u64 64) u128 128),(R Z590 u16 16)⟩,⟨Z1427,Z5312,Z1427,Z1427⟩,⟨(R u109 Z2325 109),(R Z6768 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7328 u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3555,Z7432,Z87⟩,⟨(R Z934 u86 86),Z4866,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1731,Z5782,Z1731,Z1731⟩,⟨(R u49 Z2579 49),Z6935,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3831,Z7576,(R Z269 u38 38)⟩,⟨(R u22 Z1111 22),Z5028,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2048,Z6124,Z2048,Z2048⟩,⟨Z2815,(R (R Z7059 u16 16) u30 30),Z2815,Z2815⟩⟩,⟨⟨Z403,(R Z4170 u78 78),(R (R (R Z7704 u30 30) u64 64) u128 128),Z403⟩,⟨Z1322,(R Z5188 u78 78),Z1322,Z1322⟩,⟨(R u107 Z2233 107),Z6542,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z2983 124),(R (R Z7256 u64 64) u128 128),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z616,Z4676,(R (R Z7845 u64 64) u128 128),Z616⟩,⟨(R u93 Z1498 93),Z5388,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6792 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3234 u64 64),(R Z7346 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3637,(R Z7455 u30 30),Z139⟩,⟨Z998,(R Z4904 u78 78),Z998,Z998⟩,⟨(R u107 Z1815 107),(R (R Z5824 u38 38) u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2651,(R Z6962 u30 30),Z2651,Z2651⟩⟩,⟨⟨(R u87 Z334 87),Z3881,Z7608,(R u87 Z334 87)⟩,⟨(R u87 Z1188 87),(R Z5057 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2082,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2082,Z2082⟩,⟨Z2844,(R Z7141 u30 30),Z2844,Z2844⟩⟩,⟨⟨Z475,Z4240,(R (R (R Z7740 u30 30) u64 64) u128 128),Z475⟩,⟨Z1348,Z5245,Z1348,Z1348⟩,⟨(R u107 Z2269 107),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3037 107),(R (R Z7289 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4734,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u93 Z1552 93),Z5610,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨Z2483,Z6835,Z2483,Z2483⟩,⟨Z3352,(R (R Z7363 u16 16) u30 30),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3434,(R Z7393 u16 16),(R u65 Z26 65)⟩,⟨Z821,Z4771,Z821,Z821⟩,⟨(R (R Z1646 u16 16) u30 30),Z5645,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2518 113),(R Z6892 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z181,Z3719,(R Z7492 u30 30),Z181⟩,⟨Z1025,Z4939,Z1025,Z1025⟩,⟨Z1879,Z5970,Z1879,Z1879⟩,⟨(R u49 Z2688 49),Z6994,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z374 u16 16),Z4042,Z7650,(R Z374 u16 16)⟩,⟨Z1219,(R Z5123 u78 78),Z1219,Z1219⟩,⟨Z2175,Z6356,Z2175,Z2175⟩,⟨Z2882,Z7194,Z2882,Z2882⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4466,(R (R (R Z7781 u30 30) u64 64) u128 128),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u27 Z1383 27),(R (R Z5291 u38 38) u102 102),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u45 Z2312 45),(R Z6732 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3139 109),(R Z7315 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,(R Z7414 u30 30),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4830 u38 38) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1672,(R (R Z5766 u38 38) u102 102),Z1672,Z1672⟩,⟨(R u113 Z2550 113),(R Z6921 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3793,(R Z7536 u30 30),(R u65 Z221 65)⟩,⟨Z1042,Z4990,Z1042,Z1042⟩,⟨Z2015,Z6056,Z2015,Z2015⟩,⟨Z2771,(R (R Z7021 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z391,(R Z4124 u78 78),Z7679,Z391⟩,⟨(R Z1279 u29 29),(R (R (R Z5166 u38 38) u78 78) u102 102),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u43 Z2214 43),(R (R Z6492 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2953,Z7235,Z2953,Z2953⟩⟩,⟨⟨Z594,(R (R Z4592 u38 38) u102 102),(R (R Z7814 u64 64) u128 128),Z594⟩,⟨(R u124 Z1452 124),Z5347,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2329,(R Z6774 u16 16),Z2329,Z2329⟩,⟨Z3201,(R Z7333 u16 16),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3575,Z7440,(R u1 Z100 1)⟩,⟨(R u87 Z969 87),(R (R Z4877 u38 38) u102 102),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R Z1756 u38 38),(R (R Z5790 u38 38) u102 102),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2602 113),Z6939,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),Z3848,(R Z7588 u30 30),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨(R u87 Z1176 87),(R (R Z5032 u38 38) u102 102),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2056,Z6174,Z2056,Z2056⟩,⟨(R u87 Z2820 87),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4182 u78 78),Z7723,(R u1 Z423 1)⟩,⟨Z1334,(R (R Z5200 u38 38) u102 102),Z1334,Z1334⟩,⟨(R u107 Z2237 107),(R (R Z6566 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z2987 124),(R Z7263 u30 30),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u45 Z625 45),Z4696,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u93 Z1506 93),(R (R Z5395 u38 38) u102 102),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6805 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3258 u128 128),(R Z7350 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨Z159,Z3652,(R Z7459 u30 30),Z159⟩,⟨Z1002,(R Z4912 u78 78),Z1002,Z1002⟩,⟨(R u107 Z1828 107),(R (R Z5830 u38 38) u102 102),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u124 Z2659 124),Z6967,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u87 Z342 87),Z3885,Z7628,(R u87 Z342 87)⟩,⟨(R u87 Z1192 87),(R Z5067 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2092,Z6304,Z2092,Z2092⟩,⟨Z2852,(R Z7175 u16 16),Z2852,Z2852⟩⟩,⟨⟨Z488,Z4274,Z7757,Z488⟩,⟨Z1352,Z5270,Z1352,Z1352⟩,⟨(R u107 Z2273 107),Z6694,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z3087 124),(R Z7295 u16 16),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4743 u38 38) u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u27 Z1578 27),Z5615,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u49 Z2490 49),(R (R Z6847 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3373,(R (R Z7368 u16 16) u30 30),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3454,Z7398,(R u65 Z30 65)⟩,⟨(R Z825 u78 78),Z4780,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5652,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2522,Z6904,Z2522,Z2522⟩⟩,⟨⟨Z185,Z3756,Z7506,Z185⟩,⟨Z1029,Z4946,Z1029,Z1029⟩,⟨Z1885,Z5988,Z1885,Z1885⟩,⟨(R u113 Z2712 113),Z6999,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4050 u78 78),(R Z7654 u30 30),(R Z379 u16 16)⟩,⟨(R u87 Z1232 87),(R Z5150 u78 78),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2180,Z6386,Z2180,Z2180⟩,⟨Z2889,Z7215,Z2889,Z2889⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4559 u38 38) u102 102),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u107 Z551 107)⟩,⟨(R u27 Z1414 27),Z5297,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u109 Z2316 109),Z6751,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3517,Z7419,(R u65 Z64 65)⟩,⟨Z923,Z4836,Z923,Z923⟩,⟨(R Z1676 u128 128),Z5772,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2554 113),(R Z6925 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3800,Z7552,(R u65 Z231 65)⟩,⟨(R u22 Z1096 22),Z5015,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2021,(R Z6068 u30 30),Z2021,Z2021⟩,⟨(R (R Z2784 u86 86) u102 102),(R (R Z7033 u64 64) u128 128),(R (R Z2784 u86 86) u102 102),(R (R Z2784 u86 86) u102 102)⟩⟩,⟨⟨Z395,(R Z4152 u78 78),(R (R Z7684 u64 64) u128 128),Z395⟩,⟨Z1307,(R (R (R Z5171 u38 38) u78 78) u102 102),Z1307,Z1307⟩,⟨(R u43 Z2224 43),Z6506,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2970 u60 60),(R Z7239 u30 30),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z603,(R (R Z4626 u38 38) u102 102),Z7833,Z603⟩,⟨Z1456,(R (R Z5374 u38 38) u102 102),Z1456,Z1456⟩,⟨(R u45 Z2335 45),Z6779,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3205 u128 128),(R Z7338 u16 16),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3615,Z7445,(R u65 Z116 65)⟩,⟨Z990,(R (R Z4882 u38 38) u102 102),Z990,Z990⟩,⟨(R Z1778 u102 102),(R (R Z5795 u38 38) u102 102),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2613 113),Z6944,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z309,Z3866,(R (R Z7596 u64 64) u128 128),Z309⟩,⟨(R u87 Z1180 87),Z5041,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2066,Z6218,Z2066,Z2066⟩,⟨(R u87 Z2828 87),Z7097,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u65 Z446 65),Z4190,(R (R Z7729 u64 64) u128 128),(R u65 Z446 65)⟩,⟨Z1338,Z5206,Z1338,Z1338⟩,⟨(R u107 Z2241 107),(R Z6578 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2991,(R (R Z7271 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨(R u109 Z659 109),Z4708,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1513 93),Z5408,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R Z2456 u64 64),(R (R Z6817 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3263,(R Z7354 u16 16),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z163,Z3680,(R (R Z7467 u64 64) u128 128),Z163⟩,⟨Z1006,(R Z4917 u78 78),Z1006,Z1006⟩,⟨Z1841,(R (R Z5837 u38 38) u102 102),Z1841,Z1841⟩,⟨(R u124 Z2663 124),Z6972,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z348,(R Z3978 u78 78),Z7637,Z348⟩,⟨(R u87 Z1197 87),(R Z5072 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z2096 u102 102),(R Z6314 u30 30),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R Z2861 u64 64),(R (R Z7179 u16 16) u30 30),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z500,Z4294,Z7763,Z500⟩,⟨Z1356,Z5275,Z1356,Z1356⟩,⟨(R u107 Z2277 107),Z6713,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z7299 u16 16),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z772,Z4749,Z772,Z772⟩,⟨(R u93 (R u87 Z1600 87) 93),Z5624,(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u113 Z2506 113),(R Z6851 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3385,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3394,(R Z7383 u16 16),(R u65 Z19 65)⟩,⟨Z808,(R Z4759 u78 78),Z808,Z808⟩,⟨Z1608,(R (R Z5630 u38 38) u102 102),Z1608,Z1608⟩,⟨(R u113 Z2511 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z172,Z3691,Z7479,Z172⟩,⟨Z1017,Z4928,Z1017,Z1017⟩,⟨Z1862,Z5856,Z1862,Z1862⟩,⟨(R u124 Z2669 124),(R (R Z6981 u64 64) u128 128),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z359,Z3998,(R (R Z7642 u64 64) u128 128),Z359⟩,⟨(R u22 Z1212 22),(R Z5082 u78 78),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R Z2101 u102 102),Z6334,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2869,(R Z7186 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4440 u38 38) u102 102),(R Z7771 u30 30),(R Z508 u78 78)⟩,⟨(R u27 Z1362 27),Z5281,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u45 Z2301 45),Z6719,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R (R Z7306 u16 16) u64 64) u128 128),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3463,Z7405,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4791 u38 38) u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1656,Z5757,Z1656,Z1656⟩,⟨(R u49 Z2527 49),Z6913,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z190,Z3762,Z7527,Z190⟩,⟨Z1034,Z4981,Z1034,Z1034⟩,⟨Z1890,Z6014,Z1890,Z1890⟩,⟨(R u113 Z2720 113),(R Z7004 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z384,Z4102,(R (R Z7672 u64 64) u128 128),Z384⟩,⟨(R u87 Z1237 87),(R Z5156 u78 78),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2202,Z6436,Z2202,Z2202⟩,⟨(R u113 Z2921 113),(R (R Z7226 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z586 u16 16),Z4570,(R Z7791 u30 30),(R Z586 u16 16)⟩,⟨(R u27 Z1421 27),Z5306,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u109 Z2322 109),(R Z6765 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7325 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3547,(R Z7425 u30 30),(R u65 Z69 65)⟩,⟨(R Z931 u86 86),Z4862,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5778,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2574,Z6932,Z2574,Z2574⟩⟩,⟨⟨Z247,Z3826,Z7568,Z247⟩,⟨(R u22 Z1105 22),Z5024,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2044,(R Z6108 u16 16),Z2044,Z2044⟩,⟨Z2801,(R Z7054 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z400,(R Z4162 u78 78),Z7695,Z400⟩,⟨Z1316,(R Z5183 u78 78),Z1316,Z1316⟩,⟨(R u107 Z2229 107),(R (R Z6532 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 Z2976 124),(R Z7248 u30 30),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z613,(R (R Z4644 u38 38) u102 102),(R (R Z7841 u64 64) u128 128),Z613⟩,⟨(R u93 Z1493 93),Z5380,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2361 109),Z6786,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3210 u128 128),(R Z7343 u16 16),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3632,(R (R Z7452 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z995,Z4899,Z995,Z995⟩,⟨Z1784,(R (R Z5819 u38 38) u102 102),Z1784,Z1784⟩,⟨Z2647,Z6959,Z2647,Z2647⟩⟩,⟨⟨Z330,Z3876,(R Z7602 u30 30),Z330⟩,⟨(R u87 Z1185 87),Z5052,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z2072 u38 38),(R Z6248 u16 16),(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨Z2840,(R Z7137 u30 30),Z2840,Z2840⟩⟩,⟨⟨Z471,Z4236,(R Z7737 u30 30),Z471⟩,⟨Z1345,Z5240,Z1345,Z1345⟩,⟨(R u43 Z2247 43),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7284,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z693 u16 16),Z4730,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1518 93),Z5417,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨Z2476,Z6825,Z2476,Z2476⟩,⟨Z3328,(R Z7360 u16 16),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,(R Z7390 u16 16),(R u65 Z23 65)⟩,⟨Z812,(R Z4764 u78 78),Z812,Z812⟩,⟨(R u87 Z1618 87),Z5637,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2515 113),(R Z6885 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z178,Z3713,(R (R Z7487 u64 64) u128 128),Z178⟩,⟨Z1021,Z4933,Z1021,Z1021⟩,⟨Z1875,Z5871,Z1875,Z1875⟩,⟨(R u124 Z2674 124),(R (R Z6991 u64 64) u128 128),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z366,Z4030,Z7647,Z366⟩,⟨(R u22 Z1216 22),(R Z5117 u78 78),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6346 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2876,Z7191,Z2876,Z2876⟩⟩,⟨⟨Z512,Z4461,(R Z7777 u30 30),Z512⟩,⟨(R u27 Z1369 27),(R (R Z5287 u38 38) u102 102),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u45 Z2309 45),Z6724,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3119 45),(R Z7310 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3488,Z7411,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4798,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1663,(R (R Z5762 u38 38) u102 102),Z1663,Z1663⟩,⟨(R u49 Z2531 49),(R Z6918 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3767,(R Z7533 u30 30),(R u1 Z195 1)⟩,⟨Z1038,Z4986,Z1038,Z1038⟩,⟨(R Z1939 u102 102),(R Z6040 u16 16),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u22 Z2743 22),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨Z388,Z4118,Z7676,Z388⟩,⟨Z1247,(R Z5160 u78 78),Z1247,Z1247⟩,⟨Z2206,Z6456,Z2206,Z2206⟩,⟨Z2942,Z7230,Z2942,Z2942⟩⟩,⟨⟨(R Z591 u16 16),Z4582,(R (R (R Z7796 u30 30) u64 64) u128 128),(R Z591 u16 16)⟩,⟨Z1430,Z5342,Z1430,Z1430⟩,⟨(R u109 Z2326 109),(R Z6769 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3189,(R Z7330 u16 16),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3561,(R (R Z7433 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z936,Z4867,Z936,Z936⟩,⟨(R Z1753 u38 38),Z5784,(R Z1753 u38 38),(R Z1753 u38 38)⟩,⟨(R u49 Z2587 49),Z6936,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3842,(R (R Z7577 u64 64) u128 128),(R (R Z294 u78 78) u86 86)⟩,⟨(R u22 Z1114 22),(R (R Z5029 u38 38) u102 102),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2049,(R Z6134 u30 30),Z2049,Z2049⟩,⟨(R u87 Z2817 87),(R Z7062 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z404,(R Z4172 u78 78),(R (R Z7711 u64 64) u128 128),Z404⟩,⟨Z1323,(R Z5189 u78 78),Z1323,Z1323⟩,⟨(R u107 Z2234 107),Z6550,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z2984 124),(R Z7259 u30 30),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z617,Z4680,(R (R Z7847 u64 64) u128 128),Z617⟩,⟨(R u93 Z1499 93),(R (R Z5391 u38 38) u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6794,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3235 u64 64),(R Z7347 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3639,(R Z7456 u30 30),Z141⟩,⟨Z999,(R Z4905 u78 78),Z999,Z999⟩,⟨(R u107 Z1818 107),(R (R Z5826 u38 38) u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2652 u60 60),Z6963,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z335,Z3882,(R (R Z7617 u64 64) u128 128),Z335⟩,⟨(R u87 Z1189 87),(R Z5063 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2083,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2083,Z2083⟩,⟨Z2846,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z478,Z4250,Z7744,Z478⟩,⟨Z1349,Z5246,Z1349,Z1349⟩,⟨(R u107 Z2270 107),(R (R Z6628 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3042 107),(R (R Z7292 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z724,Z4735,Z724,Z724⟩,⟨Z1558,Z5611,Z1558,Z1558⟩,⟨(R Z2484 u128 128),(R (R Z6838 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3353,(R (R Z7364 u16 16) u30 30),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3439,(R (R (R Z7394 u16 16) u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z822,Z4774,Z822,Z822⟩,⟨(R (R Z1647 u30 30) u64 64),Z5646,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2519 113),Z6895,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z182,Z3721,(R (R Z7500 u64 64) u128 128),Z182⟩,⟨Z1026,Z4942,Z1026,Z1026⟩,⟨Z1880,Z5972,Z1880,Z1880⟩,⟨(R u49 Z2693 49),Z6996,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z375 u16 16),Z4044,(R (R Z7651 u64 64) u128 128),(R Z375 u16 16)⟩,⟨Z1220,(R Z5126 u78 78),Z1220,Z1220⟩,⟨Z2176,Z6362,Z2176,Z2176⟩,⟨Z2885,Z7198,Z2885,Z2885⟩⟩,⟨⟨(R u107 Z542 107),Z4468,(R Z7782 u30 30),(R u107 Z542 107)⟩,⟨(R u27 Z1384 27),Z5293,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u109 Z2313 109),Z6736,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7316 u16 16),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3500,Z7415,(R u1 Z44 1)⟩,⟨Z883,Z4831,Z883,Z883⟩,⟨(R Z1673 u128 128),(R (R Z5767 u38 38) u102 102),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2551 113),(R Z6922 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3794,(R Z7537 u30 30),(R u65 Z225 65)⟩,⟨(R (R Z1068 u23 23) u29 29),Z5012,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2017,Z6058,Z2017,Z2017⟩,⟨(R Z2781 u102 102),Z7023,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z392,(R Z4126 u78 78),(R (R Z7681 u64 64) u128 128),Z392⟩,⟨(R u93 Z1286 93),(R (R (R Z5167 u38 38) u78 78) u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u43 Z2221 43),Z6494,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2964,Z7236,Z2964,Z2964⟩⟩,⟨⟨Z596,Z4602,(R (R Z7816 u64 64) u128 128),Z596⟩,⟨Z1453,Z5350,Z1453,Z1453⟩,⟨(R u45 Z2330 45),(R Z6775 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3202,(R (R Z7334 u16 16) u30 30),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3578,Z7442,(R u1 Z102 1)⟩,⟨(R u87 Z981 87),(R (R Z4878 u38 38) u102 102),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1771,(R (R Z5791 u38 38) u102 102),Z1771,Z1771⟩,⟨(R u113 Z2603 113),Z6940,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z3849,Z7590,(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨(R u87 Z1177 87),(R (R Z5034 u38 38) u102 102),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2057,Z6178,Z2057,Z2057⟩,⟨Z2821,(R Z7073 u30 30),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z434 65),(R Z4184 u78 78),Z7724,(R u65 Z434 65)⟩,⟨Z1335,Z5201,Z1335,Z1335⟩,⟨(R u107 Z2238 107),(R (R Z6568 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z2988 124),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u45 Z627 45),Z4702,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u93 Z1507 93),(R (R Z5396 u38 38) u102 102),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6807,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3260 u128 128),(R Z7351 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z160,Z3654,(R (R (R Z7460 u30 30) u64 64) u128 128),Z160⟩,⟨Z1003,(R (R (R Z4913 u38 38) u78 78) u102 102),Z1003,Z1003⟩,⟨Z1833,(R (R Z5831 u38 38) u102 102),Z1833,Z1833⟩,⟨Z2660,Z6969,Z2660,Z2660⟩⟩,⟨⟨(R u87 Z343 87),Z3886,(R (R Z7629 u64 64) u128 128),(R u87 Z343 87)⟩,⟨(R u87 Z1193 87),(R Z5068 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2093,Z6306,Z2093,Z2093⟩,⟨Z2853,(R Z7176 u16 16),Z2853,Z2853⟩⟩,⟨⟨Z489,Z4276,(R (R Z7758 u64 64) u128 128),Z489⟩,⟨Z1353,Z5271,Z1353,Z1353⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z6700 u64 64) u128 128),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z3093 124),(R Z7296 u16 16),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z749 u16 16),Z4744,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u27 Z1579 27),Z5616,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u49 Z2491 49),(R Z6848 u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3375,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3456,Z7399,(R u65 Z31 65)⟩,⟨(R Z826 u78 78),Z4782,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5753 u38 38) u102 102),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2523 49),Z6905,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z186,Z3758,Z7507,Z186⟩,⟨Z1030,Z4947,Z1030,Z1030⟩,⟨Z1886,Z5990,Z1886,Z1886⟩,⟨(R u113 Z2713 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z380,Z4070,(R Z7655 u30 30),Z380⟩,⟨(R u87 Z1233 87),(R Z5151 u78 78),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2195,(R (R Z6398 u64 64) u128 128),Z2195,Z2195⟩,⟨(R Z2890 u128 128),Z7217,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4560 u38 38) u102 102),(R Z7787 u30 30),(R u107 Z556 107)⟩,⟨(R u27 Z1415 27),Z5298,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u109 Z2317 109),(R Z6755 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7320 u16 16),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3519,Z7421,(R u65 Z65 65)⟩,⟨Z924,Z4837,Z924,Z924⟩,⟨(R Z1677 u128 128),Z5773,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u113 Z2555 113),(R Z6927 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3818,(R (R Z7556 u64 64) u128 128),(R u65 Z232 65)⟩,⟨(R u22 Z1098 22),Z5016,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2028,Z6088,Z2028,Z2028⟩,⟨(R (R Z2785 u86 86) u102 102),(R (R Z7036 u64 64) u128 128),(R (R Z2785 u86 86) u102 102),(R (R Z2785 u86 86) u102 102)⟩⟩,⟨⟨Z396,(R Z4154 u78 78),(R (R Z7687 u64 64) u128 128),Z396⟩,⟨Z1309,(R Z5173 u78 78),Z1309,Z1309⟩,⟨(R u43 Z2225 43),Z6514,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2971,Z7242,Z2971,Z2971⟩⟩,⟨⟨Z605,(R (R Z4628 u38 38) u102 102),Z7834,Z605⟩,⟨(R u124 Z1457 124),Z5375,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2336 45),Z6780,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3206 u128 128),(R Z7339 u16 16),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,Z7447,(R u65 Z117 65)⟩,⟨Z991,Z4887,Z991,Z991⟩,⟨(R Z1779 u102 102),Z5802,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2616 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3868,(R Z7598 u30 30),(R Z323 u23 23)⟩,⟨(R u87 Z1181 87),Z5042,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2067,Z6220,Z2067,Z2067⟩,⟨(R u87 Z2829 87),(R Z7098 u30 30),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z455,Z4204,(R (R Z7732 u64 64) u128 128),Z455⟩,⟨Z1341,Z5207,Z1341,Z1341⟩,⟨Z2242,(R Z6582 u30 30),Z2242,Z2242⟩,⟨Z2992,Z7274,Z2992,Z2992⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4714,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1514 93),Z5410,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R Z2457 u16 16),Z6818,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3317,(R Z7355 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z164,Z3682,(R (R Z7473 u64 64) u128 128),Z164⟩,⟨Z1007,(R Z4920 u78 78),Z1007,Z1007⟩,⟨Z1849,Z5845,Z1849,Z1849⟩,⟨(R u124 Z2665 124),(R Z6973 u30 30),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z353,(R Z3980 u78 78),Z7638,Z353⟩,⟨(R u87 Z1198 87),(R Z5075 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R Z2097 u102 102),(R Z6316 u30 30),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R Z2864 u64 64),(R Z7180 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z501,Z4306,Z7764,Z501⟩,⟨Z1357,Z5276,Z1357,Z1357⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6714,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z7300 u16 16),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z773,Z4750,Z773,Z773⟩,⟨(R u93 Z1601 93),(R (R Z5625 u38 38) u102 102),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2507 113),(R Z6852 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3388,(R Z7378 u16 16),Z3388,Z3388⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37252 ok37252)
