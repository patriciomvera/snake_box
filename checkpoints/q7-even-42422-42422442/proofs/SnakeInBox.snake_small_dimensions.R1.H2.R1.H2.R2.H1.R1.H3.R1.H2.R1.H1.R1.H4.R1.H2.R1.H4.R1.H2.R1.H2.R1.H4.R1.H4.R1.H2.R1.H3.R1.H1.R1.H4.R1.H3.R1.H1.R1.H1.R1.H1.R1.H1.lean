import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s30296 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 1044936275599523896) (lf 57349)) (node (lf 57728185999397) (lf 1135030264486920288) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262142083443769540) (lf 7822257256844736544822) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047274567) (lf 90163174998028) (lf 7047274567) (lf 7047274567))) (node (node (lf 84122371432581) (lf 3277117) (lf 8781713142954398154832) (lf 84122371432581)) (node (lf 16308953267) (lf 1008916277358231624) (lf 16308953267) (lf 16308953267)) (node (lf 132505178595533) (lf 9150539929242110165056) (lf 132505178595533) (lf 132505178595533)) (node (lf 68726792478797) (lf 1098956382188994574) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 2080579607) (lf 3309941) (lf 2080579607) (lf 2080579607)) (node (lf 136901614297257) (lf 9150593950447406153752) (lf 136901614297257) (lf 136901614297257)) (node (lf 8120901717) (lf 1044957718224109576) (lf 8120901717) (lf 8120901717)) (node (lf 141303419314385) (lf 1071986464424575084) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10805829785) (lf 112163273670732) (lf 10805829785) (lf 10805829785)) (node (lf 141300197695649) (lf 8264979106917989695528) (lf 141300197695649) (lf 141300197695649)) (node (lf 1826975) (lf 1153011673687425032) (lf 1826975) (lf 1826975)) (node (lf 141303956054201) (lf 8707718977986822127654) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1335443) (lf 3277077) (lf 1153049060304551992) (lf 1335443)) (node (lf 828755251310133384) (lf 756691608480841758) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1679437) (lf 8265060179407863906358) (lf 1679437) (lf 1679437)) (node (lf 66528037642313) (lf 127550328537100) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1006739467) (lf 3424585) (lf 1006739467) (lf 1006739467)) (node (lf 1499191) (lf 16644178040) (lf 1499191) (lf 1499191)) (node (lf 132505178546321) (lf 8265096218100487585864) (lf 132505178546321) (lf 132505178546321)) (node (lf 139104396091565) (lf 1153035863346249742) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 31337759285257) (lf 136352529055779) (lf 31337759285257) (lf 31337759285257)) (node (lf 67624059232307) (lf 6863008537417445982238) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564270233) (lf 140752455139384) (lf 14564270233) (lf 14564270233)) (node (lf 68727329415253) (lf 936838887815643172) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 352291) (lf 1135009369000722467) (lf 352291) (lf 352291)) (node (lf 117111747322053) (lf 9150512894450206359592) (lf 117111747322053) (lf 117111747322053)) (node (lf 9445746397715736690848) (lf 1044909887320358920) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 16846315707) (lf 1153029268155433002) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13221798021) (lf 3309861) (lf 1071971067906097212) (lf 13221798021)) (node (lf 130303739125925) (lf 927833891879370792) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323589) (lf 8265042167208377647162) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905372803301) (lf 17180360716) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1215988393071165446) (lf 3375457) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 135802505339063) (lf 92369177608216) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327135043605) (lf 116562057658446) (lf 64327135043605) (lf 64327135043605)) (node (lf 1648379043718709326) (lf 747687708834709540) (lf 1648379043718709326) (lf 1648379043718709326))) (node (node (lf 7969822190145161576584) (lf 1335440) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 68723839311931) (lf 7527172388865490616350) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056413) (lf 639585914816921608) (lf 2056413) (lf 2056413)) (node (lf 16980582645) (lf 140748494700580) (lf 16980582645) (lf 16980582645))) (node (node (lf 15369347237) (lf 12886237248) (lf 15369347237) (lf 15369347237)) (node (lf 15503794375) (lf 1135007173199233078) (lf 15503794375) (lf 15503794375)) (node (lf 1892547) (lf 1044909887320457224) (lf 1892547) (lf 1892547)) (node (lf 1139548161054703836) (lf 17180360752) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 7305658333200028598407) (lf 3162419) (lf 9003056047545201262654) (lf 7305658333200028598407)) (node (lf 130854635782310) (lf 1008906381753581622) (lf 130854635782310) (lf 130854635782310)) (node (lf 8781650092566125297806) (lf 138550948364346) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1925227) (lf 936826793187508238) (lf 1925227) (lf 1925227))) (node (node (lf 114909770817673) (lf 3244397) (lf 114909770817673) (lf 114909770817673)) (node (lf 66524816023607) (lf 8265006119719660945432) (lf 66524816023607) (lf 66524816023607)) (node (lf 103367511432038938879508502) (lf 138554572243056) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 62129856716849) (lf 1098979474886524984) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14765260954) (lf 918841536971112478) (lf 14765260954) (lf 14765260954)) (node (lf 105015911309471) (lf 9298275992726942973982) (lf 105015911309471) (lf 105015911309471)) (node (lf 8389369933) (lf 9002650693891923230728) (lf 8389369933) (lf 8389369933)) (node (lf 1117028513516142774) (lf 1044926379994775590) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 8486322021408760414342) (lf 954875284275494988) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135164195684672269221896) (lf 13691617356) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315693605) (lf 1153049057083326472) (lf 7315693605) (lf 7315693605)) (node (lf 1157561459784024256) (lf 1071984262045827120) (lf 1157561459784024256) (lf 1157561459784024256))))) (node (node (node (node (lf 155659) (lf 3178765) (lf 7231979461982978293816) (lf 155659)) (node (lf 57727649128457) (lf 1135039055815114787) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443769480) (lf 102266795671606) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577798375) (lf 936838887815544844) (lf 16577798375) (lf 16577798375))) (node (node (lf 110511187370117) (lf 3375425) (lf 8781713156148537688168) (lf 110511187370117)) (node (lf 133603213631667) (lf 1008918476381487180) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912858284177) (lf 9298167925027583557696) (lf 114912858284177) (lf 114912858284177)) (node (lf 13429788193594314408012) (lf 7231952417295469838350) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 3691241495) (lf 3408249) (lf 3691241495) (lf 3691241495)) (node (lf 12416524441) (lf 9298275989428408090648) (lf 12416524441) (lf 12416524441)) (node (lf 6510288921) (lf 1004393987374891044) (lf 6510288921) (lf 6510288921)) (node (lf 1153054011731804368) (lf 6789149506826970382372) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 88521357598865) (lf 1409091) (lf 88521357598865) (lf 88521357598865)) (node (lf 1597507) (lf 8855301938875533361192) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348696) (lf 7674593206973476683784) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445854497302812229816) (lf 8560226090190170095654) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 872488965) (lf 3490073) (lf 882809985133166652) (lf 872488965)) (node (lf 1044936279962452104) (lf 918821195066474526) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 44535388872717) (lf 116560447045686) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205487820872) (lf 101159096745996) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 11476885643) (lf 3391821) (lf 11476885643) (lf 11476885643)) (node (lf 34638441930775) (lf 7084261376612771282968) (lf 34638441930775) (lf 34638441930775)) (node (lf 8855446076609906966672) (lf 136352864600136) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 130307497500845) (lf 90163174998036) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10330573028832560988168) (lf 107212988088350) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 34638576050203) (lf 100066161770526) (lf 34638576050203) (lf 34638576050203)) (node (lf 761931) (lf 129749620613180) (lf 761931) (lf 761931)) (node (lf 13724936103172250681444) (lf 140748494602276) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1400995) (lf 12482797626) (lf 1400995) (lf 1400995)) (node (lf 117111747289221) (lf 116559507521576) (lf 117111747289221) (lf 117111747289221)) (node (lf 827427) (lf 828737102253850632) (lf 827427) (lf 827427)) (node (lf 68727732084797) (lf 936846584397054000) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 2617319431) (lf 3227943) (lf 140753058463804) (lf 2617319431)) (node (lf 15839109284) (lf 11275468840) (lf 15839109284) (lf 15839109284)) (node (lf 1062963875027697860) (lf 8855364999165921312826) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 136904835899561) (lf 1071961172301299724) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9731956871) (lf 3490145) (lf 9731956871) (lf 9731956871)) (node (lf 100617327796375) (lf 6863008534118911098904) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002018649834406084) (lf 138552290541646) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192058063) (lf 1071946882005975076) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2080595979) (lf 900827138058944536) (lf 2080595979) (lf 2080595979)) (node (lf 173731159212093) (lf 9298077834343338311710) (lf 173731159212093) (lf 173731159212093)) (node (lf 1728715) (lf 74770817318920) (lf 1728715) (lf 1728715)) (node (lf 16980549861) (lf 1153025969217847332) (lf 16980549861) (lf 16980549861))) (node (node (lf 10847144912192706764834) (lf 927851487487967304) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 15503777927) (lf 12886310976) (lf 15503777927) (lf 15503777927)) (node (lf 1925283) (lf 140746615652360) (lf 1925283) (lf 1925283)) (node (lf 141304224751809) (lf 1071961172301299760) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 9740061028098481635332) (lf 3309875) (lf 1153055657777070142) (lf 9740061028098481635332)) (node (lf 62126769446953) (lf 900822189719748666) (lf 62126769446953) (lf 62126769446953)) (node (lf 44535523156041) (lf 8855337980866691924032) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449960491) (lf 738668407435853838) (lf 7449960491) (lf 7449960491))) (node (node (lf 114359947894920) (lf 3162479) (lf 114359947894920) (lf 114359947894920)) (node (lf 35737953443865) (lf 105563317338136) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777815) (lf 1004393985495842824) (lf 1777815) (lf 1777815)) (node (lf 62129454063665) (lf 134151156957244) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1802400) (lf 1134996726899245086) (lf 1802400) (lf 1802400)) (node (lf 1581121) (lf 864785697729937448) (lf 1581121) (lf 1581121)) (node (lf 1843421) (lf 140746615324680) (lf 1843421) (lf 1843421)) (node (lf 13872496543863466164280) (lf 7674674288259443916838) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 22542605918217) (lf 1135019269370642508) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147973) (lf 1080987067414872160) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709733) (lf 747675606019325964) (lf 15906709733) (lf 15906709733)) (node (lf 3195139) (lf 140753461166128) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3293453) (lf 1153025970560024632) (lf 1204357)) (node (lf 128104447402149) (lf 16107724912) (lf 128104447402149) (lf 128104447402149)) (node (lf 5167996939) (lf 8855301946572114755638) (lf 5167996939) (lf 5167996939)) (node (lf 16040911015) (lf 91263491948556) (lf 16040911015) (lf 16040911015))) (node (node (lf 110512261243017) (lf 3547567) (lf 1153052362329145452) (lf 110512261243017)) (node (lf 16443187379) (lf 1080977169931173966) (lf 16443187379) (lf 16443187379)) (node (lf 123709085556937) (lf 136352327729216) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057873101) (lf 140747018305550) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12282175639) (lf 3539321) (lf 12282175639) (lf 12282175639)) (node (lf 9150449853405433495704) (lf 7084306415907579953182) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 15101272277) (lf 1044957720103157796) (lf 15101272277) (lf 15101272277)) (node (lf 16577896691) (lf 7674593222366639472676) (lf 16577896691) (lf 16577896691))) (node (node (lf 15100813465) (lf 12214255651) (lf 15100813465) (lf 15100813465)) (node (lf 1663171) (lf 7527172394363048755240) (lf 1663171) (lf 1663171)) (node (lf 141302345474209) (lf 6789167505832317108232) (lf 141302345474209) (lf 141302345474209)) (node (lf 2056315) (lf 1044928579018031146) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1409392645) (lf 3440927) (lf 140750239547452) (lf 1409392645)) (node (lf 1342130965958639626) (lf 1080950781652107294) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 59928551661581) (lf 131953610063926) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807751488355205487591464) (lf 1062950674377408524) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1207006482449645572) (lf 3473749) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 93696104730989123407855654) (lf 9297870665461944008728) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 679955) (lf 116561923440716) (lf 679955) (lf 679955)) (node (lf 8855504637150434525356) (lf 17180262420) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 101715094462601) (lf 107214598701110) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015911276715) (lf 102265185058846) (lf 105015911276715) (lf 105015911276715)) (node (lf 679963) (lf 17181597756) (lf 679963) (lf 679963)) (node (lf 139104933028083) (lf 8560118002699601379364) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10773348921001831055364) (lf 918841539252813888) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8412634141899923931268) (lf 9298275998224501112872) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 8560117987306438590472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14020088513050675216444) (lf 936849882931986480) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 10134560903) (lf 3195179) (lf 140753461166140) (lf 10134560903)) (node (lf 12819193999) (lf 112161729937484) (lf 12819193999) (lf 12819193999)) (node (lf 1695823) (lf 9298113878533520130106) (lf 1695823) (lf 1695823)) (node (lf 132506789159081) (lf 1044949469739221004) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13892722831) (lf 3309923) (lf 13892722831) (lf 13892722831)) (node (lf 9076653869361651925158) (lf 9297978751853001097240) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364932) (lf 131955623329876) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16040911055) (lf 107762877497392) (lf 16040911055) (lf 16040911055))) (node (node (lf 1269899) (lf 1135014318682636312) (lf 1269899) (lf 1269899)) (node (lf 35738356211743) (lf 113260301500446) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056347) (lf 140746615259144) (lf 2056347) (lf 2056347)) (node (lf 8121147447) (lf 8707800041680603316260) (lf 8121147447) (lf 8121147447))) (node (node (lf 11342766215) (lf 1117002671837872200) (lf 11342766215) (lf 11342766215)) (node (lf 57729796874311) (lf 1080973873275338824) (lf 57729796874311) (lf 57729796874311)) (node (lf 8929278100447367282850) (lf 1153025967338799112) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141303956250849) (lf 1062957271447273520) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 9740205152083657170950) (lf 3506487) (lf 9003056050843736145988) (lf 9740205152083657170950)) (node (lf 1369155863667154984) (lf 900825488254632000) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 62127843434569) (lf 9150503900445091135552) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846266603) (lf 747675606690611214) (lf 16846266603) (lf 16846266603))) (node (node (lf 945853788618670227) (lf 3441009) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11511308765289750265880) (lf 8265060162915189489688) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1826967) (lf 1004403881100640264) (lf 1826967) (lf 1826967)) (node (lf 141303419363565) (lf 140750240350270) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10551960982613777399822) (lf 878304193193394216) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11806208975238779568176) (lf 1135001675372658728) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16980353229) (lf 6125057697579801018376) (lf 16980353229) (lf 16980353229)) (node (lf 141303956300009) (lf 855775192826740774) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 57727649128487) (lf 13826023502) (lf 57727649128487) (lf 57727649128487)) (node (lf 119311039013061) (lf 1135039059036438640) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443613413) (lf 90162369560588) (lf 16443613413) (lf 16443613413)) (node (lf 3260675) (lf 140749434224690) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597575) (lf 3244303) (lf 1153029269094957112) (lf 1597575)) (node (lf 101716168319113) (lf 711652313672171544) (lf 101716168319113) (lf 101716168319113)) (node (lf 13758980235) (lf 7527172402059630149686) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 101158828245004) (lf 1908841) (lf 1908841))) (node (node (lf 7379454317793297612932) (lf 3260741) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 134152768077988) (lf 1117015862554853472) (lf 134152768077988) (lf 134152768077988)) (node (lf 123709085556881) (lf 9150503904843137646664) (lf 123709085556881) (lf 123709085556881)) (node (lf 130307900154029) (lf 8781532962685419290638) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12282224791) (lf 3391869) (lf 12282224791) (lf 12282224791)) (node (lf 34638710399003) (lf 8264898036627138740254) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101272265) (lf 122607894986800) (lf 15101272265) (lf 15101272265)) (node (lf 9224480056519836713138) (lf 828752495148138532) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 123708011454617) (lf 878307492936286266) (lf 123708011454617) (lf 123708011454617)) (node (lf 46734412128261) (lf 8265060171711282511912) (lf 46734412128261) (lf 46734412128261)) (node (lf 9445746397716005191888) (lf 74770817613832) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 8255266875) (lf 1153022671085568042) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 4630683653) (lf 3178789) (lf 1071964470836232252) (lf 4630683653)) (node (lf 129205167038635) (lf 837761899331797032) (lf 129205167038635) (lf 129205167038635)) (node (lf 100344827939109294114947084) (lf 7822284280641524072506) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789404841) (lf 114354578489356) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 147339658502148) (lf 3424599) (lf 147339658502148) (lf 147339658502148)) (node (lf 105015777091763) (lf 7527028270378879615000) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728659) (lf 131955086458956) (lf 1728659) (lf 1728659)) (node (lf 1957999) (lf 140750239547412) (lf 1957999) (lf 1957999))) (node (node (lf 119309428007049) (lf 131954482741360) (lf 119309428007049) (lf 119309428007049)) (node (lf 1126004372998078634) (lf 8265006123018195828766) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 104576584825608356753915930) (lf 140752455336016) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980549875) (lf 882795691481989156) (lf 16980549875) (lf 16980549875))) (node (node (lf 125905692598437) (lf 1080971125838446656) (lf 125905692598437) (lf 125905692598437)) (node (lf 5302198343) (lf 900819992575541302) (lf 5302198343) (lf 5302198343)) (node (lf 1876163) (lf 1153022668803866632) (lf 1876163) (lf 1876163)) (node (lf 141304224719085) (lf 114354578489392) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11208351879) (lf 3178801) (lf 8560226103384309628990) (lf 11208351879)) (node (lf 16040583335) (lf 138550009004156) (lf 16040583335) (lf 16040583335)) (node (lf 100949364644900102929465358) (lf 123157785346106) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8855486620552901755048) (lf 140753326931980) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13892837519) (lf 3309929) (lf 13892837519) (lf 13892837519)) (node (lf 9076653868811560468630) (lf 9297996766251510611992) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 679959) (lf 9298276029010826690656) (lf 679959) (lf 679959)) (node (lf 62129856946257) (lf 17181179952) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12550660251) (lf 756691601501478942) (lf 12550660251) (lf 12550660251)) (node (lf 12953575607) (lf 9150593953745941037086) (lf 12953575607) (lf 12953575607)) (node (lf 6510321741) (lf 6789041405042750504968) (lf 6510321741) (lf 6510321741)) (node (lf 16712130791) (lf 1153049058962374692) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282290311) (lf 13422362691) (lf 12282290311) (lf 12282290311)) (node (lf 57729259970569) (lf 927853684967718988) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258181) (lf 8707800026287440527368) (lf 7047258181) (lf 7047258181)) (node (lf 1157563659344281824) (lf 1071971067906097200) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 110510650499207) (lf 3506491) (lf 1153055658179723332) (lf 110510650499207)) (node (lf 11289920813158002606098) (lf 1116998270368809024) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 62128917192781) (lf 8265069192104676802624) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943787) (lf 828740400520232974) (lf 16040943787) (lf 16040943787))) (node (node (lf 10182981044251920580612) (lf 3178869) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16711622839) (lf 8265096191712208519192) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002143725928598) (lf 950373879711924232) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 141303419363537) (lf 140750643003460) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 8191075032088930599054) (lf 1135014319756378152) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1441187618913452080) (lf 8264961092519480180776) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 778319) (lf 7231862342004387381256) (lf 778319) (lf 778319)) (node (lf 141303956283577) (lf 1062940778772791334) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 31339370061861) (lf 1135023667417153620) (lf 31339370061861) (lf 31339370061861)) (node (lf 119310502109321) (lf 7084387493895012302902) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443547813) (lf 90170691190796) (lf 16443547813) (lf 16443547813)) (node (lf 3350935) (lf 1153055656971763762) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3227913) (lf 1062950674377441336) (lf 90117)) (node (lf 57727112224777) (lf 15033720928) (lf 57727112224777) (lf 57727112224777)) (node (lf 7969930299079227113608) (lf 8264979114614571089974) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047274535) (lf 90163980304396) (lf 7047274535) (lf 7047274535))) (node (node (lf 92918464454789) (lf 3309885) (lf 1153051260938453072) (lf 92918464454789)) (node (lf 12550824083) (lf 1080973871396290632) (lf 12550824083) (lf 12550824083)) (node (lf 114912858316945) (lf 9298113881832055013440) (lf 114912858316945) (lf 114912858316945)) (node (lf 68727060930637) (lf 140747018207246) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3691192343) (lf 3342709) (lf 3691192343) (lf 3691192343)) (node (lf 136901614297241) (lf 9298167903037351002136) (lf 136901614297241) (lf 136901614297241)) (node (lf 5973385241) (lf 17181597708) (lf 5973385241) (lf 5973385241)) (node (lf 1153054011731837160) (lf 140753327358060) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10805829777) (lf 131952938975299) (lf 10805829777) (lf 10805829777)) (node (lf 106115624272032) (lf 9297996775047603634216) (lf 106115624272032) (lf 106115624272032)) (node (lf 1843297) (lf 747672308155727880) (lf 1843297) (lf 1843297)) (node (lf 136904835801273) (lf 9002866883166711824422) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1597587) (lf 3293461) (lf 1153051259327840312) (lf 1597587)) (node (lf 1044936279962468516) (lf 819742003264143390) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59928551710789) (lf 112162400469046) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528037642281) (lf 129749620228108) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2885787659) (lf 3457353) (lf 2885787659) (lf 2885787659)) (node (lf 34638441930803) (lf 16912613500) (lf 34638441930803) (lf 34638441930803)) (node (lf 132506252353681) (lf 116561655005256) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057627309) (lf 8781695092272004923406) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10330428896601853558792) (lf 138551552344099) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33539064422427) (lf 7084369466302363254814) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711884953) (lf 116011630624828) (lf 16711884953) (lf 16711884953)) (node (lf 68727597867109) (lf 1044925280483147812) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 417827) (lf 1135009369000796218) (lf 417827) (lf 417827)) (node (lf 125907840344261) (lf 9298086847040151207976) (lf 125907840344261) (lf 125907840344261)) (node (lf 843877) (lf 1071931485487235080) (lf 843877) (lf 843877)) (node (lf 16846250171) (lf 1153035865225297962) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 107763146489989) (lf 3326245) (lf 140751447654460) (lf 107763146489989)) (node (lf 11611226276) (lf 1008898685172187176) (lf 11611226276) (lf 11611226276)) (node (lf 130306960662733) (lf 109963645616186) (lf 130306960662733) (lf 130306960662733)) (node (lf 132506789388489) (lf 882809985133166604) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1216014781350232070) (lf 3408225) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 101717107859607) (lf 819749700382408728) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632900) (lf 9150593980134220103758) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1648379043718676558) (lf 90170691289124) (lf 1648379043718676558) (lf 1648379043718676558))) (node (node (lf 972878685320454280) (lf 1179715) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 173727132655674) (lf 109961766567966) (lf 173727132655674) (lf 173727132655674)) (node (lf 1810587) (lf 738665108095467528) (lf 1810587) (lf 1810587)) (node (lf 16712114405) (lf 7231979450987862016036) (lf 16712114405) (lf 16712114405))) (node (node (lf 8412490009117514285188) (lf 12885450816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512007) (lf 12215222326) (lf 13490512007) (lf 13490512007)) (node (lf 1892515) (lf 1062924286098374664) (lf 1892515) (lf 1892515)) (node (lf 1153060609204256988) (lf 882809985133166640) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1122313) (lf 3195187) (lf 1153049060707205182) (lf 1122313)) (node (lf 130853293572238) (lf 1135007171320184886) (lf 130853293572238) (lf 130853293572238)) (node (lf 8781650092566125265038) (lf 7527172407557188288576) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449976939) (lf 738678309348737038) (lf 7449976939) (lf 7449976939))) (node (node (lf 87970662170760) (lf 3260781) (lf 87970662170760) (lf 87970662170760)) (node (lf 31339772715033) (lf 8855301930079440338968) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777875) (lf 138555109113976) (lf 1777875) (lf 1777875)) (node (lf 62129722695761) (lf 140749837697080) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14765260954) (lf 954870333990141982) (lf 14765260954) (lf 14765260954)) (node (lf 12819325087) (lf 136350046027806) (lf 12819325087) (lf 12819325087)) (node (lf 15101305045) (lf 1152999579059339272) (lf 15101305045) (lf 15101305045)) (node (lf 2039929) (lf 140748628820006) (lf 2039929) (lf 2039929))) (node (node (lf 1384489) (lf 1008918479804039244) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485877768) (lf 1008919577772163150) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564549) (lf 1153051256106614792) (lf 7852564549) (lf 7852564549)) (node (lf 9482761497348356702400) (lf 140753058463792) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195149) (lf 7674701319752812838968) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 1135039055815114819) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443753096) (lf 7379562420672666271798) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257863) (lf 1044925280483049484) (lf 15638257863) (lf 15638257863))) (node (node (lf 92919001391241) (lf 3440961) (lf 1153051262549065832) (lf 92919001391241)) (node (lf 133602945163411) (lf 1080976070419546188) (lf 133602945163411) (lf 133602945163411)) (node (lf 132506252353743) (lf 123158187999296) (lf 132506252353743) (lf 132506252353743)) (node (lf 13429788191944845590604) (lf 1153022669206519822) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10268893331) (lf 3424633) (lf 10268893331) (lf 10268893331)) (node (lf 16711622825) (lf 136349643374616) (lf 16711622825) (lf 16711622825)) (node (lf 8120901705) (lf 122606552743972) (lf 8120901705) (lf 8120901705)) (node (lf 1153054011597586640) (lf 747687702123823140) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 123705863954585) (lf 1597612) (lf 123705863954585) (lf 123705863954585)) (node (lf 565315) (lf 9150449844055423057960) (lf 565315) (lf 565315)) (node (lf 1585320401457348688) (lf 8560036922513145774088) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9187586568371679461560) (lf 1153035864956862502) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1409359877) (lf 3522841) (lf 936853181466918972) (lf 1409359877)) (node (lf 1400875) (lf 927828394321231902) (lf 1400875) (lf 1400875)) (node (lf 51132727140365) (lf 9150593966940080570422) (lf 51132727140365) (lf 51132727140365)) (node (lf 108807751488355205487820840) (lf 855785088431357964) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13624500363) (lf 3359055) (lf 13624500363) (lf 13624500363)) (node (lf 65425170178103) (lf 7526983234382605828120) (lf 65425170178103) (lf 65425170178103)) (node (lf 8855446076609906933904) (lf 138551887888456) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 139104127393965) (lf 882795691481792532) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10330573028832560971784) (lf 107213659177000) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 94905178124558541550665754) (lf 7527109338470707314718) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1007709) (lf 129757338239036) (lf 1007709) (lf 1007709)) (node (lf 13724918087124272316500) (lf 828752495416639524) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1466531) (lf 13087752250) (lf 1466531) (lf 1466531)) (node (lf 125907840311429) (lf 9150593959243499175976) (lf 125907840311429) (lf 125907840311429)) (node (lf 876647) (lf 7010591485112017682440) (lf 876647) (lf 876647)) (node (lf 68727329366077) (lf 140749434142768) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2617368583) (lf 3309863) (lf 1071986461069115452) (lf 2617368583)) (node (lf 12819194023) (lf 100067102031926) (lf 12819194023) (lf 12819194023)) (node (lf 1062970472298815690) (lf 113262180548666) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 128108474212521) (lf 140750239547404) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 113809185431687) (lf 3514795) (lf 113809185431687) (lf 113809185431687)) (node (lf 105015642742935) (lf 7084369463003828371480) (lf 105015642742935) (lf 105015642742935)) (node (lf 990910679573217476) (lf 9150593983432754987092) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16175194343) (lf 91270203015206) (lf 16175194343) (lf 16175194343))) (node (node (lf 3959676955) (lf 918841536568459288) (lf 3959676955) (lf 3959676955)) (node (lf 1564735) (lf 112160789856286) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 882780298318807048) (lf 1728667) (lf 1728667)) (node (lf 16980549845) (lf 7674728330355460833316) (lf 16980549845) (lf 16980549845))) (node (node (lf 10847144904496058220550) (lf 954873085252239432) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486430125394151096454) (lf 918844286689706056) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990851) (lf 7674701293364533772296) (lf 1990851) (lf 1990851)) (node (lf 141304224686305) (lf 140750239547440) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 9740205143286557491204) (lf 3359031) (lf 8560226106682844512324) (lf 9740205143286557491204)) (node (lf 167130062790696) (lf 918836588229263418) (lf 167130062790696) (lf 167130062790696)) (node (lf 53331750412365) (lf 9298059838636526469184) (lf 53331750412365) (lf 53331750412365)) (node (lf 8255266859) (lf 7231862345302922264590) (lf 8255266859) (lf 8255266859))) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (node (lf 66524816023593) (lf 7527172385566955733016) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728711) (lf 122604673695752) (lf 1728711) (lf 1728711)) (node (lf 13577312605488510992464) (lf 17181179964) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1302559) (lf 1135014319085289502) (lf 1302559) (lf 1302559)) (node (lf 35738356260913) (lf 954857690277511208) (lf 35738356260913) (lf 35738356260913)) (node (lf 14832804045) (lf 87970057420808) (lf 14832804045) (lf 14832804045)) (node (lf 13872496543863466033208) (lf 8560118003799113007142) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 57727112241189) (lf 13690830915) (lf 57727112241189) (lf 57727112241189)) (node (lf 110514274869385) (lf 1135030262943416416) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443580645) (lf 78068546912268) (lf 16443580645) (lf 16443580645)) (node (lf 3219847) (lf 140753863868464) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 3326221) (lf 7674728341350577111096) (lf 1597573)) (node (lf 101716168335497) (lf 1135043458626453624) (lf 101716168335497) (lf 101716168335497)) (node (lf 5302214667) (lf 9150449851752004452406) (lf 5302214667) (lf 5302214667)) (node (lf 16577781927) (lf 855775192826560524) (lf 16577781927) (lf 16577781927))) (node (node (lf 6198790635083801870468) (lf 3178821) (lf 1153055660864077932) (lf 6198790635083801870468)) (node (lf 16443138213) (lf 13825605710) (lf 16443138213) (lf 16443138213)) (node (lf 132505178579145) (lf 138551351017536) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057873069) (lf 8560145012202737745934) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671546515) (lf 3187075) (lf 10671546515) (lf 10671546515)) (node (lf 1531963) (lf 7527028273677414498334) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 122606686961702) (lf 14564368585) (lf 14564368585)) (node (lf 16443662515) (lf 8560036937906308562980) (lf 16443662515) (lf 16443662515))) (node (node (lf 12953329809) (lf 12214362166) (lf 12953329809) (lf 12953329809)) (node (lf 1613893) (lf 8855337967672552390696) (lf 1613893) (lf 1613893)) (node (lf 123709622460577) (lf 765686707470549000) (lf 123709622460577) (lf 123709622460577)) (node (lf 8389615731) (lf 140748897255466) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 2483134469) (lf 3473695) (lf 936856480001851452) (lf 2483134469)) (node (lf 12550774955) (lf 1134993977180651550) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939109294114947140) (lf 136351656640566) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751488355205353373736) (lf 140749836845068) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1207006482449645572) (lf 3490133) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 93696104730989123407855638) (lf 86871619387416) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1745107) (lf 9150593979034708475980) (lf 1745107) (lf 1745107)) (node (lf 9298240007368015970476) (lf 140749836845076) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 101715631349897) (lf 109964250185800) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015911211163) (lf 7527136360068471586846) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007691) (lf 17180647484) (lf 1007691) (lf 1007691)) (node (lf 136905641320661) (lf 8781478931584518651940) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1315106069256880132) (lf 954868685058244672) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8412670170696942895236) (lf 136350717116456) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 8707691939896383438856) (lf 1892581) (lf 1892581)) (node (lf 14020088513050138345532) (lf 1044936275599491120) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 11208302727) (lf 3244331) (lf 140753863868476) (lf 11208302727)) (node (lf 16040583339) (lf 113261241565262) (lf 16040583339) (lf 16040583339)) (node (lf 61028331806735) (lf 116560715481146) (lf 61028331806735) (lf 61028331806735)) (node (lf 136904835670185) (lf 1071971067906097164) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10671480971) (lf 3342691) (lf 10671480971) (lf 10671480971)) (node (lf 9076653869361651925142) (lf 100065759117336) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 729159) (lf 9298276022413756923988) (lf 729159) (lf 729159)) (node (lf 1080995317913796814) (lf 127554087092272) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1532059) (lf 10200834072) (lf 1532059) (lf 1532059)) (node (lf 34638576148511) (lf 8265096195010743402526) (lf 34638576148511) (lf 34638576148511)) (node (lf 9224371956932425629850) (lf 6051171642093026263048) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 7986896951) (lf 8781587017975575740452) (lf 7986896951) (lf 7986896951))) (node (node (lf 15503532199) (lf 1135017070347386952) (lf 15503532199) (lf 15503532199)) (node (lf 57729259986953) (lf 1117002670294368328) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876069) (lf 7674728314962298044424) (lf 1876069) (lf 1876069)) (node (lf 141303956250817) (lf 140750642249776) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 9740205152083657170948) (lf 3178809) (lf 1153049061109858372) (lf 9740205152083657170948)) (node (lf 1466419) (lf 954868683783176256) (lf 1466419) (lf 1466419)) (node (lf 62128917192783) (lf 9298077853035035983936) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906726091) (lf 7231871352502177021966) (lf 15906726091) (lf 15906726091))) (node (node (lf 46730922074131) (lf 3457393) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953526455) (lf 9150503878454858579992) (lf 12953526455) (lf 12953526455)) (node (lf 2023623) (lf 116007604027400) (lf 2023623) (lf 2023623)) (node (lf 132507192107217) (lf 1044942876427747396) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10551960982613777367054) (lf 878307491728326696) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1441187619047702584) (lf 11544100904) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810637) (lf 738665108900970504) (lf 1810637) (lf 1810637)) (node (lf 141303956299961) (lf 882796790993616934) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 31338833174537) (lf 1008922877850550356) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035269) (lf 16107536496) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676933) (lf 3221389324) (lf 15906676933) (lf 15906676933)) (node (lf 3285391) (lf 1153025970157371442) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204363) (lf 3293455) (lf 8560226100085774745656) (lf 1204363)) (node (lf 128105521160357) (lf 918817896531591192) (lf 128105521160357) (lf 128105521160357)) (node (lf 15772278987) (lf 8265042165009354391606) (lf 15772278987) (lf 15772278987)) (node (lf 62129454243913) (lf 104457765781516) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7379454317793767399558) (lf 3293509) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16376070322) (lf 1135030261064368224) (lf 16376070322) (lf 16376070322)) (node (lf 132505178579089) (lf 112163608428616) (lf 132505178579089) (lf 132505178579089)) (node (lf 139104396091621) (lf 1153029266276384782) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12282159239) (lf 3416479) (lf 12282159239) (lf 12282159239)) (node (lf 67624193466427) (lf 9297915704756752678942) (lf 67624193466427) (lf 67624193466427)) (node (lf 16711950553) (lf 127558314950704) (lf 16711950553) (lf 16711950553)) (node (lf 2007157) (lf 90163980402724) (lf 2007157) (lf 2007157))) (node (node (lf 8265006124671624741008) (lf 918836589504331834) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 97926681079912863791333380) (lf 9150503887250951602216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8302034753247350751392) (lf 855758700152225800) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 16980599027) (lf 936842186350624810) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 4630814725) (lf 3195173) (lf 140750642249788) (lf 4630814725)) (node (lf 12550758539) (lf 864783497096069160) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114897932) (lf 8855301948771138011194) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835915977) (lf 127550328635404) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1171471) (lf 3359067) (lf 1171471) (lf 1171471)) (node (lf 101717107957927) (lf 8264898033328603856920) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 9298276018015710412876) (lf 1744981) (lf 1744981)) (node (lf 62129856897103) (lf 1071971067906097172) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 828750302635278472) (lf 136352529252472) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1126004372998078618) (lf 9150449838557864919070) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1827037) (lf 140753327775852) (lf 1827037) (lf 1827037)) (node (lf 16443662549) (lf 936838887815741476) (lf 16443662549) (lf 16443662549))) (node (node (lf 11342749829) (lf 1116999922857476160) (lf 11342749829) (lf 11342749829)) (node (lf 6912860231) (lf 954863188104085558) (lf 6912860231) (lf 6912860231)) (node (lf 1876131) (lf 855758700152324104) (lf 1876131) (lf 1876131)) (node (lf 1153060609606975724) (lf 127550328635440) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 13355835527) (lf 3211569) (lf 8781587032269226901566) (lf 13355835527)) (node (lf 16040386703) (lf 1409168) (lf 16040386703) (lf 16040386703)) (node (lf 131405666967695) (lf 131953878499386) (lf 131405666967695) (lf 131405666967695)) (node (lf 9150634525732254580904) (lf 140753461166092) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 88520417992841) (lf 3342697) (lf 88520417992841) (lf 88520417992841)) (node (lf 1515577) (lf 102264782405656) (lf 1515577) (lf 1515577)) (node (lf 974919) (lf 136354475212896) (lf 974919) (lf 974919)) (node (lf 62129856946225) (lf 1098976176351641650) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12550627475) (lf 756691603313459230) (lf 12550627475) (lf 12550627475)) (node (lf 106115691372703) (lf 9298167906335885885470) (lf 106115691372703) (lf 106115691372703)) (node (lf 8389402717) (lf 7231763262812585050120) (lf 8389402717) (lf 8389402717)) (node (lf 16712130743) (lf 828753594659766310) (lf 16712130743) (lf 16712130743))) (node (node (lf 15503646887) (lf 13423370312) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874249) (lf 954875282731991116) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258149) (lf 8781587002582412951560) (lf 7047258149) (lf 7047258149)) (node (lf 1157563659344281792) (lf 1098992666072973360) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 92919001325703) (lf 3178813) (lf 8707908152260916215888) (lf 92919001325703)) (node (lf 11289920815357025861650) (lf 1135012668878323776) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 62128917192777) (lf 8855365002464456196160) (lf 62128917192777) (lf 62128917192777)) (node (lf 15772246187) (lf 882783596853985294) (lf 15772246187) (lf 15772246187))) (node (node (lf 1243039678052057092) (lf 3195253) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 106115288719529) (lf 9150539907251877609496) (lf 106115288719529) (lf 106115288719529)) (node (lf 1777753) (lf 936823495659749384) (lf 1777753) (lf 1777753)) (node (lf 141303419347177) (lf 1062977066146562152) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 8191210140627843104918) (lf 13087604776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691389089) (lf 9150404808059149271080) (lf 106115691389089) (lf 106115691389089)) (node (lf 778271) (lf 7674584199774221926408) (lf 778271) (lf 778271)) (node (lf 136905641238713) (lf 140748628918310) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 26940786647049) (lf 14228676692) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595131529) (lf 7379535399074901999670) (lf 128106595131529) (lf 128106595131529)) (node (lf 15369543845) (lf 10737811468) (lf 15369543845) (lf 15369543845)) (node (lf 3547567) (lf 855785088431390776) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90119) (lf 3293449) (lf 1098979471933276216) (lf 90119)) (node (lf 31339370061833) (lf 15033983072) (lf 31339370061833) (lf 31339370061833)) (node (lf 8560226109437932765320) (lf 8855274924974350483510) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927719) (lf 855774093314916364) (lf 7449927719) (lf 7449927719))) (node (node (lf 110510650499205) (lf 3326269) (lf 1153052360450097232) (lf 110510650499205)) (node (lf 16308986035) (lf 13422952520) (lf 16308986035) (lf 16308986035)) (node (lf 123709085573321) (lf 116561118134336) (lf 123709085573321) (lf 123709085573321)) (node (lf 13429788193594314408036) (lf 828740400788733966) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2080563219) (lf 3252619) (lf 2080563219) (lf 2080563219)) (node (lf 12953526441) (lf 123155503644696) (lf 12953526441) (lf 12953526441)) (node (lf 6510288969) (lf 14160461844) (lf 6510288969) (lf 6510288969)) (node (lf 1085498367919587536) (lf 140753864228980) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12953329823) (lf 136352529481848) (lf 12953329823) (lf 12953329823)) (node (lf 140750441922744) (lf 102265856147496) (lf 140750441922744) (lf 140750441922744)) (node (lf 12986944728738600517712) (lf 6789149491433807593480) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445854497302812360920) (lf 1153025969352065062) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 7158066364012550996100) (lf 3375385) (lf 1153052358839484472) (lf 7158066364012550996100)) (node (lf 1044928033423917192) (lf 864777999537930270) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 42336231399437) (lf 8265096208204882935862) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129453998121) (lf 130849266073612) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2885804043) (lf 3490121) (lf 2885804043) (lf 2885804043)) (node (lf 31339772796967) (lf 6198817661073102192664) (lf 31339772796967) (lf 31339772796967)) (node (lf 8855446076609906966728) (lf 123158724870216) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 139104127590605) (lf 1153049057485979662) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10330573011789929414664) (lf 1597475) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 67624059232299) (lf 7527091324072197799966) (lf 67624059232299) (lf 67624059232299)) (node (lf 9150593986187708924056) (lf 129749620514876) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 68727597867093) (lf 1071946878650023972) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1351843) (lf 12482723875) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 113260972589096) (lf 112713432342661) (lf 112713432342661)) (node (lf 876645) (lf 140746615554056) (lf 876645) (lf 876645)) (node (lf 1135045111048913082) (lf 1153049059365027882) (lf 1135045111048913082) (lf 1135045111048913082)))) (node (node (node (lf 1105927) (lf 3162407) (lf 1062977062656868412) (lf 1105927)) (node (lf 15839109290) (lf 1080956279210246184) (lf 15839109290) (lf 15839109290)) (node (lf 8707854109071898132676) (lf 8265060181606887161914) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789388457) (lf 936853181466918924) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9731956875) (lf 3440993) (lf 9731956875) (lf 9731956875)) (node (lf 135802102669479) (lf 1116987275789402136) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762089264516544363790356) (lf 9298167932724164952142) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192090831) (lf 90170691387428) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1269787) (lf 1597584) (lf 1269787) (lf 1269787)) (node (lf 1423205656265465914) (lf 7600977379558972555294) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 2056415) (lf 74770012012552) (lf 2056415) (lf 2056415)) (node (lf 16712114389) (lf 7674701308757696561188) (lf 16712114389) (lf 16712114389))) (node (node (lf 1368103) (lf 13087801408) (lf 1368103) (lf 1368103)) (node (lf 15503843527) (lf 1008908582655885370) (lf 15503843527) (lf 15503843527)) (node (lf 1990891) (lf 1071931485487333384) (lf 1990891) (lf 1990891)) (node (lf 141304224751857) (lf 936853181466918960) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 40133852209159) (lf 3227955) (lf 1153051259730493502) (lf 40133852209159)) (node (lf 130854635782286) (lf 12214992950) (lf 130854635782286) (lf 130854635782286)) (node (lf 8781650092016033906830) (lf 7600959383852160712768) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315742795) (lf 87970460073998) (lf 7315742795) (lf 7315742795))) (node (node (lf 114358941237384) (lf 3309933) (lf 114358941237384) (lf 114358941237384)) (node (lf 66524279136297) (lf 9150449835259330035736) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777863) (lf 950349690455752712) (lf 1777863) (lf 1777863)) (node (lf 62129722695729) (lf 104464342564924) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14765260954) (lf 1008913529518686238) (lf 14765260954) (lf 14765260954)) (node (lf 12819292319) (lf 138549069316126) (lf 12819292319) (lf 12819292319)) (node (lf 15101305037) (lf 828737101985120264) (lf 15101305037) (lf 15101305037)) (node (lf 66528306077753) (lf 828753594928267302) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 26940786663461) (lf 1080976073842098252) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485861384) (lf 1135023665873649748) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852564517) (lf 1153055654153191432) (lf 7852564517) (lf 7852564517)) (node (lf 3162371) (lf 1071986461069115440) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1106053) (lf 3244301) (lf 8560145035292481929272) (lf 1106053)) (node (lf 101716168335525) (lf 1135039060579942512) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663051) (lf 7822284278442500816950) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 1071946878649925644) (lf 15638257831) (lf 15638257831))) (node (node (lf 110511187435657) (lf 3506497) (lf 1153052362060709992) (lf 110511187435657)) (node (lf 8929061901273685835922) (lf 13691387980) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085573265) (lf 9298239982621621616704) (lf 123709085573265) (lf 123709085573265)) (node (lf 13429788193594314358860) (lf 1044913185855340558) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 10671562903) (lf 3449251) (lf 10671562903) (lf 10671562903)) (node (lf 16711622809) (lf 138548666662936) (lf 16711622809) (lf 16711622809)) (node (lf 5973286937) (lf 1004403882979688484) (lf 5973286937) (lf 5973286937)) (node (lf 1990771) (lf 7010510435711887654948) (lf 1990771) (lf 1990771))) (node (node (lf 10805780625) (lf 954870335600754742) (lf 10805780625) (lf 10805780625)) (node (lf 1614019) (lf 9298023796645367906344) (lf 1614019) (lf 1614019)) (node (lf 1585320401457315920) (lf 8781397851398063046664) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9445854497302006923448) (lf 1153051258119880742) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 2483101701) (lf 3359007) (lf 1044939574134423612) (lf 2483101701)) (node (lf 1342104577679573002) (lf 954849992085504030) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 59928820162573) (lf 123157516910646) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807456308923179341512744) (lf 882806686598234124) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 909820593553129611) (lf 3457359) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 34638307680295) (lf 7822131139562495524888) (lf 34638307680295) (lf 34638307680295)) (node (lf 8855446076609772716176) (lf 8855365009061525962828) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 9298240007368016167116) (lf 140748897206292) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 88520954929289) (lf 11543904323) (lf 88520954929289) (lf 88520954929289)) (node (lf 94905178124558541550600218) (lf 9150422816960100646942) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 761883) (lf 134154579509308) (lf 761883) (lf 761883)) (node (lf 13724936101522781798484) (lf 7010591500505180471332) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1315073083908046852) (lf 900825489529700416) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 8412670172896167502018) (lf 9298167911833444024360) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 843843) (lf 7231952413996934955016) (lf 843843) (lf 843843)) (node (lf 68727329235005) (lf 101159096746032) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 2617434119) (lf 3326247) (lf 1099008059235991612) (lf 2617434119)) (node (lf 11476983951) (lf 105564660170816) (lf 11476983951) (lf 11476983951)) (node (lf 1062970472097464516) (lf 8265096210403906191418) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 136905372803273) (lf 1071964470836232204) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10671497359) (lf 3539297) (lf 10671497359) (lf 10671497359)) (node (lf 135802505322663) (lf 8264961083723387158552) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269854716114) (lf 9298167936022699835476) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16175194319) (lf 1098971778305130538) (lf 16175194319) (lf 16175194319))) (node (node (lf 1302683) (lf 954870333587488792) (lf 1302683) (lf 1302683)) (node (lf 35738356244535) (lf 8265069173412979130398) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056395) (lf 936823494652559368) (lf 2056395) (lf 2056395)) (node (lf 16443547861) (lf 8781532974780047196196) (lf 16443547861) (lf 16443547861))) (node (node (lf 88859811120682653817520134) (lf 1008916280780783688) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 927851485944463432) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 8560145008904202862600) (lf 1990819) (lf 1990819)) (node (lf 141304224686273) (lf 936856480001851440) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 9740205152082650513412) (lf 3408183) (lf 8781587035567761784900) (lf 9740205152082650513412)) (node (lf 1369155863667154984) (lf 1008908580776837178) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 62127843434573) (lf 109964048269376) (lf 62127843434573) (lf 62127843434573)) (node (lf 7181262891) (lf 7674584203072756809742) (lf 7181262891) (lf 7181262891))) (node (node (lf 3422724115) (lf 3342703) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023577) (lf 8265042148516679974936) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023635) (lf 828737103797354504) (lf 2023635) (lf 2023635)) (node (lf 13577312604388730732592) (lf 1044939577892864062) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10551960965571011592206) (lf 10940039198) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356228145) (lf 1080958479844114472) (lf 35738356228145) (lf 35738356228145)) (node (lf 16980353237) (lf 828750301493657608) (lf 16980353237) (lf 16980353237)) (node (lf 13872496543862660726840) (lf 8781478932684030279718) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 31339370061863) (lf 13691805772) (lf 31339370061863) (lf 31339370061863)) (node (lf 114912455614601) (lf 15033794656) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241477) (lf 936826793187459084) (lf 15638241477) (lf 15638241477)) (node (lf 3227907) (lf 1153022671622438962) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138823) (lf 3162383) (lf 8560172056890246201400) (lf 1138823)) (node (lf 128105521160359) (lf 16644595832) (lf 128105521160359) (lf 128105521160359)) (node (lf 13893214411) (lf 9298023804341949300790) (lf 13893214411) (lf 13893214411)) (node (lf 15503777959) (lf 140748628738060) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379382255801213173892) (lf 3195205) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16443187365) (lf 14228258900) (lf 16443187365) (lf 16443187365)) (node (lf 114912724066449) (lf 7600977402648716738632) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104127639757) (lf 1153025967741452302) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12282159251) (lf 3219847) (lf 12282159251) (lf 12282159251)) (node (lf 34638710399027) (lf 7600815249972386922526) (lf 34638710399027) (lf 34638710399027)) (node (lf 16711885013) (lf 1004403883113906214) (lf 16711885013) (lf 16711885013)) (node (lf 16577880243) (lf 8781397866791225835556) (lf 16577880243) (lf 16577880243))) (node (node (lf 15100813457) (lf 13087719478) (lf 15100813457) (lf 15100813457)) (node (lf 46734412161093) (lf 109962437656616) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345441441) (lf 7674611221371986198536) (lf 141302345441441) (lf 141302345441441)) (node (lf 8389615675) (lf 1153019372550635562) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4630618117) (lf 3490079) (lf 1044942872669356092) (lf 4630618117)) (node (lf 11611234443) (lf 10604380190) (lf 11611234443) (lf 11611234443)) (node (lf 100344237589254090412032012) (lf 138550679928886) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803303) (lf 104457765879820) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 147339658502154) (lf 3539285) (lf 147339658502154) (lf 147339658502154)) (node (lf 93696104703966975552176150) (lf 6715371531134182948888) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728707) (lf 9298167931624653324364) (lf 1728707) (lf 1728707)) (node (lf 9298226494919463764140) (lf 129749620326420) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 119307817394313) (lf 112163273441356) (lf 119307817394313) (lf 119307817394313)) (node (lf 138001528610987) (lf 7600923336363444011038) (lf 138001528610987) (lf 138001528610987)) (node (lf 614427) (lf 17181696060) (lf 614427) (lf 614427)) (node (lf 16712114419) (lf 1153022670682914852) (lf 16712114419) (lf 16712114419))) (node (node (lf 11611218085) (lf 954870336271843392) (lf 11611218085) (lf 11611218085)) (node (lf 8412670172895966150788) (lf 138549740404776) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925349) (lf 8781478916191355863048) (lf 1925349) (lf 1925349)) (node (lf 141304224768237) (lf 140749836845104) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 13355786375) (lf 3309867) (lf 8560172060188781084734) (lf 13355786375)) (node (lf 16040419471) (lf 123156846215264) (lf 16040419471) (lf 16040419471)) (node (lf 100949364644900102929465414) (lf 8855446063959214129210) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150666052579048063176) (lf 140751447654412) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10671480967) (lf 3211625) (lf 10671480967) (lf 10671480967)) (node (lf 9076626847213796245654) (lf 7084387477402337886232) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 974937) (lf 138552693194836) (lf 974937) (lf 974937)) (node (lf 1974385) (lf 129753110380592) (lf 1974385) (lf 1974385))) (node (node (lf 10671579283) (lf 10201096216) (lf 10671579283) (lf 10671579283)) (node (lf 106115691405495) (lf 9298113863140357341214) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810525) (lf 6124958618387998687240) (lf 1810525) (lf 1810525)) (node (lf 7986798647) (lf 9002947946860493013028) (lf 7986798647) (lf 7986798647))) (node (node (lf 100616656707719) (lf 13422362659) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874309) (lf 1135017068803883080) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315726437) (lf 1153029265873731592) (lf 7315726437) (lf 7315726437)) (node (lf 141303956119745) (lf 1044949469739221040) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 84122371432583) (lf 3359035) (lf 1153051260133146692) (lf 84122371432583)) (node (lf 11289668611578869858322) (lf 1008911879311720512) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53331750395977) (lf 112163071557696) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906726059) (lf 1153012773601722382) (lf 15906726059) (lf 15906726059))) (node (node (lf 46730922074117) (lf 3482023) (lf 46730922074117) (lf 46730922074117)) (node (lf 12416639145) (lf 112160387203096) (lf 12416639145) (lf 12416639145)) (node (lf 1630359) (lf 122604673794056) (lf 1630359) (lf 1630359)) (node (lf 141303419363561) (lf 1062957274937262148) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 105014166282391) (lf 1116999921246863400) (lf 105014166282391) (lf 105014166282391)) (node (lf 1441187619047702576) (lf 7084369471799921393704) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 2072797) (lf 6789140484234552836104) (lf 2072797) (lf 2072797)) (node (lf 136905775456441) (lf 936839987327369254) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 57728185999399) (lf 1080980471888609364) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455598217) (lf 16644407416) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676901) (lf 104457765552140) (lf 15906676901) (lf 15906676901)) (node (lf 3293443) (lf 1153035865762168882) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335435) (lf 3178773) (lf 8707800052675719594040) (lf 1335435)) (node (lf 128104447385737) (lf 1116976280136253464) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893197963) (lf 9298059833138968330294) (lf 13893197963) (lf 13893197963)) (node (lf 66527500755017) (lf 107756703318028) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7379454317793767399556) (lf 3342661) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16376021156) (lf 15033565280) (lf 16376021156) (lf 16376021156)) (node (lf 132506252353737) (lf 8855365006862502707272) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057823917) (lf 8560226076996030562318) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 6715326495144419672198) (lf 3506557) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 33539064487979) (lf 92369580261406) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101272217) (lf 17181597744) (lf 15101272217) (lf 15101272217)) (node (lf 68727597867123) (lf 855774093315014692) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 303139) (lf 1080971125435793466) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 8265069178910537269288) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9445746397716005191840) (lf 882780298319101960) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 16980599019) (lf 140748897353770) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11074084997) (lf 3227941) (lf 1044949469739221052) (lf 11074084997)) (node (lf 15772115115) (lf 900812294115098664) (lf 15772115115) (lf 15772115115)) (node (lf 130306155323595) (lf 9298023806540972556346) (lf 130306155323595) (lf 130306155323595)) (node (lf 136904835915945) (lf 129749620326412) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 43432789794827) (lf 3391835) (lf 43432789794827) (lf 43432789794827)) (node (lf 105015777091751) (lf 9150341748868272947224) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327403610133) (lf 136353133035596) (lf 64327403610133) (lf 64327403610133)) (node (lf 1648379043718709350) (lf 140751447654420) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 972878685320454294) (lf 138551552508028) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1126004372998013082) (lf 9298023791147809767454) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810643) (lf 140753327874156) (lf 1810643) (lf 1810643)) (node (lf 139104933028069) (lf 1044925280483246116) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15369314469) (lf 1135014321366990912) (lf 15369314469) (lf 15369314469)) (node (lf 5302181895) (lf 1080963977670688822) (lf 5302181895) (lf 5302181895)) (node (lf 1925351) (lf 882780298319200264) (lf 1925351) (lf 1925351)) (node (lf 1153060609606975708) (lf 129749620326448) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 11208417415) (lf 3244337) (lf 1153035866567475262) (lf 11208417415)) (node (lf 16040583311) (lf 837769595913191478) (lf 16040583311) (lf 16040583311)) (node (lf 8781650092566125297862) (lf 9298276008120105762874) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9150666052579047833768) (lf 140753863868428) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 114908697059465) (lf 3178861) (lf 114908697059465) (lf 114908697059465)) (node (lf 35737953558569) (lf 7379562404179991855128) (lf 35737953558569) (lf 35737953558569)) (node (lf 581655) (lf 138553498501216) (lf 581655) (lf 581655)) (node (lf 62129856913489) (lf 101165807665208) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12550627467) (lf 900827138461597726) (lf 12550627467) (lf 12550627467)) (node (lf 12953575583) (lf 123155906297886) (lf 12953575583) (lf 12953575583)) (node (lf 6241820749) (lf 7674485120582419595272) (lf 6241820749) (lf 6241820749)) (node (lf 16577880247) (lf 855775192826642470) (lf 16577880247) (lf 16577880247))) (node (node (lf 15503515783) (lf 927853686511222860) (lf 15503515783) (lf 15503515783)) (node (lf 57730333745161) (lf 1008918478260535372) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852630117) (lf 9002947931467330224136) (lf 7852630117) (lf 7852630117)) (node (lf 1157563659344150720) (lf 140751447654448) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 110511187370119) (lf 3195197) (lf 8781695128555888640080) (lf 110511187370119)) (node (lf 12550856883) (lf 12886081600) (lf 12550856883) (lf 12550856883)) (node (lf 114912858317001) (lf 113262583201856) (lf 114912858317001) (lf 114912858317001)) (node (lf 1941613) (lf 936826793187737614) (lf 1941613) (lf 1941613))) (node (node (lf 1243039678253408260) (lf 3228021) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 136902151184567) (lf 9298113859841822457880) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510288981) (lf 1004417075240370184) (lf 6510288981) (lf 6510288981)) (node (lf 132507057856721) (lf 1071984265401319528) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 8191210140627843104910) (lf 107214598930486) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 141300197744825) (lf 100066832859176) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843423) (lf 8560027915313891016712) (lf 1843423) (lf 1843423)) (node (lf 141303956185305) (lf 7674701309857208188966) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 57727649128485) (lf 1080987068958376032) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035209) (lf 7527109351664846848054) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892455) (lf 130852622024716) (lf 1892455) (lf 1892455)) (node (lf 3383707) (lf 882806686598266936) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155655) (lf 3326217) (lf 140749836877880) (lf 155655)) (node (lf 57728186064937) (lf 1117024662070427760) (lf 57728186064937) (lf 57728186064937)) (node (lf 8560262138234951729288) (lf 9297996782744185028662) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040927463) (lf 882795691481792524) (lf 16040927463) (lf 16040927463))) (node (node (lf 92919001325701) (lf 3350935) (lf 1153055658985029712) (lf 92919001325701)) (node (lf 16308920467) (lf 927853683088670796) (lf 16308920467) (lf 16308920467)) (node (lf 132505178595529) (lf 9150593972437638709312) (lf 132505178595529) (lf 132505178595529)) (node (lf 13429734148749317144652) (lf 7010591488410552565774) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 2080563207) (lf 3375481) (lf 2080563207) (lf 2080563207)) (node (lf 16711688377) (lf 131951596797976) (lf 16711688377) (lf 16711688377)) (node (lf 8120967257) (lf 17181179987) (lf 8120967257) (lf 8120967257)) (node (lf 1153054011731837136) (lf 747687701318516772) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 15100813471) (lf 1409059) (lf 15100813471) (lf 15100813471)) (node (lf 140750441922720) (lf 8265006128515753967656) (lf 140750441922720) (lf 140750441922720)) (node (lf 12986944728738600517712) (lf 747672308961034248) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445854497302812360888) (lf 1153029267886997542) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1089541) (lf 3424537) (lf 1153055657374416952) (lf 1089541)) (node (lf 1044936279962468488) (lf 900806796556959774) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 59928820162629) (lf 9298113876334496874550) (lf 59928820162629) (lf 59928820162629)) (node (lf 66527500509225) (lf 17180262412) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11476787339) (lf 3539273) (lf 11476787339) (lf 11476787339)) (node (lf 34638441930791) (lf 6715326495137909162008) (lf 34638441930791) (lf 34638441930791)) (node (lf 8265082710607389065360) (lf 131954818023496) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 139104127590573) (lf 1153051256509267982) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10330573028832560988180) (lf 107212585435160) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 34638576115755) (lf 9297978755151535980574) (lf 34638576115755) (lf 34638576115755)) (node (lf 761939) (lf 129756532932668) (lf 761939) (lf 761939)) (node (lf 68727329300565) (lf 1098968476816900132) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1368227) (lf 12483584058) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 9298113868637915480104) (lf 117111478853765) (lf 117111478853765)) (node (lf 942181) (lf 7674647250169005228040) (lf 942181) (lf 942181)) (node (lf 2072701) (lf 1153055656434892842) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1006706695) (lf 3211559) (lf 1071984262045827132) (lf 1006706695)) (node (lf 129753983303844) (lf 1134999474738790440) (lf 129753983303844) (lf 129753983303844)) (node (lf 990906280989769924) (lf 112162668904506) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 136904835899593) (lf 1044939574134423564) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 113809185431691) (lf 3473761) (lf 113809185431691) (lf 113809185431691)) (node (lf 105015642841255) (lf 11543969816) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632852) (lf 9298276019115222040654) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194347) (lf 882795697656070180) (lf 16175194347) (lf 16175194347))) (node (node (lf 2080595987) (lf 878288798956634136) (lf 2080595987) (lf 2080595987)) (node (lf 173731159187514) (lf 8265060166213724373022) (lf 173731159187514) (lf 173731159187514)) (node (lf 1826971) (lf 828737101985054728) (lf 1826971) (lf 1826971)) (node (lf 139104664461525) (lf 8560145024297365651492) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10846928731713944436742) (lf 918844288233209928) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13893165191) (lf 12483657786) (lf 13893165191) (lf 13893165191)) (node (lf 1925315) (lf 1098953083654209544) (lf 1925315) (lf 1925315)) (node (lf 141304224751841) (lf 1044939574134423600) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 40134926082057) (lf 3277107) (lf 1153052359242137662) (lf 40134926082057)) (node (lf 130854635749518) (lf 864793392700719162) (lf 130854635749518) (lf 130854635749518)) (node (lf 1712209) (lf 7822320312737077985344) (lf 1712209) (lf 1712209)) (node (lf 7315742763) (lf 6125057700878335901710) (lf 7315742763) (lf 7315742763))) (node (node (lf 114359947894926) (lf 3342701) (lf 114359947894926) (lf 114359947894926)) (node (lf 66524279136281) (lf 9298023787849274884120) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023641) (lf 1004392885984198664) (lf 2023641) (lf 2023641)) (node (lf 62129722499121) (lf 129753110380604) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1802394) (lf 1080971123556745246) (lf 1802394) (lf 1802394)) (node (lf 864796144299327646) (lf 837764099965665320) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16980386013) (lf 936823494652624904) (lf 16980386013) (lf 16980386013)) (node (lf 13872496543863466164312) (lf 7010591501604692099110) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 31338833174565) (lf 1117004870861127756) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912455614661) (lf 14228488276) (lf 114912455614661) (lf 114912455614661)) (node (lf 6778560549) (lf 738668406630367244) (lf 6778560549) (lf 6778560549)) (node (lf 3187075) (lf 140753326932016) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 3260685) (lf 8707718987882426777656) (lf 1138821)) (node (lf 92919941079177) (lf 16107044931) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302231115) (lf 8265006136212335362102) (lf 5302231115) (lf 5302231115)) (node (lf 16040911047) (lf 140748494503948) (lf 16040911047) (lf 16040911047))) (node (node (lf 110512261177481) (lf 3522881) (lf 1153055660595642472) (lf 110512261177481)) (node (lf 12416606373) (lf 1008919575893114958) (lf 12416606373) (lf 12416606373)) (node (lf 132505178595473) (lf 131954281152576) (lf 132505178595473) (lf 132505178595473)) (node (lf 139104396091627) (lf 1062927584633257998) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10268893319) (lf 3506553) (lf 10268893319) (lf 10268893319)) (node (lf 136901614182553) (lf 6862945487022662680606) (lf 136901614182553) (lf 136901614182553)) (node (lf 8120901657) (lf 1044951123033391140) (lf 8120901657) (lf 8120901657)) (node (lf 7852679219) (lf 7231871364596804927524) (lf 7852679219) (lf 7852679219))) (node (node (lf 12953329817) (lf 1135014320695902262) (lf 12953329817) (lf 12953329817)) (node (lf 1630403) (lf 105564391079976) (lf 1630403) (lf 1630403)) (node (lf 123709890896033) (lf 1153012773199069192) (lf 123709890896033) (lf 123709890896033)) (node (lf 9445854496202495295672) (lf 936842186350526506) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 4630585349) (lf 3408159) (lf 1062953972912341052) (lf 4630585349)) (node (lf 1342130966965346338) (lf 1008893187614048286) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 51132458639373) (lf 9298239977124063477814) (lf 51132458639373) (lf 51132458639373)) (node (lf 108807751456828358694338600) (lf 936849882931986444) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 147335430619140) (lf 3391829) (lf 147335430619140) (lf 147335430619140)) (node (lf 93694038668630720082395158) (lf 8264852997332330070040) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 696403) (lf 113263388508236) (lf 696403) (lf 696403)) (node (lf 9298240007368016167084) (lf 114354578391060) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 101715631349911) (lf 13087637648) (lf 101715631349911) (lf 101715631349911)) (node (lf 94905178124557991190806554) (lf 9297996769550045495326) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 680011) (lf 17180549180) (lf 680011) (lf 680011)) (node (lf 13724936103172250566740) (lf 7674674287159932289060) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1315106069458231330) (lf 900827140743299136) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 7822338331541218279556) (lf 123156577386536) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942187) (lf 7674674271766769500168) (lf 942187) (lf 942187)) (node (lf 14020088513050675347548) (lf 855785088431358000) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 9597689991) (lf 3162411) (lf 140753326932028) (lf 9597689991)) (node (lf 16040419495) (lf 109962706681928) (lf 16040419495) (lf 16040419495)) (node (lf 1062970472298815684) (lf 8855392020763685584954) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 136905372803241) (lf 140750642249740) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113810124972175) (lf 3162467) (lf 113810124972175) (lf 113810124972175)) (node (lf 7010591510958326464662) (lf 9150404799263056248856) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098997070630109380) (lf 9298239993616737894484) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16040943823) (lf 10737909808) (lf 16040943823) (lf 16040943823))) (node (node (lf 1269907) (lf 1116999920173121560) (lf 1269907) (lf 1269907)) (node (lf 35738356244511) (lf 8855364983772758523934) (lf 35738356244511) (lf 35738356244511)) (node (lf 1663131) (lf 1071931485486940168) (lf 1663131) (lf 1663131)) (node (lf 9298276040563618513108) (lf 8560226089090658467876) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12282306727) (lf 1080973874818842696) (lf 12282306727) (lf 12282306727)) (node (lf 57729259987013) (lf 1008916279237279816) (lf 57729259987013) (lf 57729259987013)) (node (lf 1597603) (lf 8781505937789120135176) (lf 1597603) (lf 1597603)) (node (lf 141304224555201) (lf 1044942872669356080) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 79791760605869319544422404) (lf 3424567) (lf 1153035866970128452) (lf 79791760605869319544422404)) (node (lf 167133284016168) (lf 12483428410) (lf 167133284016168) (lf 167133284016168)) (node (lf 53331750412361) (lf 8265060184905422045248) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040960235) (lf 8781388847497343172622) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013723795) (lf 3375473) (lf 12013723795) (lf 12013723795)) (node (lf 66524279021593) (lf 109961363914776) (lf 66524279021593) (lf 66524279021593)) (node (lf 1728663) (lf 828737104602660872) (lf 1728663) (lf 1728663)) (node (lf 132507192107241) (lf 1098982773421408318) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10551960982613777399830) (lf 13087522846) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738222010417) (lf 1116987276863143976) (lf 35738222010417) (lf 35738222010417)) (node (lf 1810645) (lf 936836692550746120) (lf 1810645) (lf 1810645)) (node (lf 13872496542763149099064) (lf 1153022670817132582) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 26940786663433) (lf 1008919579315667022) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147913) (lf 1117024660526923888) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241445) (lf 1071934784021839884) (lf 15638241445) (lf 15638241445)) (node (lf 3252619) (lf 1062947375842558002) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204359) (lf 3211535) (lf 8707746009480191049784) (lf 1204359)) (node (lf 128104447402121) (lf 16913031292) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772262603) (lf 105565330604086) (lf 15772262603) (lf 15772262603)) (node (lf 9076870068535266164902) (lf 93461709930508) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7379454313395251101828) (lf 3227973) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12349489316) (lf 1080987065535823968) (lf 12349489316) (lf 12349489316)) (node (lf 132506252353741) (lf 8855355999663247949896) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104127639725) (lf 7674728318260832927758) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10671546503) (lf 3375485) (lf 10671546503) (lf 10671546503)) (node (lf 34638710399019) (lf 7822176178857304195102) (lf 34638710399019) (lf 34638710399019)) (node (lf 14564368537) (lf 1044957720237375526) (lf 14564368537) (lf 14564368537)) (node (lf 16846315699) (lf 1153012775078117412) (lf 16846315699) (lf 16846315699))) (node (node (lf 15101075617) (lf 864793393975787578) (lf 15101075617) (lf 15101075617)) (node (lf 55531042086981) (lf 7600977385056530694184) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345375905) (lf 828737101985349640) (lf 141302345375905) (lf 141302345375905)) (node (lf 8255332411) (lf 828755793951522858) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 2483200005) (lf 3522847) (lf 1062957271447273532) (lf 2483200005)) (node (lf 15772000427) (lf 819747500822282280) (lf 15772000427) (lf 15772000427)) (node (lf 100344827885064449117683724) (lf 7379562422871689527354) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132506789404873) (lf 107756703416332) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1207006482449645572) (lf 3359063) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 93696104730989123407757334) (lf 7084306412609045069848) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990867) (lf 123158993305676) (lf 1990867) (lf 1990867)) (node (lf 9298240007367613317292) (lf 17180360724) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 119309428072601) (lf 123158389719136) (lf 119309428072601) (lf 119309428072601)) (node (lf 855786745484361882) (lf 7822284265248361283614) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1007643) (lf 140751649931332) (lf 1007643) (lf 1007643)) (node (lf 139104664576213) (lf 855774093315112996) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 95119098552453) (lf 1080969474624847936) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 837769597792239670) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 9002839845076273135624) (lf 1990885) (lf 1990885)) (node (lf 139105067245805) (lf 107756703416368) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 10134610055) (lf 3326251) (lf 1153029269497610302) (lf 10134610055)) (node (lf 12819161231) (lf 131952939237488) (lf 12819161231) (lf 12819161231)) (node (lf 100948774286038799349235726) (lf 9150593969139103825978) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9150666052579048063144) (lf 140753058463756) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13892706439) (lf 3228009) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651826838) (lf 8264979098121896673304) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729111) (lf 131956428636256) (lf 729111) (lf 729111)) (node (lf 62129856946281) (lf 130852622024752) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671579275) (lf 13087473688) (lf 10671579275) (lf 10671579275)) (node (lf 12953575611) (lf 116558836432926) (lf 12953575611) (lf 12953575611)) (node (lf 6510321749) (lf 639585917098639368) (lf 6510321749) (lf 6510321749)) (node (lf 16712130803) (lf 1153035864822644772) (lf 16712130803) (lf 16712130803))) (node (node (lf 127005875314855) (lf 13423108168) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120437257) (lf 13423181896) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852597349) (lf 8560226073697495678984) (lf 7852597349) (lf 7852597349)) (node (lf 141303419248833) (lf 1062963868517138480) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 92918464454791) (lf 3391803) (lf 1153052359644790852) (lf 92918464454791)) (node (lf 11289920815357227327522) (lf 1080969473349779520) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 62127843418185) (lf 7822347334334842257472) (lf 62127843418185) (lf 62127843418185)) (node (lf 16846282987) (lf 765690005200125966) (lf 16846282987) (lf 16846282987))) (node (node (lf 1243006692703223812) (lf 3506545) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12416639129) (lf 113259898847256) (lf 12416639129) (lf 12416639129)) (node (lf 2023575) (lf 936823494854443016) (lf 2023575) (lf 2023575)) (node (lf 132507192074449) (lf 1071964474192019524) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 105014166282383) (lf 1134999473396146216) (lf 105014166282383) (lf 105014166282383)) (node (lf 1441187619047669808) (lf 7527091329569755938856) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 794719) (lf 738665109706276872) (lf 794719) (lf 794719)) (node (lf 141303956283625) (lf 1044926379994873894) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 57727112241161) (lf 1117009268907638868) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906181) (lf 16912842876) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547845) (lf 107756703088652) (lf 16443547845) (lf 16443547845)) (node (lf 3318163) (lf 1153049059901898802) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597579) (lf 3227925) (lf 1153035866164822072) (lf 1597579)) (node (lf 128105521160329) (lf 10201727000) (lf 128105521160329) (lf 128105521160329)) (node (lf 8634004080183119200394) (lf 109963377180726) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528037642341) (lf 114354578391052) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1138699) (lf 3408201) (lf 1138699) (lf 1138699)) (node (lf 16376070308) (lf 16107307120) (lf 16376070308) (lf 16376070308)) (node (lf 123709085524113) (lf 113263120072776) (lf 123709085524113) (lf 123709085524113)) (node (lf 139104396091597) (lf 9002947934765865107470) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1253401) (lf 3383707) (lf 1253401) (lf 1253401)) (node (lf 33539064487963) (lf 11544018974) (lf 33539064487963) (lf 33539064487963)) (node (lf 16711885001) (lf 17181696048) (lf 16711885001) (lf 16711885001)) (node (lf 66528306159701) (lf 882795691481890852) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 319523) (lf 1116999922454822970) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 8855364989270316662824) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9445746397716005126304) (lf 936823494652854280) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 16980598971) (lf 1153025969620500522) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13221568645) (lf 3260709) (lf 1062963868517138492) (lf 13221568645)) (node (lf 8633913990596238000266) (lf 918826692624613416) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130305886871749) (lf 105565599039546) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108608430249) (lf 130849266171916) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 43432789794823) (lf 3318163) (lf 43432789794823) (lf 43432789794823)) (node (lf 105015777091735) (lf 9297915701458217795608) (lf 105015777091735) (lf 105015777091735)) (node (lf 64327672045589) (lf 138552156323916) (lf 64327672045589) (lf 64327672045589)) (node (lf 13503521126143666995278) (lf 140753058463764) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 972878684850667656) (lf 1179683) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1126002723126591642) (lf 105563719991326) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1810635) (lf 140753462091886) (lf 1810635) (lf 1810635)) (node (lf 139104933028053) (lf 1062939679261163556) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 11611185285) (lf 12885426211) (lf 11611185285) (lf 11611185285)) (node (lf 13893181639) (lf 1116992774689718326) (lf 13893181639) (lf 13893181639)) (node (lf 1990887) (lf 936823494652952584) (lf 1990887) (lf 1990887)) (node (lf 1153060609606910172) (lf 130849266171952) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 13356032135) (lf 3309873) (lf 8707908142365311565886) (lf 13356032135)) (node (lf 104465014505614) (lf 864791193677463606) (lf 104465014505614) (lf 104465014505614)) (node (lf 8191291231262545068174) (lf 136351925076026) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9150666052578913616040) (lf 78068546961422) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 114909770817679) (lf 3195245) (lf 114909770817679) (lf 114909770817679)) (node (lf 35737953558553) (lf 7822284261949826400280) (lf 35737953558553) (lf 35737953558553)) (node (lf 974871) (lf 136355548954736) (lf 974871) (lf 974871)) (node (lf 62129856913457) (lf 936849888300892216) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1310874) (lf 918823944785068062) (lf 1310874) (lf 1310874)) (node (lf 12819325111) (lf 131951999451166) (lf 12819325111) (lf 12819325111)) (node (lf 8389369941) (lf 8781289765007005958152) (lf 8389369941) (lf 8389369941)) (node (lf 16577781943) (lf 936839987327270950) (lf 16577781943) (lf 16577781943))) (node (node (lf 127005875298439) (lf 954875282128011340) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135754527527676485877828) (lf 1080976072298594380) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693637) (lf 1153035862943596552) (lf 7315693637) (lf 7315693637)) (node (lf 1157563658807279808) (lf 1062977062656868400) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 110512261111943) (lf 3244349) (lf 1153049061915164752) (lf 110512261111943)) (node (lf 12282388627) (lf 918844284810657864) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573325) (lf 8265096213702441074752) (lf 123709085573325) (lf 123709085573325)) (node (lf 68727060930667) (lf 1044913185855242254) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1237015) (lf 3277173) (lf 1237015) (lf 1237015)) (node (lf 101717107875993) (lf 116558433779736) (lf 101717107875993) (lf 101717107875993)) (node (lf 5973385289) (lf 1044951121154342920) (lf 5973385289) (lf 5973385289)) (node (lf 141303419347153) (lf 140753058922600) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 8191210140077751713934) (lf 112161730093132) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197744801) (lf 7084387486198430908456) (lf 141300197744801) (lf 141300197744801)) (node (lf 1827023) (lf 8781388844198808289288) (lf 1827023) (lf 1827023)) (node (lf 141303956185273) (lf 8560145025396877279270) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 31338833158153) (lf 1117015865977405536) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107668906121) (lf 7600896327959819272246) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449944167) (lf 747687700647411724) (lf 7449944167) (lf 7449944167)) (node (lf 3178761) (lf 936849882932019256) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p30296 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c141478da703461c3c07687bb1b960c541b5827b068a2db443047bb84ea37743878dbf0f5617746cf81a304a609646ca8d89063a07c4301897711a516a618a8d9504a6372a1cfc7bb0a821f0a07cc2751bba35341cf80f90b4a16a42f18dd321d209046ca80a30462213c3f388091ace353405184bd806202ba07cc39f04ea37746cf8cf91bbe12f40208dd31ace13043fe8dd70df633e46cf82751bba12f46b380411ba613043fe8dd71b7e0e2c0138013101e377c3d3839f0bea0dbc0d28cfd110207b46c487ad0c1a196432b83cd0ec60e7444b889901f21fbc3f98da710fe23fc16383430e56372c38683170ba219d46ca4881808206fc5b586b30ad613423fec041040e1d940df88928f5b18340f0865700ba017c3be877109f112f66a6839f16ce09046ca80a3034236fc6cf836f1ace00c48848317064612f488247a9909e1f9c895462f897613041da8dd2897b372c6a68d67006236fc05182751bba203c6ef87ad0f521e9c1cf85f50cfa367c1b78cfb19ee16ac2d786610cd219b46ed85390de222ec35687fd0842230447780b7101620343f587ef11aa207c47e84bd01fa1cac6b782ef06fe2e3a25ecddf1b3e33ec25e90ff0e4a16141e688810dd6081c3174881991e335c3ea8cde901f0e7c2fa8d4d1b3e36fc1b782751bba238c5b382411b2a359c0d080a300620d2443d887f11021f9c3f787f3109e23f44078231016e16bc210872d097613046e98b6f871a0ed2471c39f1b3e36fc1b782751bba009c0208dd31ace0e2c260834910fe1fbc44b88fd073a1cbc1e687630eca375c6ef86fb0cb90e7e1cf8041071a09d45b781c111c610841da91010a2633e487748e39b3e36fc1b782751bba37643d58b6f038217741a4887f11021fbc3f988fd11c61a2c34685af220d44c61c682751bba36fc6ec87ab0bba367c0d28cf919fa1a2c34686610daa1b9484d8dd70c0e174432b86590eae0fa438c854d0da6095422f439f9b3e36fc1b782751bba37646a68dd3073e359a891c6070cb1441e39486d50dca426c3b18dd721f7181c32b4bdb91322dc647588fe873f10c401a838b0f5617742608349073e43ac43f4b6f84ea37748748dd31ace13045ed4b6d922621ea5b4c2591b95237e342826d225a237a5b3cd9f1b7e0dbc13a8ddd034a070c2f785f51bae376437282070f562db45b48b710f9a1c2a449cb6b21f62dba07cc0ed0e1e068c44988990fce1fcc430882111fe09e439582e701f109d66df91070bf22d9c12091231a9a44c46cf82950526359c6d78da700620dbc0d180ed068621ec43e887f0fce1fac3f7886110b6207c13a826d05c603da898d1071b3e0a541498daf1b4e0dbc18a8dcb04a2092c0728d8903da0a9451b8359147544be405912d922a216a5b3d1070bf2367c0d290e903860a54149800f004e359c6d78da706de2d9c86dcd4d1ba606941898315047e372c33a82511bb2112486d4b67834603b41a1887b10fe1f9c3f78861103e09d407b82a305c6372c5b3835716d1441e6ca81a11b3e36fc8839113109e0a543f38daf10f60dbc1a151079b2a0c74883512b901202ba894cddb224f09746ae48e78ff2239a892c9131089436e21890daa24737646cf86d50dca426c6eb8ddf2243181c3bb8656a23f108405b511d8de2377a424c7ef1091234e88d866710ae16c43fc88d2a237199c11751198d5a19c43398552a22f2114489885883bf174401281df0ba200943af811b05ad445642c826ea2273534888c0a30459443e48a8850a21b0c5c6df427581da09d2433c7f310cd442e6a6910981460d0c11690f910f521ce430891310e5441e1498da6a20b02bc1189103a1f22022880c38d008217ec1d850ff897613046e990fd871a01042fd83b2a1f714542674823833e07223fbc7f710452f6e6a68dd319f23764224843117b615bc26850f99226213a87bc847122a218a003c1a3000e011413c82a103c1113e27482d68893113c29f8448a1eb42fc0b350f391ca204645f8810a1e3144c877c56f099943b640690eb920a225a874c1a5008217ec0e150e791c24396482883ca1c719ec055823ea1c3202405b50df8d0e213c48988dca1bb17fc31550db81ca294235bc5630a22166a359c6b30b6a1ada86cc1a10096072a86bc91f10592ad617582e105da2ad286ac2e505de2b2a869c0490c06072a5e9cb6f0c4a2f4a868c1bf053d433e38985eb0e9d4336485890d1115228e47a88a28cbf15f428c849f0b35197632f85b30cb9432e2be84b30a2213e2864c1f103ca35f2863c57d0a361f442ce4179829a05e2859c57f216543161fb83e909f1430e19f840b8f461e842e8415782aa05fc0ab8024880b102c2728404a183148409f50bf829e054401250bd918618ce48d88ae8c6318cc2d18630a177246c46150b98afe0efc20a847d08bd42de3cf90b584660cf2859c3bf08c542c61df857d090a117a857c79f0f8142b620a8444a157360c6cb81f51b4142a62ba8168867320b448f882482870c0c29181408277050c274813a866f0ce42a8833682ab044c0aa817e8d4b1a5435285d0a14f1a5c35385d0a14b024420350a38a1e0b9c3b5509d86a24272850c57709fa155c2c4509f829a05ea84ec10902dd426e6ed8dd90db6367a84cc5090b09425e0d08317045d42560ce81b09a974254019802d1a95425670380291af1) (ReplayFast.packedGroup 6 0x21b448d88bc8fcf028c6a6468581f235ec2f2819d1bb21eac33387ef0d0918be07c8d7b033a36fc01b81ad107a241447085e50fce19e433a862f0d091f9e07c8d7b033a367c6df8037035a20f4482887f101a20ec48a885b1a9a21f46ae80a7047e20ac12482551b96376c1b5860504da072c36f80051bae17a43f346859bb2376c84d86630d0920ae07c8d7b006e20ac43ec0a1015d1fe607c8d7b033a367c6b38037035a20f4482887f1b120c4c11787f91b2908be4278845045e08b42d5800503951fe618983311b960dac1a14345862603e46bd819d223636541988dcb1b7e0dac3d583448fd7067411647e781f235ec01b82511b9635346df836b069202dc13687a708421f9636a86ac8f1f431432c46af8dde1962151c19d0bb606ca0aec05f03c103e607c81b51b7e0a8c6ca815d0cce37642fa86691bb619842d785a501f21f941088dd7041a36bc6cf836f0f1e372c18b911d0d5e377c3d387b9068a377444287650e521fe4481478f8fca0a8c6ca815d0cd209646ed415d81f21f941088dd70fce17fc6ed8dbf02ba1fac6e547878f0e139c3c747e79b7e03e43f282111bae08346d781e31b3e0dbc3f382931bba175c3b2815d1b961fac6ed86df04da18ac43dc85d101f241446b47eb84b21f920aec2a31b2a44340ae47e7854636546d3831d02bb03e40de8d9f0fca08346d7836f0422375c1518d950342078c117884f0fce216443d826d068a1b5436f86e50f4e376c6ec866f0d5d056e0ae815b00491f963f2828f1b4e362407c81e3054636540d087e50436375c301880f10a21fac42381c9055a372c86c8d5d109e1f9c42c8d9f04ba376c36f826e901f362407c87e50436375c30182a31b2a078c4078863863a36fa407c1a1045e08b42d780050012072c87b827a90170684422884f0396001411847fd922a202a3f2c0f9036a36fc6cf8daf06de0a8c6ca8d6f0fca44346ef8dcb06fe2f223f7c231014a449a3f2cd9f06de0a8c6ca81a1221518be3d58dd88b531f9400542a39b3e16a46d782a306de36fa151c2a31b9618bc1518dcb10c616a46d780f903c6367c0d287ef054a369c19882931b7e37743fe823f04a6198433a8dd9213617743d588de8ffb16a46d7819f01f2078c6cf80a71aba09ac88b87f28fdf0a8c6e588630fde029c0728a4d06b2292a3f7c19f0546372c2d48daf01f2078c6cf825304a235743f988450fce216443d826d0daa226484d42a38b5236bc07c81e311a61f9c42282a3101e3622151c2a3049a03e41088dd710c6367c0728a57049e1b7c6ed42a390c60a8c05380e514b50a8e46987e7108a238c36a834b01f206f40dd88630b5236bc0f18d9f034a08fc189880f04da362442d885d042207440e7824f03a61fac3f78dd70e0a21f446b88970546369c1498dbf1bba0d142eb87fc912f25f401285d10506225a471c5a91b5e03e40f186750cf2376c38282111b12067c15386050391234e42c88d2913303e40de8863034a19d411f86af06261e9c44c48d381f2078c1358d9e91330d146df48978b961e84012815b0675218e0da80f88fe7203c0258dcb0fe6072a2d4c8630cf216a2431c0f9041a36240cf821b1bae367c6ed86df036a0a541478dbf1bba369c2eb870f0b5219d46ec87050f56260c3e145a99b7e16a41478da7062a372c6b380ed01f206d4189821b1bae08346c48603033e078c0d2823f10c2094404f88471aba03946a687eb009624b401887e98fd2002a2d4c8630b51224e2fa86ae9103241443f486390c603e41068d89033e0a546ee8d670e1e03b413d486381f2078c1068d890436375c30188630fd6211c430c19f0392072c156804b1b9620ae1288d5c8fe718143f9480f833e0a9c0e481c70c0a012c6ed82551ab91ff63d386af1bbe1b5437886fb1bb6375c3b290dc8c5f092c6c443b591f6245446a4275a22e09c207cc2751bba03e46d7862f076a359c13a8ddd0082374c2608dbf004e003c07c8daf037e0a3c6d381a301da03ec40e87e710c209ec18e90db1b291fee094868b8ff620aa1dacddf04ea377407c8daf076a18be38785a8876b03e46d783b50b530a3c6d343b58c5e16a413a8ddd1b7e37643d585dd1ace367c0d1827301da1a2c3f3886104f60c7418a8d951b960ed42f785fb1bae374c372838b0f861fce1298dda876b36fc6b380ed04ea37743178dd90f5617746a680310f7612ec2608dd3071a0ed42b887c10a9a112a3ddc72d01f61fdc480468b84ea37746df862f1bb21eac2ee8d6711ba23e439684bb0982374c1c685fb076a1084898868b0cce3652317cd6701f236bc6df82751bba06942fa81c304820a3c6ca8da703420c7438780ed04f6444c2fec865120a214a2d4cd6701f236bc6df82751bba367c6ec85dd0f561eec2fe8dd70dca282c5f88a09141a0a3c0e08da70e1e03b43e18ddb0b5221843f388dd11f21a3439684210c5d16a613d831d0b511f0e33185ff0f8517f63dd82751bba36fc6ec87ab0bba03e46d785ef0efe195c14785fd0c0e369c6ed909b03461c3c3318a0b0f871a142d888dd1226233a3ddc2751bba36fc6ec87ab0bba359c07c8daf0daa1eec6eb877f0dea376c14786631b4e1a140d1870f01da237447087e70fde218440f827b04f20c541508dcb06fa35341888031023e03da3ddc2751bba36fc6ec87ab1ace03e46d78d9f0c32)) (q (ReplayFast.packedGroup 6 0x1db28abc1e91b2d436e39f90daa2ab366c7ae81e91e39454e3e28706a2a312cc86d50ab9ec2082c855484f8af6213a422c34f02020dcc42288aea29f44f43b5514d8e361ef28a5c581023205640bf514989ea13cc16942d1853e0aec14e42cf859e13dc168514786aa260e3cf8982a28b15042a1833aa2870d041b9413d82220bdc09e514182de21141bb513f84fa0bdc14d513d8c66242244bc5770a0e156c44b50f1896643c243bc91b10ed44ee2578395098521ae48f886aa27315bc0b1513782a644b245bc91f116e138246fc35111be33f2481c90306ed43be25990eea26b12cc28b84cca26715f424e85190b3144c60a9836691bf20b41a088de9123054c0b1488f9122223a480c8c906822402896c57502c522b647a88aca25315cc34f91278936112a88ec74b0ada1ef288dc4a30b3d444e3e785670b394436285910b8c421db287fc57d030e43fa1adc14d06b51616282847b0b09238e20588e2a20f12dc2a948e386be0cec19e828911c544163068658a1ff04641b2909ea1bb123c231412589ba049286dc56d099942ee06890b894af2224446891f119620b44648a5702dd426e4708101119a05bc41bc891106d425e13e875b06be0b4a437c90d10dd37764628dd9921a209a6ebc6832125374e3ac87570ba1372e2ba8dca909f213c0b7490192020dca6e5c79f0f79369e444888d123e232c41688c902de14b42c44d9582060d4c6ca497792ee20b26cac5090aee052c5b5816e9b13033c22f4d7b896615ac2664d6f82a6359e2b981669abb12cc26644c9874213226a6c573090610542234cfd821222ba67dc55b0aee2224460891706ea162c37387b299f310342264cf7896613225f8c8cb11912db617c878896d70ce40934b69820222ba5b3c183213d02761e184f88137026c006809c8d5f181c2f486ae94af135c2c44a4d8e6a1d0c2e84a0b84fa0cda504c79506821ec24c1c27d067525f6291813c92ef247c460435b8b020d6c08c817a9103148c440492d86be0cea48cd0a106e6240e46489019196223247fc51f0c9a1e323eac57d0a361f5247ec5710d3e1efa47dc75b023209f417c82d291f3230485048e3847a17423eac1970fa92386284858891bf247c444837290c315f443048d7877e1022469c91b123122be2bd834f029605ba3eac5690faa167244fc8af1236227a44dc4af09fa131c44cd0bd2141218628d8860912f1ec42c48885a1762462440c111027921b613e82d290c71cc439e85d0906b232c41a48618ace1f1c2ce48519192232c487484f86e62116416891f11111ade2be86b6907b14543c441b1807606c2414c5130ade132a3fcc56b0742132a3f9c2ed0a1e04a230ac06d108a244c3ff46138c2a184c27c415d834e18540ae47ef846e17423f3c90f0d0b232c41445af8efe195a25fc5e90cad06ce2f690c50cb501360d98dcb009a369c18a8dbe845f0674193911a836708bc0d98d94845f12fc07c8d7b0496367c0f28d88836712fc07c8d7b033a06cc48288531b3e07946c4825904ae1fba0d9c5af107a03e46bd819d045e06ca2d7c865009a369c07c8d7b033a169c6b380ed10c609ea25fc0f91af6067425f8d890496096412b8d951bb635743f58853120a20f43f344bf897e365407c8d7b0fce1a1441c8d5d122609742d744bf809a369c1298ddb0c0a21843fc8844809b03e46bd819d009a36bc6cf81f910a220e44898845109e36244368dcb097e365412887f31ab912fe4368dcb109e36244288839122601346d780f91af6367c0fc84bf0d0a44a2427c86d1b96214441c8913109e03e46bd819d0496096412b87ef1b2921b6428883b122a216c0268daf01f235ec6cf81f906da09aa428c04d1b5e03e46bd8d9f03f21f9a415c0a90aa5202e440883c8ff3244c41c87e68fdf376c6ae87eb8cd21eb23f3c0f91af606743f34685809606743f581cb0b4616ac0d786850f591fae0ce8845108e244c48a883910a206bc2d287ac8fcf08bc0d647c380ae13e23d6c0a504611ca62ba87bc8d0b43e441c462fa24a20e21a2c19d0365072630485d080bf1b5c3e1404d835603e46bd819d19f233f46cf804d03c607940fe8d891bae0aec30681e1002e017c02e81c9051a0a442db87151ace377427c80370bca06cc3c188410cb622fc1e690c51136374c10ac38b09820e720e4cd9f01f235ec02681e51b12078c15d81ab03fa375c30681e100b2357400c819d06260a141488d671bba00dc2f281c91b2a06cc11e8839107a174448989050bd2213c43f83451bb107260ce80a5045a214c482883d0365013602681c91b3e013415d81ab19f233f4127824b1bb6372c6df86850daa426c36f8dd71bbe17a410a87ac839336546df81c91072244c427862f014a357412d82571bb6372c33490968d0b07241b5883b225a09b2317c0f91af6067411887eb0cd20c5c5b48dda809b01344898839039303e46bd81c905223772117c0f91af600cc6a641c9833a17940d7404d9b120b6c13981ab01f235ec0ce8845109e0a446b38dbf1bba00dc0d6883d120a23843fc862f1b2a08bc19283170646372c342804d0f4e377c0e485af9bb612fe3028669101507261be911d0fb609743bf8d5d1bae180c86c404d81f235ec0ce8037035a20fc47588ff0bca33ec67b87e7046216ac2d7866d0392072c394872d009a1d4425f82b30a72) (ReplayFast.packedGroup 6 0x487e1d985f3089503560bf80d381a603540125201a4021f02856c481215923a636688e883a30744030521d89ca13d409f521b8c92174290cc5fb16dd433e14b90cf053d050627b8140915b22b4463521788d6115290ac353029646c2909c8bb0d7920ce4518832a4231b3422e520f890e47ba906c49d0ad214642cd417b829a04641b2817aa41704640bc43e5a30a0f82092c3e507c6130409252098872481e29987aea40b15d40b3520389ba04a2900c54d089947fe0eb875f0c2d47f60318406a3f7054c3cf91fa813b013c04a405780ae02728fdc7bf0f7a154c2f886730d611fe628987f8a3f313cc3c651c185ea470220bc4170ba147de3ae82810e3147d628891509307054c4c149138a22244a362c5d108361b1422e51f38b7e1d3a8e9c3e5113f227c2614115822a474a3f3d1e70fce428a8f8c71b1ab945d61739174a3df0efc22f51ed8a2645428add15b23121ef28f5c39523b147a620c8446a3cf040c1738128a3cb00fc1d7490d823624328f1c51b0fa216628f0c51b0f8e16628efc14502cd47765b785f30bee1f028edc71b0f8147662ab8725214242f685e84c2898b131431988c30b11475e26286331186161a089c11300494756284858ca3a709fc07851d18bee0ec289ed13d0985473e2b4859aa39b053489651cb8bb642528e4c587217a131a6d3cda709a10c861908538a38f1fd445c51c587a622da8e1c5ed076147060e782d6a37f136c3b351a3917e468c8da83930e3613428dec85f04d546ee05e85a9103946e639290a2a36f21442c644db89b60f7a8dac6210edd46ce86b88c10b19468e8c288bf0c420f7c26d876c88ab103c22a519f84fa0b3a8a5c0cd229544460e782cea21317b41d650dd837a06ec5b750d58fda2032869c841102202e2864c75b0f15369e880829e94af00ac079806d0fd2200248fc3bf0801246e171919e922b015427c49138ac61662486c1150049242e2bc91a2920b15dc6d348ed8aee295a003c1a7000d23ae0d0910882af16040ab489b8aae226a474c57f21b906c62f381b08f5b067c3d648db85d64352468c1ef2191233e0fb90d29197068488841718af605c20e3c19f038d16362bb858c84f3068c13c4277834609da13dc1a304f5072e0cf81ca84630684118422d834208b21cdc38b07350e761c5839c835f06740d744578af2115a263c4af098d130e25784c28b1715dc2c5416d8af605b20b9c57b02e511562bc845488b315e422c41ad833a06b2452c8cb11491fb648287ec903f241440f4803920a200a3f4c9150fd1225648a88949077245441d44e1921a138245fc90d12151fc648d87f09153246c4544539923e14e243ac91f10e9221e44388ec917b221c46d489d910e227240dc8bf1035201645f8804904323ac41045b1922616c22d4c9130b5122ee48988e8902b244c40a45b1919e16c245cc8d10b6114e645d85388fe322f429c44e191721382005c7f100151fb63f6800a839b067c0e645858aee16128d8c10902df15ec0b751af8a12161e2bb85868993144c2b584c8a35b05340c0810d02f5428e3a890a2a13b15ec84e517b8a4645ea440c303110120a62598828a22715f488947eb83421faa0bcc58102f10eb61c683ac87670e341d94719896e1c62078c4b901e1070e0d281c283c3069c0f0459f8afa167a2cec57d0b39166e2be859a8b3315f42cc44d189661342265c4b30995133e25984ce883f0e4420f43af871a0eba1d8c38d0761117e2bf845e8b4315f42d043cb871e0f2a11fc1a9047d11862bf846088bb15fc22e44638afe118a232c57f08c90a360d5828c828704440a1509f8b02427a0bdc58102f505f62c0817c91e31464478514b86c2452a1adc18506b5438e0d490e282ab16040aa511b8ad215f40ca911aa35700fc223417f8b0205fa5b3c58102320d945b344cd8a2a13328d4c34b231d13362b784b30999469e1ca83e082c315cc0b051a588f21a0c84151a382da14d422b51a1881e10ca266c7450999467e08190998a1215dc0948ddd2131467628491992141466e20a844aa3331fec4665197819a05641b18581030605f28cac0e10135464e304865aa12f0fbc27c48f18afa1594248859a914323c445048e18bde1962464c30d0222425a413c57711c2232446288cb121a243c413917f8a1e0bbc033862722fd16262bb858885cb0b943a8876aa323143c17780670c4e04a43f3876ca31f15ec080816ea31b43341b8518b8e821e22416c4d7105946263ce879b0ba1461e2a887c0a30b243445051838ba2218c3ab8784a303143409451618ace45828bfd171025145f62348bdc90cb24144324b6d8eb61d045b6517b8eb60c0c3c651798e820c343c34cf98cfa33e26c4c581077e12246c4517785ca45d63a8876ca2e7145c8a844c5895e13128a0c57b228120b62bd83771112222c48f890d105a242c0b7917189be1db25e8c6230c4e2f428b7c3b907c523c648688f0a2db20b448f89070ed9436e28a90daa2d70b741348376a2d30e541ef47f5801622fc3fa509b8af6426a8a8c74b22a1459e0808126a2cb1bec3e0498386be260a459c8cb116522ae48f88aaa2c71e7c3a087bc8257181c36941238256135c09151618f9644ca86dc4b321b5132625984c88ff312cc3fc515f919a23d6447837891e723d4479515d89d213dc3c4515b8eb218d43c251598c46))) (q (q (ReplayFast.packedGroup 6 0x4d6e3fe80b2a6b3346426f5357843a00f40e15341842e4d0299ec06d1a2320144204d01a67a34040fd8d10a67b07f499e53558c1a33aa9a9c25f0c221b4a9a8c61103c13466950887c9a1b1ee41244d0b805202ba678c777053d33ae37d84be99cf33c46738d0b03fe33aa673c20503f2339a678cd191a1a07ec678521387fa025a13bc87f10ca09da46ed21311b94d3e01980a1269b4cd41a2534b806a21f29a4c5c103ba009268dcd0b19d6080c68d534780a6013c1315331a66234d292ec23524b94c363de930d0f814d1651a8d15869e29ba689d32b167d34266848d191a16079c6894d09a68a34240fc8d14a68b07b40f28d0ca68717f413c53418c1a4cfe02981e0a67b082467348839022220a674cce91a2633ac0f48d0a99d333a40f281ef19cd33a667481fb1a114cee33186869a2f4cec99e8d0903fa345a99ec1f103ca344299dcd0b1a3607ac6895339a1ca137a99bc3cd09490c860e98222863f0c7c1905335a54202ba999c81110f94af61ea92bca66334841b78d1ea65f2044057532d80924c4a995c353187d4ca61538822a64f20ec42d826ea64b0294118532386d609aa990c66904614c7e36f85ff0c594c76370826ea6370014036433186620d9a98cc04b26254c5e02581caa22f001488b53159092072a989c60503954c4636a92eea61f1a642e8530d8d421f82985c2f50c954bce02586030395151e02592f28a77151c29d8166a6131e343c486351499498e27e9262a60f200c42e5305948211ac51f44df806606b2158c51d0b390abe15884df055d4c0e0fe82031b2d4c0628f8523013102c601a839b21da02c297fc02d2129439e2f092fd21ce1a1a95ec5ff2579443e051910ea57b176c95e92fd8066425297dd101076200fc11452f987ea4402887c66904de443c11852f580964bd297bc26f225e02ca97ac60325e709bc88bd11703954bc62d185ab0d0d32b60518230993b063c0af49e1877211bc22b49df93c2277c0124c97993a325c2378cac992b11e4239847b19293276235847519394bbe33786aca5db037425652eb8a2a15b439f8cf68d931b241e2845ca5d30fec2f6803f076548360c8920ca5cf14142378586a593141496452e58a0a163202fc5d500bd134e26984dd0b0e25dc0b7522b8a1618849154f01807e17b41fd83b09dfb19d42fa82410d613b5e7808ed70dca3bf2971c56d0ae22dba96bc3cd0ca9360e2f985f7073d2f4e5e981fd03e208246b84bd397a6080c0f58d8297a74b5c6b94bd196e62f445e98beea5c307ac0d752df93fe18844e652dd83d607c478e52db806e00ec0198df6a5b321fc87283449f3f0c747cf49ef93de4b644e78479138d4b6623d847513c927be4fe89cd08e227ba8e4c4fd23914a2e945876ca5af07dc78352d5a5424252969c5630a221672968c6090ec14a063289280a59f15642c352cd8ab211e42c351f18e16116c38151b782a6059a885c8bf23e11876283847b236e442a15ac19f03460ad221cc439118512c630e84b0a59715bc44852c98ab6161a963c82101f5049e2878126a3e347c485152c58a82150c19e52c3883a00920b4c56f02d14b0606280c90049057e0af854302d122e63ca87b08fef05340af46818a121622258c4750ab614242bb9099024e00ac1e983d9116e14bc25884330d0222e43fb80faa57f425495ec62d257722f44215261a4c246c295cc3c70196117a933d267214518be2ed90950c5e072a95bc5f7080d4a7e047929ea56b06148e652b3894203a2958c14d02c54abe0c98386a55b08cc12252ab8c5a01b4954c80511b112a622d84a888b311ac2078458a54f1a843df411784660cda089c117022505f6066817ca29f1c948a752a58cfa1eca951c6830f2a1eca8a7d14f09854a86872880ca53f194494ec4a108094a6e3508248a533141c94c4b6b82022dac8c752998a02143c57c52978c16182427c529595f614246654439915210e293ac5eb24e94a4e23e84469017202c1a452918ea22992947c103024d4a363b5928b90a2161a944c751185908b6052822ca50f122c2cf52858466090a941c5190b39443e887885aa5030efc2438408a4af0d44084890506e520a692b8588874f0e9c414527f91ce1a1a93ec7250ed549ee28f864d08010bee17d8384a4f3234c4175277814e009293ac5e9073d49ce06c8464912719d4449527189161b34384526f8a7e1662936c57522c549ae1c88552a4d30a5c3d085f90e9d46e68dc926790a24282932c3070709498e2ab8586a4c325dc850525f8c7a4622324c6490f0d1f9e39287e6a4bb0764012525585e6495292dd0a106a649660a588c121ae46c2436c4e909ce0d54436464b839e088a31fc63f0c9617428a3c153228d495e42890a2a4ab0d541c25253801e15cc87a5251a1da0e6a927c2ef0c461dba926c23d0679492e4628dd9118221ac081812900c60a6c1138273038a0ad2924c2932291491e5e4819314b549161ac8384a48707ec7da52418c9e1e1a91fc5f3076148f63ca8538a47717dc1d64837906e244291cc90f246f2fc42c45235861204ea919c4f3081148c61df845ca45f15ac6bd84cb0e360e4c8df522d8a6610e2915c8bf230a46fa903c683240e10ca914c91d17e2162a913c40f0a7148962a7844aa44717dc1d9445587721152910c5230c9e0c3c3c651d78aae13f423a839523ad) (ReplayFast.packedGroup 6 0x9926d3c12907b63b7a5d4c23304c1289e9c484c29053189c2ae839522790d561aa93ef10522ea4559938d144d032e1e380cb0a9e117a513c5071b4e4b3c23a8a269b4f231445f90a30e3645d430c82e70ea2141c6d38a270c4e28825d4d38d1752287a8d4c56f09a12ea608487510a0e15dc9e982e71182231486b88bf1bb248548ba90a30252186438d8da72472064c8d492b317524b2c621919117092ea66519191175148e69e988c5117e428c8ba88c121ae4854537871b05ce042428388c51bb204a43a8857727ea48e4959c4af0e4a13841e98caaa473054c54a8a198ade059a414c35527de4acc50c938d0a0e20a491c90a30e3628cc3e693e38aea4f743de52398ab248e2516c5590b1120a6283855910521c6c39290f114594ace9c68a1f27a6231445f8dd92146479c38d806321e24f8c0c992b2a7c71c6c46090d7242a2a543928a6f27ea2a8a6d3c305249528669c68a1886ab4e3451a938d27de4f8c9fc8a65143e0d64210856f05e6369c39d874d06aa4f4c46090d70ab204044a28a85128229bc413814b149205b405d81cf26de099aa03c1bf0491501634985d0889f139c22753f9a7c60e9c28990f127561d3439d8a65143e156428385891182435c9f6835502022504537814b26be05b41a580bb14b64dbc92e53ed829e04529c4c71b27114f8e9fc82f327c64fb2a01c35907054fb69f68a94a8034b1c005525d84ce4974132435586aa4ff29f6d3ed14694ffe0da930aa7db0bcc9f692450f9a2a8a9f6d3ed06b229bc9fec15304fa4fee8a28166a353064c3e6912d070e05148d453f9a71a29929fbc1b5248d4fd63e68dcaa76f121c9db53efa7de323a9f9c053012d108e46986330ac2140439284c308461da285ec475072a42f42c353f188c211941df84aca7db15842838589095e476439293f09abb4fb46ae53f19186234c460857b0ac2052c3ca85390847108c3d753efa71a2a7a9f6c5131b4d4fae88084d0a7d3069414b53e788ea2a0a9f2c51721dd4f8e1ac93d8a7c315d477e93df8f824f762a88166a7b706f498553d983260e0a9ebc5750e96369a9eac193153d4f4e2ac8680a7a3377434053cf8cfa476a9dac72527694f361a8834f1811227e44f8b30a7970d04422482d82960d3c41693c6a79306d40818751117e21bc85182b30e3609cc14e53c782960d3c8a053c58ea2040417689071212435c43588d3231e0acc29b82730f5e1c6c14e522da7863b9a295c52b24594f0e8278597207d0ce61a7810126be0ce43f9519f86be467a9e0c4311f994efe3a88c1691df14e447750b582a642d29dec2f5036a08829ddc38f096a13e286ed0dd045144f6280913ca3a3132c28b91d121dd4ee606481d916514e8680c9023086238ca0e8c0c9078607429c7d0191c6610a480f50278356069c16a4eb3a04e3acc260901896530f0c0304a8f811a4e849c7489f869e2ca23f8cfa31fea0c74821476f88f211b45474769895e15743f84073913e0f7a038c071000201ca26ac76909aa1dba9dbc6cd24614ed62ae85010c420e5489ed13d0edd48f60a5923c92d70a7c14b8713051925a64b4896b00494ece06891ef891247ba8a7c561072a453a9bbc5690a2235729a4ca6f069a2992594c34d16514bd60f892f4a547158495151eb8a0a47aa927c50f249d46d628291b4992f069c9a44c95992a325a890c5eb22414c0e1009302a393155c8e452e18bb64b8294ad2992529476627e91d8a2eb143c8ba51278ae6449a8f3c50f23cd47a62b4937690db0bcc43641b18ae647a20cec19d0361197e2b4865ea6eb14449ba537183224dc28f0c56723c14b0e2318461078e4b0a2c2c58508f6231c47986eca763435c2bd8795115e052c26c85388cbf065432f53af80aa0fac1e553ad853e0a5c389874ea7570e349c053a9881e27829d3c34125453ff68018e2908623ff20bec183029a05f29d2d39d0d56262a450c06711414e661c6838f0b8216e42899398a7471d041cf53a18b8216e432d93870cad4e7e1c683910ae6126c223539d8ae64e42265c56f099511161c683910aca1264222539b871a0e3c2e085b90a32127c9ccc4010806023c32b53978e4a423a80dd01b1faa07b47c45395871a132a9c9c7a50aa54e461c68391089927262bf89c8a0fb41ec7ea86db20f94e2e24a8446929f15443df4949929e18844a452dfa5be27f29c3c4a1271523465e9938711a23c4c0fd8d8aa71f0e341c78521080d4e360c9815e93bb154439443338666154a4e4c575072212d40a9879f0aa5271e4e3846b08ea27224e3c9dd08de271a265c517099510e62ac846b081e10e4931538b871a0e3c046852108054e26350839ea70f2f4c6d08f2303d23d8293dc38d071e49ea9c2c52316d94e0e28a93818ade132a9bfc523096a0e3c3ad811109f14df64d8839513694dee4f689db072a27ea093c2ed024d4de60da8298914311c48b788a10dd91076063841d08bd4dde24681950b3d247e243891ea6eb158c265537384660704121521b8c7a486a33bc6070cee17429b8c56905614dbe36586c70ba14db60e782d4a6d729bc1a98a64a6d3185c2e85367835606a419f48cf833e233a3ddc0ed00561c3c3dd53658afa1dfc3f04d1b80a6024a680cd011a354d8e4828376a2bf457c8505361869e2b6a9a6c03326994d7e0a5918ea6af17bc9ab535d908e)) (q (ReplayFast.packedGroup 6 0x52163ca855f0c66234c26187af072619f42245483877211a41f0548180b2078267bc5f30be233daa3fc67d28fb50845e4547ba4f21eca5c4c6210c4e2e22a3cc353213546ae2b9854f235642faa3bc54f224d51d62a78164a8e715cc2a790bf0752111a86ec08f0ca2437494f47c380b61f0a9ecc73b23ed426e2ad909aa4fb0bcc9ec521f9816485461b52078a0249f2451c72511451cb62b092068277487c2234087810e04ea1dac72d076a18b2568c34f029642749af8ad0a2e322fc8b888aea8c3157c3928a08a1ef17f4283945f119a223c46288bf118221ac86b875105c20d44084890f120e427415b876d06ee05cc38e81470096180c0f8827b21ee072a2fed4610a0e517c46188d3118221d486b855b02960d3c1a085fca8e330043fc93b117f551be20a848308954ec623d91a28ccb1a0c5f945fd8f2a28249d888af065a05c419587b30e3a199408280a50bfa09e250dc7e7143551b62f3834488ab11a422a546b8a0e517aa34c3a10995519e4249312a8cb157c504546385da2112a30c2e111bd0f961f288c4921f1d4408482b310e22fc441a946082c3054c0b049078ed6241c48790d717e2518684e852d0b11517e2ad8588a51b156c283928c91eb23d448845fd8bfa08c2a2ec75105c20d4408482b70eda0ddc97a8172a8b704040b6437984d20de2451c4771145516611992c4a8af0b841768ad0a78b141c17092568fcf4f143f394558322057a51bc2eb05c228da451c55d072a18844515453861250c2a28c5010aba130a612c3951849513e1af81cf04cd4a060489280a75b0cfc2a08166a56f1a845e4521d8a42024418481b5243a4eb414f90cf256d20b6134862305d620b29e4c5f30759228e28588a285ff044417f813ea78b1f9c54e93b5831a057a9c4c56114114de608882f7027d1d263a487390ba14b2e38d84d48fcf4b2c3f384a3271e287a8dfc849101924260e782249163146424285989147130c4588633114624248df467b8c46135220fc67b083d4b6613e9378a41318848ba5161836a4a128a7c35f289d443661a87251851128e25184db82a6136a6d3c8a911a6482211ec79f067a42dc11e86b0944f0bd40e7919e822f09f45e4835f022d1f2e2b481951121136e2b481668947128c9c78a6e89474f1417684a302020d3c45793c7067220c403187cb04d2136c32f8a5b14922f149e48a64916b1c6c41b44db82020bb44578831230a22fc287938f23ea2a54542862108ee44341ca84da8f97128c3e591610cbe2a7a3e5d3c5020222bc41786330946143c9c791f5153e2a545428a5b0f9615741ca8a2686934b641a4468b8ffa2002251c4a3271e2a8a251d3c527120bb49e58c530946316c9da8da6894722d417693cb18861a2c25194409b4f310c45ac65f28811a2e39282ed27961584080850f072a453c261913d0ea222d43138c090d162e1417a8da7032a51029c4c7632712510617693cb14dd4f1653e938f832a057a9c4c19525a61adc25187daa3231e5461f476b8ea20b843b54c0384d2188c41647e78fce2c123b4c40f0ed11f9e3f38c5518052e0617688bf1bb221bc8ba90a3024e1fcc15982b70e1e03b45c04c03980651149658bed2322316417681010ec622bc616883114db4f245365289919e012430a5191869e510262ac1532409310695081ac98071f9ca228bed13060bb40808c59278e15d41768101067222bc0318831117e059c2a88bc5175e09a41048cd709aa1a848ed4bc5839e4ef23f3c7e719b92e0613d90f7119d29b618893888fcf2a74a2887e725965114176810117da4a243b187dd046651242109373048606d40df8311175e2dbc9c78fb5232209a465284a119ad1f9ea2282ed27961584a28945325962f1453682ed2796300c3a881010a1e1d8c9e2831117024e248c888311116310484e8173028a02ec0b3856f06ee313413487e718aa018c25080e4a78b0bb49e58c03036a4f2412488310cfa42749e281452146059c392856f1899514e1a88c2ca8a33374a28827d06be0cdc1198beca8a3511417693cb18b1513e13e8116a89b15049ee4beb853e17c49d64bc597d64f2c5e2544b8a9e059aa24c15314311d363a690ee8d371d1c34d87c0a88f12248595445a596322aa21cc59069e322aa20c351180550fe0338128a87b0bb49e5543b8a921192a0dc5b3283550e62e085cb0ec24eea9c9c5cb0b8e0e449c954378b72170432a44238af6052c3ca8422a597503c965521980824862a1acd83075950ce0a7828ca86306d414f542f8aa22862a16c75f0eba429aa15c56f1ab914a60a8823e86f714a4834837b1e0914a61c0837d1ddd10ee0d281a9048510de21b8529087550a662c8353185920de85188372429509e0da8242a84b1d2c6ae542389ce13a416a432f82961e5419751c387e6470a96cc5e725b150860da8248a83f17cc33986aca83b19d4356541b8b7a1ab2a0cc4e709d20b4aa0bc04f012517162e293f4a82b1e5462d53eb8ade0a549f550259f6a409436f9020a827073c12f54118be217cc26845c58b6e1714356540f832e057a91ec57b24793286280850b194150361e18408a81711ac9675409a6be30221aac35525954fe62b793eba1e24faa957c357255d4fd62f8874ea7130b9c3a888bf10de428c159871b04e60a6a965d38d15394ace1bd8eeaa47315bc2a94edf8466) (ReplayFast.packedGroup 6 0x12dc1464a5d84762f22495c23b1ade297c53185fd14b922d660285fd185d0eae2b9850707561a7c45a8a6d120e1c6c4954a6d8756299452cd1290a9e359a45ac3ab0ae608ec4368a59031a44a42a68c550d3e1f0457488b5187d296643683ab0476160c0b5819b18aa45cc61f925b190921b611d8c16875708ec1d5886d031a2c342b98a5914cf43dc2fe91b715912966283945f1182435c2b98acb242a46dc56a486d847621b43a88a630ea229642fe8d6f181129663a88a5e90db05ac2c1823b033615cc283886d14f6298c1708351120e243c38d827327ca0a7452c86a31ace07040df854f0d4a112c24983b290db05ac2c1823b033635bc43685fd21ee2972436c50728be230486b886d242a299a436c50728be230c46988c10ab615cc5fc879510da3034513c4af23b21c9491e839319f21eba436c7950a0e517c46288bf1186234c2ad93e50ff21c6c60587670f5e189c33e947d16e90eae11d858302d6047c0cd857307561d444368bc113c3059c47cc6a328ed21b61d587511ade126c283855b28be230c31988f913c2405443649e1981a2fe4392948491f3141ca2f88c51bb2230445590d70ea2126c08087f9277e50f43f98bfb00c6039405d816d0a6a03444f08bfe875735bc2b983ab11f2047c51394570202141c3b18ad10b1242842968c51184e23f41a7883114da2f92568c11f1182435c8ef88fc944f3054641925b187923e61d58d6f0ae61fe447c8167023e515c0808507028a153c89386a311fa20c486b88bf1bb223043b681290b1a0f6c5ea48fda13a2b4460348f98a0e305461e8c6b242a20c486b88bf1bb223048ba91e707b61632436d43d21ee30021d5cd6f0ae6059c0a2854f2136449c35193cd17910d56289840084bf1944200423b831e064c50f8583031e0da40b5825f0daa0d540c98a8d0ae608ec3e693dd11f908ee0c98583031e0da40b5825f0daa0d5454685071546517c4608573047646dc925423b8a0e2a8ca2f88c51bb2156c4a2894102020d6417993ed070a23e4537815304fa21b4513919f066e452452481d903b608ec1778827004a238c0948a850756190c8fe48f98a0e2a8ca2f88c30c66230486b855b128a2504080814b02da02ec47c8a49104e2a1424987f9152a405639294b891f3073c167826705021bd49ed936e8d2b105423e94bc84bf097c9ea42fb8a0e527c23d91a31189097e0c78193143e0beca24825e8c7f410c3d59082860b1c9454a42fb85f6064c182871b152a499c53243058326141c54a90a103264a4446288bf14ca0b9c8bb9175060a292217dc25f0ec6160c8a387d924a9097e0c9818f143e064c283825f28be2304925825f0ec6160c3d387d903260bcc283945f118244741a5838484bf0bec0c98aa3151a11e4a50825f2496230212fc2f30aea040417d81930a0e163446088c521ae447445f834b0d2a493c52481cf059e509454a8557050206ac0e7894514de2a340a590bd02da2a1405d826704be19e431f930b05264f8234ac19302020bec38d942b152a141c2c688c121ae44741a588c51bb24fb4179876305360a7c0d593e111f22924177862322ce13044a28a6f029605b452d80bb21a2070492e825f16de184432b901485f7063c0c98a1f0a0e1a54a2f88c103260bec925d36b22390bee34a819305e6141ca2f88c5117e1d8c2c187a70fb20bec52482ef0c46493c81087250cba1fe454a46958d2a063c0c98a1e8d2b492c34a5187a1ae5022352c5730d4943a62b986ab1257461c6b348f986d24fda34ac19315461a54a4a936b0e96447447c8a948d2b064c34a8a950e9643a234ac1010ae6064c28385572142230446188c521ae447431988bf0696130c92783930d2a292417d87b91ace1a962a7844c8d2b15cc9ee82f305360a040d5857303261f046b386ab0d2a05140a8816d047e02ec12f81cf03b624ac35254958a0e4dac88e88c12142527c54a84c91509447686b935f14dd43a62b984d11af613a427382f3053606ac14f90e905ae0dfc9ee911ca1d315cca60838d0f82525435581d721d1530e2798060a497492ca60c5511acd492e38d857303260da455187c10d56491a46ac1db04cd225644a88d4860b0c1492554bf921a0b5aa15c2f32855492e30c924aa35746ac0b342fb86b20bea883c5d10816441aa5ec5730742111aa5cc573297152ee2ba87290e3652e62618393296f512c223542fa85e44725bbc2ef05ce2ddaa5ad0d726be2e121f2c46f07ca4b9aa56c47b2959021e18480868283139c0a054b38c321baa8bbc62322ed30466089215187552c635594208443073c11054afa73e26e2a56c46f18f552ae2f98b6ea6574cac60b54a985de2e3aa53c02d294b178484a4ed99db23b8aa51c39515f152869e987e686eb23b41ba549f88f616329e8c8c125c92dae5b591670a5a4f4288ad1252229527699381aca93704441b35499869e2e12a4bc3b925ca23044559216a8df1f9c5cc4edf86be3b7a91bd237111945c62b886ab28dd2ca657f8adb21422ca48b888c4a92b47dc35287c09807310c5ca8c03194d3b66775836f1db1524e084835102e5115e07180e90176119c22b5491869e310aa47c6510fc152360df8242a65b07bc9964b29a1ae2304a4641d583aa2ca2a46d0a115fd4ee608d93b8a91706ac0d48336a913360c5b748e981a223a2a43c2bb04cd)))) (q (q (q (ReplayFast.packedGroup 6 0x18c17f8a48818f032c11d858302d6066c06383b707520ed45838c5515b62b1ca58882d15810ed6065816b0b0608ec0cd80c7076e0ea428383b507a24284a4f8cd087a308ec065816b0b06066c06383b70ec61f841d483b518aa0bb408085731182231486b88bf115e059c62d8551229a46d21dac507076a42842c68cd1194611cc85d8cc0876b1d8c62a81010a0e230486b88af18a60f4462143a98ae6187c1d48b0d15fe0ed430043a98c3e231445f88c121ae15cc08082ed075222bc8db876718a6316c39291b48c3f141ca2f90a119a90ea608088c11186435c4578d6f0752125462143b7876e187c5db8ac68c3f031c1db80cb0ae60bb430f82fb176e2fca30fc1d10196031c1db8c5523da0bb46218c030672018c5e28bd6876f032c2b983b7161a17f4300d1b715b50ede06380cb0ae6141c17683b728be1634670847305f6332434a8caa876f032c1768101018e15cc46090d7115e1fe48db8c5b05f6310a063c16b0b0608ec0cd8a590a0e031ca2f816b0b0608ec0cd857313c22fda063c16b0b0608ec0cd8573018e512c89440c7818e2304461816b0b0608ec0cd849b019635bc1d4c767076e0ea4a1e8c5287530edc57f40c782d6160c11d819b14b2230406585730f76187c462816b0b0608ec0cd80cb03a215cc3fc860108de37649cf849b0ae64fb48db85fd15b6312c4d381010fe6353420a92b900c60ea401280c701c9187e3b1858304761f7446080cb0ae6187c3ddd1b70ecf435c5868101115e318230fc16b0b0608ec0cd80cb0936410c1a08573236e059c47c8bc68c032bbca1e91b7188514a631086ea8a4f113422484150955032e065818d047629f2270d185117e145c917441d83564fa21dac7950ab6230c4698a2711810eae03e90c0819707449f6823b0a0e160c0b5819b076a032c1d590a10b1a527c4d989b518ce119c2398c771a9a10541df92b9083a0e9401243ab8476074446088c5117e37641d584e10a4e2ba40a590d7020245fc9af816d069602ec189857319262e3ca5881cf2826059c13386790a51149e2c1823b03a205ac0cd83b50daa138464980cb0a0e1d8c64283d118d9138611d81d102d6160c0cd83b5118623146ec83ab09c2156c46988bf01962ba43ca917f190a2e3c392947f0f5d13860658c6d092a0edc64243ab84760eaa1e8c8c30c66155c24a85730b06059c2a887e12975032e28387f907a2517c2c6949f18d6119c23989af135a4814a3980cb18c90f462b985071182231486b88bf230a0eac1e8862108f64ec491784e709d22ba416d935f06960b5c0e794a887a31fe463643cf882a11821dac16b0b0608ec0cd81d1076a187c11d81d102d6160c0cd83b5191e126c46186330ae6141c6428557076e324c34f9129149652e21dbc5570c66141c80a43b5a95e141c1da945f0b1a119c1db83cf136e3234a569205082a4ae4a3943cf94b2324a1dbc7f918d2296463543b58ff2230446188c521ae234c45f8dd918da0eac6478a5919260ed4574917f26be0d2c5c7871b1af613a427391c0876b15cc2ad87950f5e19f4a259126875715cc8db8c3e868f1aac3e041d190da0744184c30905c2141c0848351120a0ddc9e290f70ea209a41a385890b1a14b4374916d21390d1e3a881091182231486b886b117e48540b982b70eda0d1c0258603262a21fa184c507120e0b841a8890f0e1e0424482837721ee1d442bd83090b1242842c6852d0a4e427441888bf10de13843b682b707a2175c30081f107690c2646088c521ae21ac45f945c83a321b41d5823b03a2063464787bb061242845394309991e1eec3a881090ae6141c2bd88c1118a435c45f921522ee35bc5bf8999132e30e418484af116e0edc1e78a7b0ece18643108c370a4202448608407021e0e9487a47678ece1c6c8748bc8879f0edc283872523b21d9c1c983cf0c3230dc29090a48f77141c8b987f90f76517ca4f8c6a8f774f9438d87f90ea2231445f87670c4231b20e8c86d075608ec2c1816b03a2066a30fd0a1190907462b991b7116a187c0e88adf24b62b520e8c5730ea2141c173861d03a242842c689b51366319c233847318ee059c6a68415077e10740a783a5257200920e8c75105ce18742b991b70212141c2bd88c1118a435c45f8dd9242a487c8bb917523ce2dfc4cc89971872125430c8063095e101445b83a5076e43d420484e903a1187e28387f90c3e2b5456e921512ee527a30fc4bb0ea2042417382fb186e487c0a5883706a63654418909b117e3764437917523ce0acc30f87ba916b1d44084850718222b8c61d883121ae0b9c0a5883706a622fc6ec886f118236543b685d72136479c15990a10f7521b652e892b031a0eac2b98507236e359c0a2886d1772298c45a8ad11182230c4628ac921ae18cc45f855711fa299c2fe872505da52e48da849517f52ee66b381450ae6141c25d87f9176e22d4564945f293e3072564c8c1118a435c56485fd11f92ede3a590e895a3428461441278202049a52ec92b031a0eac2b9823b0a0e46dc5688bbd14ba4284a4f8bb923da2eea52ec92b031a15cc8db8a5d176e230486b834f26be2b0a564c50715920bb4a384ad197922b0c5e0943d176d29b63ca855b28be22143d94a4b8a9a476a495c92b1496298e1d5857304761d8c2c186ab1ace15443f087be8987155c2614a5f8972) (ReplayFast.packedGroup 6 0xb940ea8117018e08ec28387630b0615ec0b5819b082a131c2ac85891182435c1db81270bfa12bc08387910376052c9af81710a7202ec321410783aa0b942c187630476031c08b83b502d6066c20a8507098e15642c488c121ae0edc09385fd118618cc45485750376052c9af81710176190c083861f08f211ac0b38b0715ee153c90741078a0e131c2ac85891182435c09385fd0aea06ec2bd84af02964d7c0b880bb0c8614e43cb8799115e041408384dd07260e641cb867b15ee512c8f7467b92a6255428385590b12230445580bd242e471c2ff86bb16522c1c175929f1581190e206840f23de2bda0ddc57515b6477c8c741278a0e15642c488c51bb222fc46186331152230486b8575069e4d844d589a718a604041768127233a018c9dc816721ea05142a781bb02da526405d91ef189611ac2078643289a187a321c3930982493c26a8c5b0c324a7230fd451279e10ca1dbc23b018e045c0ea82e5076a160c3b18415076e154490243b78a0e131c2ac8589118622a446090d70aea1d8c2c183b70bfa187c23a8395217a1c6c3de87c10fc219f435084330a6a463c563461f95de4d7c62145fd95fe4d7c62943b78a0e131c2ac8589118618cc3b18583069e4d84a488c5308ea0e5485e88270e3652643de87c105ea1f849e486ff0df60eda263ccb12142230486b84b1188e4d7c57a44b1869e311a20ac575285e47b48a8874b27ae1f8427284e727f2134414e838d03560a0415d944d0f821a6c34786f10df64da21dac2e503aa031c20a818d076910569e685070612308c2ac85891182461c56943b5861229920ddc2f50376010c14f83930e3651420eac2e50476045c06381d5289a0ed21dbd45120261d9483543b5a2e631d42ac83b505ee04444e289c10aea0edc860807d011243d21dac507076a16221dbcc850a0e131a0ead44d02d6160c11d819b05ca045c2ba80c70ec617f40ea861f010a15d42c187630bfa187c2838c750ab2162464288c5117e230c31983b709624fbc3f087290e36130c1c9804303761052258c4b107260104a28871b0f7a1f0414f829d0df60bd415d88d1171d187e2838c75190a131e3b184c718d9075611d85070b06031c63a8763022e17f464289c5138205ac0cd8575098e31b40ea860180f243d20eac23b05ca1d8c28381170aea160c0638c750ab216242fe8c8523ba131c63689c51382231445f83b702d6066c25893ef0fc211e4394871b2392180487a80df0236075420acb8f0c461052300c7630fc210146ef861909aa048457444b1894212c420244c78ab2160c85e871b098e1ef22fec575285e1d2c263c7e1256e1f021d4c643075112c630c929f082a1c6c8b287bc882b1354a548ae8876f31d457493d3076b230486b8c3f242a305a172cc55022f0b941da818d161a0edc1728117076a06340638cbf0ece2304a5043b7822e0c240a983b5186a09f41af93fa876b08ec172818d022e10542fe87630b061f7456d850728be23146ec812702021fcc015806305da23042fe89a51352131c45f90d7076a463c0b98149028e011c5e3800b178a2084a5a80fb0e4a12c21dac50728be23146ec81010fe6018c17685fd098e22fc2ad8bc7178a526441383b509621c6c87883b68963135410482031fd63ed414a8f28882b045c283945f1182233444788c51bb222fc86b90f705ca0634063841506960d7c6118ad31322264ca24810105da049c8c7910d18521fcc0b98377029213548f580470412295a20ad3fd0829108e8a291b6882b045c87b8bc3074f51648db41178476324c30f82e50a0e08ec06384151186234c0c684b1022e23146ec88c121ae18041a583a7190a108c61f460195d24d7c61f43a78ade08ec0c68117138a46444e093ed0ab6031c283867b171e2ba408094a9104e059c0948c6d02a2018c1d386008cf7073c17a8d5d059e1c6c14987af0cfa09245e4461f8476031c63a41178476045a300d3b9004912c663a8507082a23146ec88bf118622a44608c170ea2042457489c3137e0b9c851917523721c6c391871d190a43c42588c6c8bef29240da8a5a85cb08ec1728a7d0bfa2a8a1d4c6370ba10b9617283a909c3106453744c7a1ee30221d4caa321ee2992172c23b187e08ec063816b0b06066c1d48507082a231445f8763083231d46498c850e4a47ac6368bc9243a0b9460b441986be4ff220ad45f0b12156463943a9a89230fa172c2e5171d0bfe17682fa83a3106405640cb896a49aa063c3a9018e06342b9823b0ec6160c06587e114b61aac4a78d668197074406383a90196260c17f818d023e15cc283869f152a29bc850814b069e230446190d70c6622bc0b88107020a105438d90e914b510562ab893f1286131c2618393007242b407b91bb15250f46175867a87530bfc0e880cb018e06343b183a9154617f453743b78bfa1c9462943b5995617f462143a985ee0ea489f827d24d10ea60a9827d12590bfe063818d01960bfc8b9850707520ed4a2f949f19c10ed69f2871b09960e4c46283b519c217f46b78c5a876b11ec91543a9a8d22a1217fc0c722e6031c0c6850705fe517c55142ff8196031c0c6946927ca132c1c681d1150a17dc2b98d6f05fe0ea420a84810d92112c34882f70e7610742e842ff89960e4c17f43a9989617f466442ff918a461428b850708de0ee427083e10c4e)) (q (ReplayFast.packedGroup 6 0x147c8e489db26f624648eb812107c9473e250927aa1c343844b791c7142d47261a5817d82fa25128e3c87f128943865b490d7118213348708a05214227ea870ca1721c225128e2c38d14024bac4f951c1829649821bcc2e906f146ee4699464a37314ec9bf51b5871a132a8d9c75b0b0204649dd46c38f721ab2360c6c10b561b0a8d6c34f18b5468e2b28598a3231a74a0251878bae0f6410a51818cce32b26c1cd83071a4baa6c1c5151b053d8e0fc8f6290db13a41ae886c958b0b7c1708ac497032e04445517f82be065452d50ad83ce3eca39cc7392159187e3ad83010c3d45f63ad864f06021e328b6c1030ea245d48e291e6a2cb15bc0c092b0a2c706340b4515b819e05e230fc51b0fa2187a8a8c51521dd431e2b490c6833315940cc4f69834e0694111446989e61d5c362407389fe0e5423483b900e5293e5288475149d3cbe8a88fb11ed207947975151a2a23c840f68f10a2a3079c0fc8f5ea29b365c6c281e51ae920de0178836a28f0064011811d277545167b581fd1eb5450e34f8d86a253019c8c04f0d83fa3c326c1d2eb0e7e15b46c1915a979f17ac3a785bf0cb52f2e5e5846f22f92f2e5e7846b179537766ee8a26a24f030440d884a80df0484015806ea2430c4c1464215807208520e6c0490c0607dc0e6511d80a204c4049510d808a072a881c03f247d43de27987849e0b00a421488368ecb3c1477f87651dc543c62148a7e912b225431850e1832a2182767cecf15192e063a88b809d9f43c45a590e102bd055e0a68ece81a7034c0ab41178f4e045a878c6bb1519438e2b48187256143860638195196d41b66ed83d920d90ebe8e883ae8a3b064428e50d98a3212149379230a18b1f3495350c1819a482a85dc11309f1115e1dc840f08ad20961708824a15b1e6c8fb50a58e8a0b9223fc56508fe111a84fd0a7274541ae291830d027d405694b86589ebb031c0af4ecf830244b2602c18118093b2e3a0839f0e522f6c92f87869d57146c3ed4ea389ae517a6f8c14b2135265e4cb845e9b2b15c435592009a9715cca3a844c9a2306ac0d382ce906f176441b4a598c0a19a452c47ada24a43e486c85ab0f5933e67518e9907b2357a669c02f1a95330606387e6994317a4356482ba1c619d4415823e991b1d04185924098ef02dc635d103046131a621986d707bd319e086817898cb4df44d74c4ba5ba3d7261ec10f122930ee21880b091f7069c0d4826286c30d8447d48738c124a5c86283b30a2a1972387d0530eca412234fc1ff03e63c2a178c3950d3d04de17888730e1d04be09b812f09f130de2b481950b3530be23c858a8a5b14b448e438385e60e0a614c35d070d302e46093d282b305646054c278d421f149d14c1d85f204442918297027e0b540da81bf27e5305624591e298230c2c0da921b0445302e1b190b68b3b15a40c3859c9497156c28492371495301e90a87950682435c67d451d8a3a473a602c10d12fb0c344be4117822e057a601c7c522c52ffe28d87c716d926fe1b289be97f7141423d86ed11ee2fc4a4f4bf98f7a1e1c3c4860923112f961ae91ac87cb14141dc83e497b71d0c2f4878690df11ac967886f11812ef62f18bbc97ab17b41d94bc18cce4c925dec4c1042a2f6c397472b898208545ed872a977713a41618b7e977318345bfc15d03c2017427c4b2987f62782571c24126ad2b7676781e51d95003e00a800f01252b4636d933a95931b6499d4a7b8ec21c563888715053904e609c83ff013529ce2f183450982299e963883e8e1f1c3c13c4977805e25dc0364a63801e08d40e14a5d909a215c52cc1cb000a08c2525c2df1049289e16f928e82e704240b949e18bda196a4e1c5190b3105e60c18178937f046406c814d02fd06660cc82b0936f0d948d649b381da03da4d6c1e903f63d8a4cccdc907b240ea4cbc51f0a3612b220dc41b08c9264e36f86e521212646a0d84be93074c1c03849779a2206724aac5072515254e4a98fe30dba3f724a9c6e10dbe41fa4a7c047125b00a4036492b8266024a1f1c4d709ba0f8a48dc1ed2651032e2c0814d01950a9680182a51fdd243e283858c920f3f7480f81f91ead23f6291878891c707f497e40b3814202ca46ac053041e026245ad2db116a37c401c8e06916b00c401a8eaa913f3c6479881f11e1121fe0a6818322591c0e9b7870290df15e42ac922690db061c84f483787b20e6a412c34d22851fe60a5834f02e10d1e2b983468fef312c1a78c7c8fe746cc9af47bba79a227a261c4fd09851e662838ca08f2f10fca0f47678dea4482092c50d0249142e28591a28e4715d48fd471d806a438235dc1830fed1a7e27f91d28d3715849d346958e121104381469189ca47e217ec2fd24891a3e2668cce8cf71a8c22644938d46124c22546438da2119230fc64f0f1917f60e982268bef17bc10891048a5b2fc4a2f44c78a120b7c92b43b5904a376486b88c5076910562ad855719a50ede5f88835076b1a04296918e872f031c55042e58a2a35ea11ec067123508ee284945e83ab1f4c93241bb86be2354471412782a608f2083c4f505ad031e17281d5022e15d406383b5020e063408882f7083a049c860807d0112251487a412785ee45cc2838a8d0ab2162446088c521ae461454a8a6f115e137454290bd0e360a7c23a839507be189c2fb4107876a) (ReplayFast.packedGroup 6 0xf944ab823d05be289c094802b0fd2002c4238867262609ec15743e593b614144f685590b0e2304455838d031a132c9bd845700c60f9222ad1cf08aa1424080858d0b3a27b44ed940b0772230486b88ab121602eca27459d820227b44ed897b0ab2019c17490988b1b0404284811f002616e400c89af13620ee42ac940b1182231486b88ab230a242c05d944f1dbe25cc04c81c300ce45bc84c856d840e08046b94455a372255a1dec3bd1355104e8e789db292e27b21c1c9ed239e271c1c189f0877b1f4c9574383899a1b541c188ab1182502c931850523650e0e35c91cf08aa276a1aec50508aa22ac54143558466170400c8edf04c6083c0f0431f9ade0ad606589aa856718948b7417989823ad2065c0cb142a05e4a078a05063e0acc0bc89f1056a1f342ba80c70a0e052c683898b218a19ec3c8886f13d90ad615982b502960d5450b895728f226521aac2b3056a05e41aa88c128d6285a1aac0c721ae0d744ab431f94220acc4f8835508e60c7c48788c121ae48544ca431f863e27c41aa847305660ad448788c121ae255c0bc935f069649f218fc9f106aa11cc15980c7056a05e448788c121ae0c7c4938473121e230486b835da6be0d2c1c14355940a032c8e285cb0b720d743a7835513f61c9450b438793ea1c94506437b8e4a274a1aec1790f9e05e40cb80cb0ad24a0ca1b8eff142218844ed435582f20ad415985830fce065c18985cb00460d5476d828d05e70bcca0143559dd20c4c1c685c7003e09cc18a831d06f63bbc7668ee1053208fc1208359036a352c5bb894a856b32740bc42b392de0ad40bc89f105660d541ae835b029a160418984b5272615bc2b98a17132a28144ab89ed13f61d44173846b0e4a4a321aec1790f9a0614614435582f21f5c436859c856b05e418984b5056a15f42b4819712de05349c9886d22250ad64b78179256a05e406581850fb20e1c1ae817885672f940bcc0cb02f20d54159894527362812159c355125e05e44e280cb13e2141c2b682b50cfe0acc29085b10b1a230449490d7063f485449842b38cfe141c159858c856b15b44978507138a0d540bc80cb13e2438439382b3121e502c23989e485670f3415991d313f50ace1c48957132a0bb42ab84af119a223c4628dd9117e230443585070af21d441a691750206479c51388b712320ddc15a82b304120ef418f841314ad1c9e046818d246a2a3a2b6c56d128919fe23989388adb24bc7ae856d030625ba2b6c92f1eba05ec4b7435593e227140bc892f06aa15b44a29387273e141c4ab8ecf2816230486b8b6916ce25ba2b6c1790ada19fc0bc435582f20d542b6867fa41a4e1c49b45b18b020434a1c456d940a097e32f825e86ab24bc0bc89c513e215b44ca894505c21d44283838d0026008c1c7801f00324e7c25085b11116223445f8bf10eda4284a05861906aa277a2d8c4a1273e141c0098023003e006441285b12142502c4ef91ed13d116c61708751071a231445f8dd90eda1864202806323ce255a2b6c179270e251212fc38d00260e3c00c851904be12748ec4415869a47020bcc0cb142a16c48da89c502f210542d8856d0f62281230dc9650fce278a2b6ca1112ae15b417682fb13b516c63d881790b62032c4f784a5071a1f849bd906e8b634e9420a44d188e6498c4629185118622a42ab85050772103c1ca8c69292d10563d880cb02f250dc4e289f107121f8c26889490f3227fc49089d1082a284c4fb847325921e541a088c311a628243d987270e4219fc4c288970c4a186c37289750b6206d441c81af1e511e662e585b90f62032c4e281790fc613443a794370f324b7c500939713e51e662e585b90f6227c406589c502f21f8c26889490e9e50dc1c6879913a627e43109073211e130475f479993e2032c4e281790f621f8c268894908e61e64a1b83410ab6161c46188d314121c944e58621209125264e78a0713fa28344fa846f24c61c948dd88c289a3284406589f109a227fc4e88a1308e64b243ca83410ab6230c469869b0f66279c33e856b272113462b784d1019650dc9ca894912a2225e1a0904889a312ec0659437071a0bb42b7898d0f2a0d04268871b112e25348104897912e4b7a4c6c2ed14020bec4e9494d929a0e348398291052a3afc7fb8f59007203b45338344929b0e3483985e30bce423c14a8f58925f032c50a417982f21ec69c7894482f3276c502892f13e227140658945142a1414a0588c111564ea405d88c51bb222fc46188d30ab215e42e585b923ba060c0bc8c6709d204648e693ab0e9e263c3ca83410f621c944c68a4b1299263e2828951131e45b425789f8a3bb057c660896e931b0e348d4898c925f032c8ee89350196477433d892ea3bb4e7c76789e6a3b715ac9ca51d98126100a8e9c5132755472639289b4a38b14449d5467b8ae60e341c8867a84bf0e341c78519093a097a85ec4fd217946ce4fa91cf1395032e0658944a1c30e341c8857327152a0e460940a8f4b15842ae91c4888b11cc54140cb81964e344e240cb8196255c9da894486e30b7413483708197438406583410f2a25bc1a78b6902964f2c84d882f05be0ba450288d3099a26544bd89fb0c3e157c50887b30d3619f44f684451289032e2e583130b8e43843d387a5068227c406585550ad215bc2b98a0513f627b452589952366))) (q (q (ReplayFast.packedGroup 6 0x4a027c4c6a125593dae0df82969ec711d48b44f619ba64c22798c7590eae4642789cbe5072249cc0054f0b8c624aa4038491f8c9a147c48f441785be0b7456040d386ca0b4c16b827f03b2034a1d1ceff0892112c1d184169e0f206c060422383ae088a77fc6a9261d2b36818836d200d2aee56682dd15750ace23882b299cb073c17a93ff222218e432282810ba208dc67248a78d461c123fdc7fb114d3bee3ae82d29ddf1b747dd48fd86061d6c47e454d8a8215342234ee184aa039276dc7c905f921464ca858887030e04772476b90a21daa76bc5ef0bf21e2a232c46500153b5634c823704893b4e41788d311713b3e0c78eea8567143403382b29d9b11d49724ebf885a0cd2755c543067d25563a8895484eb07c413a4ea38092180c955427584ea4bca718c4e509ce185a717c79f067d362e077811c96ef0e445bb4d838a7e150c0564d4b90f609c2687c3d9139533965f28260997b339465e934119fe3ed4683c1e51edd33fe0f38f6299cb3cd4794820503da36049a08f1699a732f479a8f29040a360265eccbd1b7207e46d24cbd83fe490a63bc81b10bd31a61c7839108ba002a633c38f0722002c247921097c7139487b4bd997ca1c22446c55d11192f3638386070e152f2e5e58be317b211d45e64b77871e2ddc0054c29820246725f2c6cd00164dba3b4c5790ed12efe73c80a11c312ef60fd8fe296f717343ae8b7b00492eee14582d896f70a2c38c4b77891e117a5bac477072a10da5b5c5070b0d2d9e94b865a959f184c94b8200958b18d44314ac38b6647ca19ec15306792af62f78656956b291423c8a3e8d871bfc36143ab821e0eaa548c2850e312a3e54781ff040a3c8a547cfb303f63cc22cfc59b1d56167a541c55b0d3611e491444cf8762133a539c4c10f5d1db617088f50ed9299e4f28ab514cd25464a88ac5177d299e17482dd159d23b60a5834f11da0dca50bc575215d035608c836501a927ee3a491890e5127de291830d23150f8628691851bb2480c1f049f18dae4cea4f7c5df006a0e6a4f2c9e5156e2ad455e49e593ca2dd41738b8a93cb0b7c55a8b7a93bf4d6c40049db8bb6080c84a49cb83ee272a4e8c6ab1241273e2b8844a939700a494449c98a2a0eca4e3c51509f10afe15f84f8932b4a5494c84fd0a062c020b7cea302dd0c9e81883271fe1263e0d381a904c10c9e1938f9c92f725ec6c3498d80ce46724c5c14b28f1221644287ae8563004404b418b83160ac24bdc97b1eed261612d8f7a92f7080c7854975823203340bf49739392002a4b2d12f04dd25461768ac515851a1e36d866308621a1a4a6c94d03fa07ec67f494d99ca0824687494b83e24bca2d6c04b033e44942d485ad262d25264088868927307c48df92f28f5b1eb440444e3896613ac27194ab279200fc20449318bca0d12497c03326b124ae36f910e925319a499086df0bfe215c44386bc8f531ea499049278cd231da492c03d043224aa44ec89d102602e2490c03f2955243e2ed81eb0c0618b2485c5e90dfa196229ec54b0a7a059a47dd32d108e20ec0d648d78dd209ba46ac04700d9227e98c88979096206c0614893896648e2446c4ff2275222e6608c6e90df148404888d690db15cc09d4825904a393c837842d20e9219e1eb90f0904b209484184291cb1209621384311ca9202e7678cbc866b38bc71884271c590cce19a83328f9f1f843ef87770f8107263ae81c88f9b0f641ce47a590160d123ccc03917791d8627b8bba8e5700dc53947278f8a360a039c55d00e51ac68f693d68cff156485e401d803e00722d8c2411125097e906825e8b3b15643d2459380c6334a09cc21f027108562f18214883f00f446a40ab8156107a0ddc8fb0375163647d925c83bf34440ef450b88f6142a298c18301cd12d62848b6a88af12d49c9401d803a494a22ac505293d104e284916686eb052c2ad834106e90f960ed82d68797176c01b92be877b15cc2b78b6e877307bc0f6914c87070e0c1dc8f2103e23d3a1dcc1eb03ca3f521c1cf891ebe07f4788437b8bc61caa1aac35506f642ac10382051b150dee1aa8d851eb608247b5435586aa0dec0f781f11b610dee1aa8d9703ee3eca1aac1ed03ea07cc6d0420184020d5444f81ed03ea3c8a100c37b228a07e41008f6086f73c2478382071e250d560f281eb21590c7e2358a90856b3b5c15a86db0dbe3bea15aced50dae3b4a11ed0950b464c5a0bec815101105861e683ca824f2cf459b87251675032e0da90ce8017049c50281270196002c3f39455271e032c0b582b500161d8c2b4857d0b9617044c5914f0ec2451c49a81610b260e341c88446824f002c7ae80cb819625bc4d5836302f902f61bd89ca80170ad400587cb1289002e50289450016465c15a400b863e27b450a831f128a002c50881270b72171c2e086d313e211ac2ac840f01960e341c789ab138a162c46188c7115223cc05e867d0d5a1ac421992eb04664dec121851f047a100420380dd06a908f630c86530dda09a44bd4127819626ac05e83570b8e16e409386ac817b032c4d592ad1315002e4b789f10196285418f8945239e271c1c18413077a26ac22a89c5063e28544a291cf138e032c4f88579071227b449289db132a15641dc850502120d442c388c1118a435c43588ab1bb2242c8d880bf017a14c40a388b70ea6) (ReplayFast.packedGroup 6 0x414410488d9207644047a08a7fa64e238a46cc209221e3e7401483d90bb24c7c75188d91ef620144a7824d1d21219e7e08e4110ce40ec8808f4103f6266436a8a7184de4ce442e499994e211e49f341419c8237247e0808b209e2aec36a81412086266481d91011e8207ec99394a69333022c6e48abb00520e4c21885df14fe02e44cc88132092239c37b868720a10506720904f085a293c53f824907ae05025c0c13302bd2bb61ea8aec96db02e48798ac895db10a42ec80b09577160c2569043085a29c6545847b14fd29a62168429209e440c81d430f861e2022391c42d0862410c359c3f520750df612a8e9081fb048407e408b8116136c1be43a78c1a23820a0d1012075022e045837d17da0d8c1d3408b86fa1acc8708fc11472322c045835f05f22b32045cc8b14722a740a08a692482401c045864f099a1d0c86e92fb20761c8c5764a6986160502187d0f9119505068888abb200e2fb40a98233250a0a3c9d6408b831a022c1878141244128e65b68b5c8e470b7c6108c2518351ace1be83130d6639041198f9d0146232c42a8811015e00c475b435784660d5c0a992c502cd1ace6988d350e461aca50ed2f51ef5286e4cc9048940740ec7898e4086fb0df450181871dd5280e1be8a9d03063baa30fc47715110dfe1a68c2c86fb280c1be837f0ad24dc488d913315322e045388a1b0a36187c3ad809b1b92287c50e8a6900ce28e250ec84516d20b6c174882f0f1228fc469871b0e824e245234a1b9dd60dfc54c8b8114e2446c9b88a1b143a2a82538c5692266446c9b88bd90c3e29c25ecd11b22752e0688d8a34953332348b78b3e91170d445c0464b8622401a1bfceeb15320634445837f1f8223fc5d7875b0c9e0c048be9241039e3da432584e9044e17e49b680e10e262f6247fc75b05f2401c47f820503da07e48974aed95e2528c5764b0185260b52445ceeb153206345ae8c451602222c66d4a99a19e2a642918a2f06fe510c8bd917d206219347e08a430606401c3ad81ed1ef629541638c1c95332a645ae4bdda8de2eaa5b6ccb70fce336a1bfcc8d22de2ce21beca0317ba315c775818f03260bf47e087d528520dfc1be8b6d24821c6c62c8cb7160a451466e935f0ac23b4a5b6cb6d0c9a41241038bae98af1f545ae4bdda1ee315a5b6c09b1b9208145214a99953229de3f38a88940729dc5b68bdd14063b3c76d916d17fe45be1b3932b206145b659f8edb97fe3232767ca7716da2f745018ecf1dd6065476d51698fce202a89dca7922271f9c63a4ecf9d9e065451a4ecf8ace4b4c9419435222640ea535cf4109be390250ed463198229aa50dca1b1439280e62b8b5d160a322c62c884505d2280c502913a98af2d747678eea988b31143f38c569117518c4454b0196022bc25eed0f717b9444e5a58b57072a2d0a76dcaa10fce2a325eecb6d14ee444c76d911317ba50a41bf9145940628145828c2d05c644ee5538bae97bb2f7477551139dd6064c8894ecf99b6330465b4b6da6e23b3c53b913b0a462d74a21903116da0d9a89dceeb031a444e5178a9919822a2253bca7726e22a74888c18d1dd52f760c98a2e8d671acc5ee904e989b1a6c93c8b6894ef313453b81951dd529de8898c4d14ee32e69a28a7c94ef29dc8888a3119722c1c6708c5b26be50542b0947aa22328d48888a8d154629bc50f869b24f24d7a888cc75187e2ba4649911126bd29c604d8a711b9129de53b913b191d29de7e0903106ce45145188a7719722c1c6708c5b0fce21149af8cdf05b620bc28d875b0f12234c8a3c71b271145161b382a10db6414412e825904a63a447bd8f9d00962f044298849038e09a453e4a7194e22ba2647cb5f235a323a89dd13b14521a0c519513b89621a0c55144b1896231d2897cdc91e82107c7bd5113a1ee3132888d279254543de0cb8eea989b3134870ca9d03263baa5eecbdd17ed433e0cd8eea989b433c8708c4ca1e3034442093331d21313672086b31d6e00c43d482430cea1ab42f885f320a640ec260829f18fe2d4c57c8c4d05b621123d4cefd0bea3e7497780a30f524142870c56f1c823adca0880310d5a198433a8f9d18d7028c63580aea19f413c66e8cd70d0632da5f4caf1155e2c063f38b0097bb2fa43418bdc87cb07bc78b43818ebe0f921bfc37f06fb0e041be92b286ff3b74803837f1ff529c651d806714e10e061c09030a19b07947a04b8182060bb45c083729c5f0a4c71750c584d22c6a789c431209d23d65248bc514b50dc68bb90cd06e11db63a8862304d21db21e8c26905d623d41e84eeda0c641642cb8eec86eb0d3c1ba437b80720dea548cc69258527c62ea89f094cf0da453347cd8bb21f323b0c4ef0ec125fe21d897e899f0e3c26749db805a276a4f7c43113dd1e863d08a9092eb0d944ba48e38bb6238a00ec01500393b2e287916c983b4ed460e48738b6621ca234c75908d12a9e1858eca8d8b0b841768aa68af31d7c279875d0d89136686b857909b222ba267c5b90b963c4a232c38f07221192172c2e5099d2de6282858895772de455d4c8d86ce1eec81848ad8f8a323222cc46b115a116285ec75b05f21e2a67bc4b319ee4462456c8ad0b152f5e2508bd6a15b117c0054b7985be0ba45bc40d385f2034a855c00b2581426617a92d88af315e49134ff78a8615449864fb38a42)) (q (ReplayFast.packedGroup 6 0xfb637b84c6873b00bc2ec88d525524c7a18fc2c509f108b618f8a8a82834c7c43d826e81174fb401240599c8205041e6808b207601642f9822d12420fd4780904320920fb42348f9d01463f04374839d04de217442c880f21f208c42d285ab0c590e76103839c87db3d04045903b045a3c048248e4102820fd48218fc103fa1ba453f422d9c82050402c808b207617cc1168041243211a47ce80a31b923f041f683bd034a00a41c683cd015e2034401806d008a43d2234c675048247b435a43ed840a0e769f59006845b39046e4802902820f347a08fc103f608b45354329805203f643e868b11a90166045903b071a0504720904f00b20fd401f8f010e46410c82486e301fa06942fd83bd0e16180454540fda092413c82186e304921c2c5ef4059a09e022c81d838d02820f347208dc900520ca40d280410bf60ef47e080fd1d220e7482183f32092082437285d51d4601621cecdc91c820504045903b209e0ca41ce921880b33dec02c90f481fb022c81d92191c8200a407e887c873b00a421680b901fb203440f84bb27d6401c07e8eb68653372401483cd1e823f040fd94a7045b21044088805263602ba045c14108d20f342538e411f8226048278a4f07fa4124233808b0b060fb47ce80a3045a3a4406e84a912524142116c5d9014602c42128559006a34bc699887d101a202442490eb21f2252c1ce8231264208b47bd92630cd6414446082590a720ca481843ed87fa0fb42fa803d034a19d477e82410d6a121c37981c30aea22b4005809100fe08644fd90bf200e47fc0b28951248d293e720904313df10a401a88d9017216942ec8809209243e45718985995a3e724c0c3cd10cd25fe0508aec91ff41441be8f9c894f11a4720803502820f3404585831e82179c253904f1f82236482183fd2092238c0fe88411086204445e887d263e3a4482880dd09531bcc25448d9806a227621492510171129e01a83cd0e46129a234ce4102820f347e08dc9006a11a482482090bb22274406887d015e3a4400280a300da3e744038255117a4c7c828489d8412203c401931f00da235482887a98092261474844699c8205041e68dc908d222742338867209e00d40458d2f1a661bf477e87a91f3a15d405180af101a202487590f9195a1694335866d07360e742ac92631182477c29c489d879a219c82785f5034a00d41c99043080a10a405c880d101243ac87c839b0b4a178c8298cad1f3a19d477e82410d6a18dc4c0874890cf00d421884a7913a27ba234ce411f8200d47a081fb033a25dc4208005265d05067208fc1028211a481d910123ca00fc7808f4123a2412401988e31082204443e88671d22410c06e809c88d305047e08e4108d2129c47f88d8912f02844a5804b112d23fe01e86d511fe410c37e86f3209241444bf8809102243e442f8a4f1d22013c5288a6981ba025a528c1e304dd293e2fa87eb1f3a09bc12081e3038525fe2ff803d006a21f4748804f01ba025c0f1820f1ef602bc88b826e91ff00d45348867101a202487590f911fe41242ec83d5073523fe3778ae320a223867ce80a32641236625386d508d2390401a81411f823d0444a88411076204442d886720861bf482481fd04dd22567a085e7006a0d12253c4691c8205040458583094e3bf47ce8895208623642564895814600d44338aed1012412487c84c726424142253ce41006a3f0404585831e82129c420881110fa3a4443392ed2085219e53480b8894f067447181e303ca41247bd85e9220911a6720814108d2410c4338895094e1a1e070815e894f413c2ef8fc1006a022c2c184a711c23a4443e881311ce1a1c366905091c300f402791f1043a025a44ac469208639040a08249112a23660708eea912b413c2188a5090cf11a48218e41209e10c42ef8fc1006a05040458583095a037405c8e91101a202440990e521f2239c5e086871f3a414443384c720921b9497a824f1ef5131e30384c690cf0d147a044699c82413c21885df1f8200d40a0808b0b0634c469a86e716da02e4828880d101243ac40a89ef08de0f548248607112a11a446c803d043a4ed404c8045009e219c74848d984921b345e5446988ce25fc5278935150e092401e821d0bde026c32d80970a4611a461e489597be0924263c21d11c105067e08e411b9200a40a084c72086236481d91011e8207ec47f93c902d2037c7488d19112923fe6e48fc111b240ec8808f4103f6131c82181411c8200a482794a71082204443e8e9101be057a46cc4c7208637247e08e4111fe413c57586d50dfa1bcc82488d920a12bae7208fc11b92131c47f904f20860504014808b0b0612942288aeb1dfa3e7405180af101243e440a932120a2116c7488b41808e030a575ce411b9200a47e08f4103f6179c8789094957739040148fc11e8207ec2f392d5017123fe82180290116160c2ef843101722034404881321d6205447388370d0e412482886f7094a114422d8e91008e219e05080c2898f05047208dc900523f04045846701ca03a40c98183031a219c263903b22023d040fd88951082204440280b9015e11d4002892c912b137c7a044c78daa3f041eb842918c62d0457580c7098e326460c88ff2092082444a8f0491ff193c47f8b9090cf034464a41419f8239046e4808b0b0605044339043095a1bf437986d52092) (ReplayFast.packedGroup 6 0xb5202cc0a100b102d60878c3d20d5000e05a8003017108f602084cd076508be9f59218842f025c04d8523187907660bb819a838734b469184c11a09066687c8a5881170764045418b831637041029000831708241038da8816302c46bb82091e7902c60fe81fb1b81027e1e683b0813b0f641ce40598052027a003cfc1013a410c0cc90490dd2062c058822f000e01642108e4103863e7405180b51012204487c885f119609bc0f181f1040e3dec803805326a2096415d8326838717d401e824104aa070c748820f143906660c580b1013a410c1178007043a1abc72083cd07f627bc81d418b9e823f040cc904900b210840c541999e823f0402c8007045e02c410b8f7b03ca10840cc8f9d1c8200cc05c880d1012439487c90950b4a32b210bc6ef0c0e19bc10b86af04b612fa0ccc0b11f8201642108e41006602e440690e510920954748824f1ef6079411e40b1a0a201642108199013a4144058823f0e1208bc2fa8007007a06948218fc10dc231a402c8d311a6a09042d881c30ae22a9c10c8bef200e1c3c3db8c55105508fe117800700b2108457181999f3a19a47208cad014616b442a418b88fa3902058cf41016241447e08e91013a410c22986e100b2108472080a1016a202405bc8bb0d8102c604e90431f8241443708059084202c47bd81e51c8200cc4b280b88163414402c8421049a3e74720803308dd027e9ae9318813b08bc1a28007007a01647208441207600d42218fc10842027c82886f30cde0fb482485d9047e3e7405180b70162203440483cd109243e411888cb0b560c4c1998f7b03e2252c4118e910542037422d809d0956062c0cc8a98866700f4029820f0c22025c24186d2847f001c1a2809f20a20fb4824822f0bea00f402c8e41088240ec01a8fc1048209540e18e91041e21f449c8f7a813f08bc1a285f5000e00f402c8e41088240ec01a8443087a3f042108d311a6a11bc7ce867515c6090482481c30dbe078c10c8385066608fc04f92f688df028c4934345845e0164720844120760d1440690e511290d161a29051045e01647208441207600d4210887d016e3a4405185a6868b08bc02c8f411c82110481d80351f82108444a883910824494408887d016e3a4400280a31f3a09347bd81e5262508be7e080590842413c25490490dca175411790431c821774828834508dd17762ea89f116da239400185ad902202d22d3c2551f390d161a2904e8b4707c4137422fa09e12a482485d51f821b94117800700b2108472085a70b4641442d6846f9ef607c4301846f1f3a095497a8e908b5b00f4029820f26a2107c04b917b09362f4412782448b47413c02c84a91f82412437284210cc617fc2d145a7800e260435945a391ba27c2254c22f000e016410e84a90c0e0fb422492e9214a2ca2254c22f000e087402c905109521c1c22492e907f6429432e44a9a09e3f0436d8e41000e08bc10e85ef007a016421083fd09523dec30285a31d2202842a380b503da204c80388e7052a2b442ee90528b47013c53444a987fa014c3068097093619621f6c3fd07d911f601990d311c511be333927f14b90d1612d824f1d223e7433390df178108be8278fc11e8201642108e4104920d147bd822f20921b940fe90e70cc6199c828824f1f390d160198fc10bc2016421081e5294a20e4420884321f22044473918108dd08be0038f4100663f042f0805908424d0410b8b7303f2401c15e82bb20623fc41a288391082210c87c881111ce08bc237c87d15a223fa037c0290142277c4a74007800e12a46e48fc100b2108403790431c8200a405c880d1012212440190f908fa11bc824820907b624b419487a888df016425480071f8237240378e410052108405c880d1092202487c847d08de3e7465685ab0b463dec02481cb83de072a2d1c6ef0c0e19bc12d82110d5e12fe85c86d288df001c02c84a91f8237240378e410052108482180b9101a212440490f908fa205412082551d220394127804701423dec8bf81ef14aa0ca423780c288fb39046e48fc120a24cb47bd88e120a2410c120824d1d2203941e7845314a501be02c8421088240ec720802f017220344048811109243ac40190f910be20dc824806f1ef601240f7932d20a216b47ce837d995a16ac0e5406f8dfa3904220903b034a10843068211121612fc1e6847d0736002c2d285e3195a414c7ce86751499001e2548dc91f820164210904f1c8200a405c880d1012204c40888651092200c87c88e710be46047ce85a3089217ec0038e410052016421080b91026239c404880d1092200c408885f21f246047ce85a320861b9c978824f1ef607bc98b837c800f410c8278fc120a21c1c564932d13e2169c2ee8f7b2092414c3068211052a0a4c32c90071d6e3fc41e68205000e01ba2d1c4210b4641442d6c8150052095474880470142093c7bd81ef038e16b4034826b0182040c0a382df06a2213a2d1cad1265a27c42ef85dd1ef6412481d90530c1a084402083f313c21d1491143859f822b341c28bc8895337247e0805908423d0401681fb0952390455d903b0172110440688091022410c872884921f2217c97f85a30b4a4c74828898504aa093c74893171ef512a66e48fc11e8207ec01680590842413ca528841102202e472044a7805a4cd44ed44878bbe30ea234c3f32201))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14245e1866517ea296c171857308264284a2f8be721b62fda209c8c121ae059c0a2814d213a2c7a171c2df020626244c388ed0a122f842ac85891182230c46290d71152234c6ec8a27025200ac031815f03062c7c90a909d29262f1c0a285350292051c05d804718aa059c3f68bf70ade20340728be710fa104c21b82e317ad199652d88ed0d763d7458f452b86d2491c0af443791da156c5f9866508f210dc2958a72925306f44f0443588ea469a209c4fd0aae16244628dd9118622a4209827901ea011c52b87ed08ea0e5440680af0869242e174898c910b13f42ab888491db45fc5f648a793be0f92436c8c121422f9a3ecc55b068223b2324c6490cf51f264a98fe9211a1ba484247b38f663f547ef86d91fc11ece3d986e30dba3f923d9c9811fad19ee83e86e10dce4222324c6df0dd2420230fcb33018e31c22fec50d1215103624d88a6872f14fca3a435b81a242aa0b6d38d02d90d661c68d4d00150d5e2449398860f2664540861f152d061631e85fc82db05b40c287410f924f8a0ead0d1037e34320c2c1d5060e061451a4307860e07540cb8a9c860f0e5c0ea42fd8a1e19220ead0a902db0c1c0b68357032e500a0c7cd11031d05b63ec8a9d02da2a8a0c7c08b297d05b61ab835b0eb6156c18384cd152a063c08086811182230c46388f30cf60d6417e81d50f66234c86b84af0ab62a7c5468a6f0d064a8c23c8795029648f43d7816d0ed2103405d8a9327e21ae44f884e5132d1ece2ad84cd152a1a04461841d118e23cc4628dd9230a234c46090d7020212bc9f6875b153e25145378795029648f40b6840d01762a2c33e87b30f5e1c6c868858d0d722a644368a8508ce24a44f88a490efa4ffa54cc51f217227c42398a929517501c122858d046a093ca5f418f86ae0c1c0c7940286b70d6c550467ba29e0d5a1adc35706b619ec5458a2e8fb31f641ab4a8b86ae2a2c06387d986b628d233dc357060e1f64351867b0876092412283591daa08d49f694070382022c0ef890d0eba0b5a3ecc76306ae0c1c3ec4a8b85e60d5ea07835714c9294e07a80f30fd925ae0a7896a86af2a745298a3515462a2c1ab8a98831f063c50f455d8aba223254cc98b14dd0b8e08182e294ef29dc6b34a8b993a287a53bc6a30bb922163418885259901fe03f940c94d7261480a4a699f560c747c94a598ab2155c6584a2f94ee28ba183ca53271a0c1c52c4a5d818e2a6a52cc15f1542065c51a80c71539294e0c2815e94a318341f249ad9f3e3fca1f2ca5314a226b41f248ad915a2c2a52acde51baa13046b44a5394a236040f28d8e94a336944d68f28949f11041244a1d96b632d43f38cd892932f7458c42798a1204048cc8680816702cc4a4827893f719bc36947ef849209140e087ee8563005c15849f7a70a1d044fb8757053e1d648ae89c7053641ac14693570046427a4f8c71b0f5652cc3c547d98fb249124f7c03d053d05f60be80c293c31d0c14f49df8efe23424e3c1ab034a0a624c2c771212d260636b8fd892f70c2c14f496585023bea2aec71b053d0bc62ae82f08ae307ac2b8489585d2225240ac4b910292546014887c813b082404e423f841e08fa22dc75708b51d862788760899f173c26744d9829613620ddc46503751636232858c83ef07dc75144598ab211623fcc5cb16f50ee60e283b88a5b1e8c92640898a420222195c11718bd04161a7814b0f2a156c27e90a124c214b446088c30e42435c43a88d3115e1fe4196832b0f6604149a18bc0925b2cfc0638c908c930bbc8ac455f8abe4a9226bc30b0e86192209bc32b09ae041409b852c82df2fc441a816e8a5b156c296492980ce11ec312812485c70b8c4c649278e8a145485e48b98e6a47da296c52d1171222e713888b1fcd022617b8111011204fa48ad23b22121e1a485c2e3287d1fee17480670ff523fe69b8d3b0862340a039c6190e3601ca3fdc50d0ff6520a472cdd51aa210c46f1488b88623f4a3ddc7bb1115210e2af884291c33ebc80786e5201923769a9826491b7014402a90ca915b2acc3f38af4912b047c46d82e3182520de41b8c909117344c60b487b8e4a32c2432c3651861213e176884511150afe16082be90871584658483d91b6279241bd113167d20ae016820307b64cf44ed47b7879a196a2d3c5a70f6d0c7e161831e845b08b454b48238b7a07823e6c02f0f9920562ba814f0aa51fde20e8a4c8f6f40f46df83d920651ea68c48719214d1e0e2b994b68eeb05348984723871e0e44856470f8ae646aa357c6af02bd1b060f681f120011ace56e8ec48d5f059c0a6819a8d3f0ff48ca418b83163eec7d6820b1b3102c60588f1b1b32080c7dd468d84220ff401e93f28d131a242d2868c8d1713dca61466b80a22452333c139223a4a5a300c7750f06447484b82168bc3012449645df8a2a147c87e45dd8a8648922d8c5ef224516b62d691431ec916b62d681e90d3e3caa2d6cd7703ce36a22d3c5a7206a0f6c6de45a787aa0f5c6e0458185f21e1a2b8c6030bb618ac95d92fc897f25ec25f81eb03ee35da25fcf3d1b8207a47bb44a98966271a09ac79b24ea19da096c135025a13e223ec28f0e31116e399883c888717bc87d423d8bf608f221ec4cd24310e763fb8b34870b160485d4113822605fa1a2c28105a90cce1ec88d4847f00f468d40b9921a) (ReplayFast.packedGroup 6 0x16e62ba87c0833344940cc459d8cf20d6a1d1c75b086e0b5a005c00b0745063e005818e8b0f002c3f740d38016034a2c2c00b0f5104d600581348af3002c3fb456b8016460a299c00b0e1d022e005808a8173002c05c438580160e12089c00b022514a60058f608a0f002c2bc44cf80163cc2265c00b1dfd12b60058ce4891b002c56244858016374a06ac00b01a9072600581c88903002c8c8447f80161d22237c00b1821119600587028753002c1d444578016441a21dc00b285910de005890c884f002c33b415b8016056a209c00b2311102e0058a4c876b002c43141df8016077a1c8c00b21e90e3e00590be871b002c20543898016430a1c3c00b214d0d6e00585d0804b002c012435996a61f9c66543579a022dfa119c23303750c161e6865885ff184c16a425f8a461e2a116cfa71d5a13047d0417f845a1dbc0bf8473151105fe3b78a8682db1a840dd413b887606ea067cf511eaa1ee47ab40bda16a06ea04ad2611182052486b805f8396524a011c00b035249da00fcd8d1eda07fc78a401980160e7c5ed85670a362fe2009c50902020d4416f83b50251002e2e7800b099e14ac00f838d0996004c8e2819b02bd004e633800b80be14ac011835b0016171c2e085b90d5a004c00c8655017a26bc4de89b1137211dc310868320f6025484540bd8026006402f8023003e002c1c684cb275615bc8e284e922b616747ae894712ba0bfc4b34095891a1f8a00cc01f06b60d5c0054013803e0e34265801f238a017c295801f06b61f8c9d5801f06b60e3400985c10b7200642898095060e1954256907f20de033c6ef405f8a56007c005838d23b647146a6815f0336036400f856b071a002c6a6852b23b647140af819b029a4eac274857f02fe0d8c22b402386b6173c509801f071a4eac2b791c509f627fc2ad91a90e3614ac4dd945f1186234c50491b7133d007e02f800b003e008c8f485cf017a24f202fc00b003e008c8f49371002600642b488b1012a16e42e0805f06b619542e585cf0e9e0e348478de520f2033e1ec89328047008c1b485cf06b6017c3ed40bd86b60c1449d40238b9e008c29589bc804714ac011835b239226ea02fc413003d008e011805f0a5626c202fc47f003d008e2108023017a14ac02f40bd8b72173c2e386ad003e002c1c8848521621994634405f86b626ec4da89af114626e2011c01f00461f5c4e240238046002c00f848b0842172c1ad85b90b9e1d3c1c685c720f2421c21390930d6a05b4632402384be007e2e7835b00160e4429580cf017a007c4de89bb136a26c4392867f135e4edc2e7852b003e26f41ad89bb136a1c9405e89b10b9616e43a785c70d5a1f8c6eb89b8803f033c00f8023099e017c1ac811702750d66005838f11d20d6202fc0cf017a007c01184cf070e002c3668c6908ce120446188d311520e449db872300be1ebc299937b08650e1e1ad89e7022e258202fc35b0b9e14ac2e585b90e9e1f741c6907908623972011ca1106b614ac2e787e30b7202f42e386ad003e172c3a7800b0722008c7f590930dca1a0c8478935276650da011c1bb06b614ac2e787e30b7202f42e386ad003e017c341802280bf0d6c43d89e680473f9c8278269068250849568970803f173c1ad852b017a27a400f85b90b8e1ab43f18a0d00460e3444540238b9e09a40dd942112f1007e2e780bd13d2248c4fc835b1426033c005838d0712004c1c88023003e006426793b70d9a25a44e98c69198219fc1ca871f1df23bdc37f87011dea017c779413b8e4a258a05ec437273a19f4210800b071a004c1c88d4d0ae61d0c09d8467017a0d642e5835b0b72173c3a785c10caa14ac3f1908f019e1c8c28385871186234c1c389b9141a27d4a3091b713390e1e3108932817b119c2dc85c106b6195429585cf0fc6033c391838d070e0d64283861b017a41248398e57006a161c2c288c711e614a435c846f08ca3e94128906306d647244de47238b9e155c2ad89f886b30d6c49d40cf8b9e27cc500893706b627fc005839106b216744f180cf1b122ddc4e688a313f9186e2e7862101790e1e2e7835b070e281a209c00b0916104a2e7c94506b2471c85481950b3a25bc1ad8f5d142916761ad861b13fd0d6e4a283590ed6004c2e380230b9e16e43d886ad12e621fc3fa835b0e46119c0af818d0b391fd629589c48f6314ac4a280130046173c0af8183031a1fd41ad872308ce27142cec7b1103216744ab87b1140a46bc46090d712de2da44d54819928a0d644f647f5a55a06ea3b5cc6712891d5661381ba8ea715a460a474380160e341c885732525199612a82448a6b26fc0cd452b82da06ea122c245037511fe005838d072211fa257c30d0e820a6a240ca590b1510de005848108271b346344247848e06ea110c301044106ee0dd8a5b276a2b1a179c5070ed651aa171c7431dae0a7a0ddc41305e60b8c5fa81bb06be282a0ddc2e305e61d6c0a9827d05f20a5c1af9419059e3b5c126824f0375104e17982e311da296c7ae914b163d0bce2098bc914b6064c17982e288272f1c4768a5b0d762c7c08088af1eba435c5fa84cd10d90eee480945e856f3774850427b833e068c15741cb808e03cc01584af0206294c3fa88191096011c43580c304f622dc15b83bb039509ee434884b0ea61d5413d81cb055d0b8e2958bc911da)) (q (ReplayFast.packedGroup 6 0x172435689c493e722c4a0e87f689cf139c91943b1893e12641d847a18f420d6a3a3d0750dca41ca0f2c1e51e8d1cde39b874706b527c67de90450dbe412a478d21911e243f24f6ce811cf6130472f49e98dc61ba47de495792ae1c124f3c24d01c907967bf81e51f8d279619a84291d7e405a314c5d70bfe18a244cc4eb096e22620c8c18d0321278e6d893031ae925764f186888c2b0c0c4ae41cd809218540e649e3a1e6000a0f4c1e91b69277e5f48af3018e2aaa3c7c5ed0f1d0436086949a805f194ca47402b805600bc6fb4953805201a22e0c2110b810cc615c83308db3254c7f38fe90db23f724e9c43705b127460028976939b17942f39070938b06940d48246937b083c99f419194f206040c88a25018e29d24ddc739070d26e651e8475148526d64da8a8481ab053406a43cba1c6125c1e549b59492019c50f43cb943e0f2c405461f8c3e31ba4d8ce571c1e07ac70a47758eea059a3a7cce3018e2d920d5c1ab0e9d02de29180b6925b24b464549af9e32455c7ad49ab8caa0e5c4e7499f836a15724cec24b0489266637e8efc932f2f040238f0710a9263657c8aad018e2bea4c4c2bb267d041e3af81070c2d15b60ee86168417082c2b646c9a01e417c0fa8f80878f2ad452140d7878e035c22f44ef89de13ac25c86c8930f139427480608e7b1bf4124473188d64682246c5091bba08ea232c5750f8a05b41cf87bf0e7a1cc43ce848d08c92606174912892530b7c481463d83064ac22fec559185d17462828f62895f47d425743a39a220e8a2e5c9c70b9500663e3801885cb145417242238c7a088a2cec02f0ba10cee08185fc851306a42ce4165861624a2040c35f29160e3419d852d05120d6a03ac18d010201d41c7816492f706ac389835a8aa70e3c2a945858cee1612333c21f0ccd180610f860090f714ac43d408b834e022a4bcd3c9243209224b9c36b1fb925c620987be80e71d6c26682f9152a1e24039878c92df12042c349338a823aaa44acbe50466098a41ec83d14ce279444a8ae48e9f17343a7829c8d93018401245638d42112224bc49711f114a635082488a0f094c38244ad8ac6478a158d0b305622a420dbc1b704910f2e51a84a31541029e053848b0d9a1184097c53f289503669f68310814f1d4c05340b7861a14a2053c52b0466036405387bb025e078c4b7824d04a21b3424584510daa15a425681670a9e092422e84e50b321bec112803f0a0e02dc7218a711e8502de1e58eed20b63df47a292e1016e20e21e5c3cb1c0a24dc7a343cb926639246fa8e470bfe0f541e545079c363f1c7e28f1d1f864af47e444ad81ae06a42b48390814f06a409782510959008e05381a9004610dc5dd412f92de0934128848b035204bc12485690a0e1204a2586c88a0f122c32c850712e213d414082d892e31b342b4848b0a3b512c22e412f92de0924119852b12de036412682510d9a122c2be816d0cb2147437d891321b2464c32d8bcf078a1b2414f853f0a920c4409792868a3b14ac3dd848b0daa14742958311040227947968e2b201a29fc7d7496f81ae1b34245890104821c1c38287d112de117429f81a9037e0e424b7c57d09ca13d427583bf036a2d9a4b4c28506b524062fa890092cf012430a932c92c7056c19f459d8c0e16724b0c74112f525763ad825e92af0954073489f8096227a4a9c9530dc21b9c8484953a1061b6c84242238602088a4a3c1f11e1902661e68098928b3d341ec8d7e927b3f4c1ea8fdc927707e46d04933885224cc0ce493787aa176446c4935a66a42523d9ca8f0f66080c78c471da1f21c72499d2a10005248e06f819a8fe7181c30682608f670824547435986b232c233dc5090fe503c607880248c931ecc32486e50cf512a624284a8921b094c08949018bde1c1244cc61706b517462ec83d903ed02b611a80ac8987226426145c78aea1d0485744afa85e13343f040b5993a184c2e387e1016a06ac25740b598aa171c3f085230aea14ec2578741061a06ec14f86a70382174452f8901016a0e42480c7570eb2104c1c387c08ba31d04291857502224de485e8a6b0a96059a2e3d3710b8e335c66f81571eba17422e3d26d22f20c344fb41bb8b8e06ea0eac1d50375002e00581ba881b10340dd4493892606ea47cca77037523b6a0381ba91d3293c0dd48b1a84206ea451c8f9037516162c281ba90f73fdc0dd486d9f1206ea434cf6b0375218e76f81ba903345840dd47f7a84e06ea267c4cf0375132e26581ba8feb42640dd44ad895a06ea3f7ced503751f5ea4681ba8f6345c40dd47a9a86206ea3b7c9d10375032e06581ba890312040dd476b9b2a06ea237c46f03751d265d481ba8e872edc0dd4723a1d206ea38fd45903751c3e5e281ba8e074ffc0dd458d8b1a06ea21dc43b03751ad69de81ba8d574dcc0dd46a9a53606ea353d0d103751a8e85b81ba870f0e1c0dd46998d3206ea34bc697037506de0db81ba837f06fc0dd4241848206ea11bc237037508e611c81ba846b08d40dd41b5836a06ea349c69303751a8635181ba849309240dd469d8d5206ea33bc6a7037506e60dc81ba8cb31a740dd41c1838206ea121c24303750d1e1a381ba8cab1aac0dd45878b0e06ea30dccd70c274e3c54f415982b206ea2e8d3b51461173ea2981ba8b9712143c545c78e82514a2e0c60d1579) (ReplayFast.packedGroup 6 0x370c01882490072030c38082111ef24cb4024884b100a38f44a9811f05be21940cd40c39f7a025c801836d205e024c4ce82268183093412240978126370c7de82490d72025c10d820d13e23de4996912510b20a8204bc03100722922049c2450062092471e80c11ef2181404b80c31d1e4c5c05088470ffa024a061c039009e030a060c249007a3ef401886b90072083c9f9868d079a0fd482289f1206e17640a040979c7a025c42387fd01823a3c05080928183092404b912510b23ef4801803d00621ae401c804f04a240bc1b6826d13e2087490940979f7a1814801803112364c6481782511d1d024e12480af000600d421092f9206d01163f5885510222542018cfbd0492069401c82450182370c0189003040e07b48228f79047e4d04306824b022225942c34031849203046e1803d012e3a3c71e81e300720a3c75a8fef01da068c0188943014221f4406881f0fda26cc022811f0125030e4928ee68183025c7478fbd1c7a0914023820503de00a48018f7904963ad404b8e8f1c7a0284124852b04660a3c817803912863fbc0d180ed0fd2205c060816b1971025e04b8dc31f7a281c12240978492030c71e803903c600f402780971a4e34ac7de8245049a3de40f881ed208a400c333860107f62af481b84490549030e01c81e3049200f4027809707fa41147de824503e22812059c133200502760cb8ee680d30ac45204039849205e47478fbd016602747bc819f009601a40f181ef03da07c46e19003208a00f414a85ef1c7a028401c903707f64ba4172865c80d305e4747804b1f7a01a48259319108e212c3fe88051036064c370903f01d6370c81f81791d1e02cc71e80e3014200a44a793c301860f34228911f0949064e0bc8e8f00d2412c30285471f7902760bc8e8f1f7a02cc71e80a103260a9c0e6809d17260e9c82281c71b86107c0c68ee6838f00a41ec90372202108497b409d83260a9c122824b205e05e47478fbd00d2412c0598d251a520834108820f039e400c8228dc301ca30c404e846705560aa40e3903707ba0f4c02085fb076222dc9e88cd6839b064c153827f0422073213fc17900d2511c1e68e3d1d1e412c0598b9f08a640fc075827e854f38f40bc8e8f1f7a01a482580b30dc227c481f8211074e0f341fe827f8652370a0c9c06920963ef405981e303261b844f8903f209e17041d3877f07fa400c1028dc28327078c7de80b303260e9c8228209040e370c8018b81083d064e122824b205e01a47de81790166511c0c9904f01d6370c1048205208a09c6801877f0b81064e1228069209605e474780b3207e039c229819318f608cc2988c49069e2d3a0e6c3cd00d227c48228fbd0166023c10681cf1b86400c61881c7838e0b84173898304e1071e785863105be352a034c069039a3de2034cee702f23a3c7de804b0886038412482451b8607bc03487ff224a071c129902f055a0a9c7f7828f200501a613f8443049238f40708dc300523ef40f781791d1e012c05988d500d20f342d8821b2006048475a444384fe181c4e28179016603941248245098e08742f78679079a0fec22182890ec6102c3868a008b4717ac4bd42a19f7a168c822427f9dce411413f8dc31f7a05e4747894b224a21640f880e111ae40fa13fcfbd02f23a3c4a5884b100a211c3fe81f11c7a092401480a1129e343c1e69037223e44020bcc5d71dce036c6e18e3d0052091481f8fbd02f240dc1eb827e82f33b9c06d8dc31c7a00a41228fbd02f20f3413f4179848a05e47738245049244042108e3d01b6370c81f8fbd140a1b8401481ef03ed09fe12682551ef2412c0f7896682f3095482540b384fe02cc150817884ff09fc81b80b31b86284482790450df23ef4825809d1d1e175e06f8ee684ff02cc0bc827f0543279c122427f914612842eb40b3816603ae0708ee6816718b40bc81a7114640fc382860d1e024d0481b82a11c7a09241228429006a00f4480824b049a08dc1ad858d04fe3a3c38680eb01663fba316c179039b093c122417991463de40e68dc302f240dc78090451f7a07c430186d50a8e28320bccf7902f241140e68dc31f7a18b474780db01ba255c122462d83e2176430181cd1b861b544a5884d117a18b41ea8687207d05e61248a111ef2228c7de82a51c7900e61c5828f02f23fbc75a80ed00725002152d03f07261b542148035209e1bd482581f703da400c14a8179235232c20fbd2f704de0014a33885c82f30a540bc904c839b07340f78fbc839b228c0fb81cd079a0a9481b85d7a2020922152c6d50b3a0f5c8228a11207d07de0148e3c839b012436a806d100e22f45059045121e07dc0e68f3f0bae413414a82930549282e7de896714152846380904e941b3a3c06d8ee69417412c37a904e9147228c6b34a09a22a4cb2503c1ef140b09347bc49b986de367244cc67506b513b627688988fa726e451f47c58fa61f1464987d10f8a33743e28b6518c230d420a84cd19a9097e186825e94033ad4826837b206d262e61c8c7f181a320c56f898b166d0ee60fd83b91e11278e3d989e293ff36cc6d684311a8d0df6024837c93fb028c6854997814a265a4fcc0a112691b5e36b908d21161b6c7f14935806624d24c9cd071e691b5e4c98fe70dae1b947f449f788260d1a14cc2f908160a0414c49f59f723bbc7df45c98b76))) (q (q (ReplayFast.packedGroup 6 0x1d465387cb006105ce1948075194e0aa40b98ca8854b24a48ea418586a2301a043c30b036a1fdc0c2829f046e15e203dc163246a021c03d4075950a01d41d34143994a438c5a14075950a01d435d8b4280eb01d49da8aee80eb14ac1948583054a32a403a8c1f06a21b540a187df1956292c1388c4304d235bc5ca84d713e5050e194858300ea307c2ba887f16860a9465490db236e328c20a8c4280eb01d420c8c4280eb01d45a1814d028648146554075950a0ca41b18ca5069e050c655857513ae0a94654807515de19ec23c847306da326a1b1d38f1509050e19483410f4e0e245a1852b0daa053487f89b702f625d41b185350956050a1c4c32906821e9c36a834f150a0e245778df1074f4e3c65243898a565154088818d12fa1f8c77543758d06000209bc375069e052c1a087950fb209a46f88cfb21ae21d409b88ae87030d3c33d436d8f62327a03dc07b071d0d5e08c902706ad0da60ca9455143d0d8e6528445137e327a1abc365066b0e044b2896e80331d044e38018865314ac63643078e820c2c00c42ab8caa273a0b9c419099a0aac65282ad02e62bbc6518c1f05be040c8ce86bb00c626d4172c64f04530c2c0e5c1b5045105ce1568c1f1686133418983510aee2bbc4ea89d91956328c284823b00260b7c2468271213623040a490d7039605ca158c36302a61c7c0b342ada76a2a12155c2a90aea300c65442a98ec62a146549197194a3d745a142a7a0863904214903a854b3d7465242a192e641720a1c52b20861f7c2958569030e167a03ac18d00ea050a13fc52b0fc6001a13bc14d02cd09c6084850905be4d8a0dbc6fb0dfa06da137cdbd08623522136c03d049108f614e8779052d07660a9943283a3102c3c341cd879215b20e3ce831d4a07c473a41bb846a090a0dbd03b1b920f5c82141a38a560cc4a434113829a044a078c38f01e1067e0a98388832f2bf45aa8b6918a104161a08104832714ac60b417f896e16fc1ab88d082f33f1c6cd83d91f850506809901d08620cd2085c7870f1a1d6420540ed89f64e044ca40eb9b96054c71740c3971e526458e40c182160092059c15103a102761e484f900ba185a039c6a51acd01c613b8342806314aca2a80310ad244cca2a8a1f21c6125c2c18a7d150a2a3451a8101012601c43a9851b152a2a4c1ca87fb149201cc1858a65122a0b7c80c40718b06125c87184cd012501be20987dc807343347e0400f907a192a000c00f00de0da4a2a80010072413c018c7d107950006000904b00e200c2049caa122d228d2048c52b0fb500c68178031001e00e4048904f0fb63b9c0c38cb902a61a8a048c09d001d00c601c8031001e1f54048902f1972522c2c1861b0466108c05e8717245a0004825824713d241142f7842681230004825807184a60912018c031001d01be01c804b8a5629f2007c52b001e3b9a017ca1f030228d2007cfbd005e060400781e3209e012c0378001209601c482287670122370c0f781fb040a3de41388f3e8123413401c869f01363c0481f83cd206e178c46c8e3c80e300e4075404b8002412c01c86f51f7a411410481f103fa02cc6e18f79047e3cfa017c00f209e00048258039033600bc37a8fbd01664112017c0390336003c8278a7d0fbe02d41348fbc801f00e452480390002412c827802f207e1be4007819b0fbe06ec3f0402f8072003c0cd806f209e119c0258307078e05fc017886e809700e4007819b00de413c000904b0dea411402587d3036e0ebc81b83d51509012e000904b209e1bd482286d50072066c08f83cd009601c45218a2f01223c2c6e14071879a047c01c93050122370c78580c7145611ac514404b83363ecc524400f830200e4038814d049208fc7bc803d048a3ef44e28e3d02d60004825800f043a411402582551d1d012e050804b224e252a007d417001e2432038c2491b8600e450f806f1d6a1abc090856f20062a5490c903709820a54826406f8002412c01c842101820f3406185731c7a000c40690e51092200c07680931e7e01c40cd81411b8601bc2f08e8f04b63de20a0c039047e3de4301910d007224948018fbd262e246c7478177205d01c60d283cd023e01c46e1803d00fa0e42076c0c3007203b40cd8fbd0167082410380b31b8503b601c81811f7a03ae124820903e2370c11f8f788187030c000904b209e411406080390ae600bc37a8a4514861d9c2648a952142231c47986eb08ce11cc8cd8a4081870004825904f208a1bd430380c103c61d9c2b980c30efe191c4e387df08261f3a061c7670dea1f8c87d85ed0ed503068278001209600e42b980c10a4e092487e823d0e861f8a060c6f9012f17746b340938066472a034c0331882000a018c1871dcd000600080691ef1000671e8093207e00c47de86e104de217442d88490ffa4c4c0008005015d01a60608e3d012640fc01882490d7200e474780a108a6227c7bc80691b863ef4370826f18ee2d02034c1a5007a083c03440938126370c71e8029048a3ef404b9003006214ac01c80c314760db4817824b04a23de4747932d237e21f2061c52b007229f404b90031dce14ac0498dc31f7a119c01882490d720db4916902f018627c41088f79265a0124423884b0ffa201471e803912a2254c747811f03b1030e7de809720060db481784671dce48b4827852b0126) (ReplayFast.packedGroup 6 0x299451a8a6f06121054550809b1529055e124941d048504461a08a6c80bf0b7c1a885030af649848508271076e12340098149118221c486b827b00bd00be025800f154600bc0af811106d21384189879506821eec0bb8b69029620bc43b88d3065a08ac2668a950abe0912005c2f9138e1a9c85e815717aa18ec00582810535055e2a684490362111c45c84cb086e152494b4111805e003c0af819b00962a8c26688c9152a2a740bd8157022105ee0258aa3005e133454a90a11186234c464871b28ca29ba088c11120d614ec18185230eb6185447e89ef25d2173c0e18985042d00be017815e82ef003c51a402f82ee287ca2a8a9d154205dc063802e82ef003c08f819b0832012c55187d30fa905663c987211109003e025800f1546056450f945522ca2a540bb8c05154105de39282f3153905660ac90e3153905660078aa314960ac4537400f94ca2a8c0bd8181030e287c025815915421324176800f06821382007c00f05ea401a0acc04b02f6061c1b28aa30eb60be40ac817706ae131a0bbcacd1f8105661b0804b02af0d045374139898e001a04dc74527c900e648191d4806f0efc03a400f806e00e4007815f0e36066c04d93e5152a055c89f8a1702da04e20abc04b0f7629241758919153904e628087630336064451b813919ae290c3b68a608273031c8af8a2104d228c204dc71b03364f9454a872514ba28ca007c039146a012c0079455143e518c270400fa8aa287c28780310b0600e4007834b0096186c04d8a2106e2288a04dc04b109e2992007c76328aa1d9c1888ffb006200e43a98153001e1a8c0484039a1c6012c09c8a1f14920bbc04d876300720c440078ffb099205649a44039827600e406ac57504ed00e60258a49027200dc38d8763099206b406c80d5037e0b4401c8f7a813729241b2929100961d8c09c87670696287c01b871b0136160c018861b04d2463417e409b86ca0c444e3876702d6401c25584c91f5a05b400085b90f3a1e6c14f81571d0a026c7b2824b047e3e5c4cb8da881371b040f783a9013636a20abc14d02ee44b209cc03722ca2a543928157154500de01b804b14920f4454f4037809600c401b813905ee06b42ba873922e6022454a80750546075452482eb0c4e20a4802900124461c042b18a8c854705b4148c575289a1efa0d6c763035a1f6a09cc0370062012c3b18a1f05da0a442648a490a76401c6988fc120a60a547a0803903fa07ec7bd90491b920b0c16281db0bd6196c09c90968523012c50f82ed006e10640188575149209dc0cd87bb1dca3b7477482bd052a1aca0d6c2eb05da291c5218a1f022e26dc5104037809628dc01b87a700621b543b1816d000209240df81c1052238a40d6895d08420d8c5b742918aea0a549ef41ad800238a47fe895c806f00c43b180370992414a01bc04b05c200c43b187dd06220a54148811f09923f047a08eb71fe200dc4d98821107e06b4151803903f641247bd93411b910b8617582e116f91f7601887630fb7132480347d5a1c628d23e9d455143e510455045198a3201d20c2c9c300e902260448166826f061409b47cf84aa090a3e5c5e712690c3e3508655012109d618789fc838f071c4d884291fa641cc13a8f86828327940a047bd843e0c42295c52b131501be295806e801f14ac00743318a560cc20c8c52b03210436295810c8eeb14ac3ba47bb8a5632e230fc52b0c3d1ec6295892c8ecf14ac41e40d98a560362257c52b095d1d6629589228ea714ac3dd40c38a56030a1cec52b07391d2e29588368e3f14ac64744b18a5612c2093c52b024d1c5e2958b88894714ac251470d8a564d92357c52b170d066e295819a8d4b14ac63a469f8a562cca346c52b18dd1a1e2958c7c8ccf14ac59a464b8a5631e231fc52b190918f62958c7e8c6314ac640462d8a561f8a302c52b191118062958c828bc714ac63945d78a562c422d8c52b1715167e2958b8c8adb14ac5c745478a562b922a1c52b15cd14d62958ae08a6314ac56545278a562ba228ec52b156d135e2958ad4899314ac3ee44c78a561f7a255c52b0fc1129629589c0892714ac649448b8a562cea22ec52b1671114e2958b22889b14ac59b444b8a562cf2222c52b167d110e2958aa8862314ac18843678a560d9a213c52b1921108e2958c86883f14ac61f43978a56303a053c397014e09121cbc48b072e1bec37785690b32139428e441da0ae0f5c82e43dd92f60a5a1cbd2710de2122c1cb845d09ca30dc0184397872e065401843d3850a258a1e5c63f210d0d1621b8344878f10dc4b243b58a3e27221d8c30b0b9502360468074875f06d417a829e8757102c85e43a7852a2c021c4c40500e906ae2dd81a50355022620e83ab071e02240ec886886db153c2a184930a9e150c226844b21fa23a21b1c56f0e9621ec0b34329876a1ef2156d23100e90aa650d86ff0b4d05ce1228243028717d435640758a5601d46538173194a515424b8aef1936050c15484a319510aa603a8ca702e6329486381951509050e0a1817382e60ab4577417382e6310c154814b0652524484d8b691956435c46090a127a6328c3a18c9a85530ca45a18a8503060aa457781731886430431e8c1f0aea292c65542a9a2ca328c2ab84fd0b12230c46982a9180a32a2154c32922ca328c0b98c4328c2055c655417382e6)) (q (ReplayFast.packedGroup 6 0xbfc29a427186a209c21b6c6a106d90df60f7837c8533173414c449594d23f02069c75b01a506b632a81ac84ef13f413b44918ab21cc2246c16d22a500ae014802a8913176c4e643cd879a14921d6c3cd07590ece1e683b288130f3432e4075881201d2200c40100e9100e201807487e70fcc03a43f587ea01d21d0c3a100e90e961d2807488df125403a4447891201d21fbc3f700e90216042807487d70fac03a43e987d201d21f3c3e700e910763288074881b193403a408f811e01d2203c63700e9101631d807487df0fbc03a43ff87fe01d21fec64700e90fee1fd807487f30ff403a43f187e201d21eec3f900e901e603c807480fb01f403a43db8a2601d21e1c3c300e90f061e0807487af147c03a40238eba008a1e2c9c50b0d034e08c80d287730d448ef909a816b184c05a4347a2c6003a05ac0b5068e2d7c66b811719bd02d605a8ce0868f2d7c9f784cd19ae02d41db8b07068e30c416f8a0f19c233441dc805e868f0edc58384cd19ae02d420c871f068e333c6f88c4e868f335c1db8b0727de428420c88c121ae2da462d40b5816a4fba0f8c3c50c8502d62ba91b716be186c05a8b0718b62da486b88c1095e428466840d59b82352406a82411b3235dc05886df14fd03566e082431b26352406a8d871b3207c449540d59b2619a46a480a3000e0f5c6798cf5048a3664990885310ae203c44383db1b8217fc36f86bf08a212ac26387630f6a1d041a38dc7045e18a499b80d487b706d42fb860d26aa147c3b88b7f1376131a1ebc5bb0b86069c0d281a91aee364c051932110a6439426f81e3097e16bc2d6433f84660cfa1e9c36f1c6636e413a8f9885070a0c49941f389d650ea0f4c65300e9079e03a849f001d007e00f81e71afe07cc79941e783ce07a21e8c49d00e90efe248807487731f6420a868e876f4ed400743a982360e421cec583101622b459884a318bd0e6612680e581ca003a1b8c22f049224848f69102836f101403a8371073206dc6cf439987aa0f6c6ce4371880a01d47ea8da107ae3f3a117d219045e1ac21b4d08b1bc60f6483a4361839e06d41ab846f04460a621abc2370485045631c864507ba0a7a05cc4b106d61a7a00dc75d007a005c00d828b01720a543fc855102290d161208506867312ac3e443079c16379c4a58dfe8607252458980c717350bfe581834115ad0bf679c8f3d1c0624dc79d42f7911a18f2179c52100e90bae121828f067d07960f2894718950b861b3824b05f20d1216ec35b071a0f4a168c40b090a1e82154c41d1ba10a8e6f08bbd1eb1082e4f1820b151e24ec6be429b8c16181c2314285877226ba13dc153067d09de2ab84c4847f230446288cd21ae3764447833b160e45ac26b92150885085e0df808a83ff2c6c1a08b0e83f30f646e741f78a8a131c39f834683d7358c74d83d91d4907563af82fe80c31b4c3078060836f3f341ec8fd48363410c7bd8e911f82412437492f4835b15bc2ee8166830f101c03a40f78aea154a03fc07f0dfe000437c8249001e1b5424d84a1220201d407b8109030e36646a48dbd04de00d40fb4187809203a47dd859d1f6d03a688a931280ff035400781b101d2089488092190a2601fc02085fb0276060e1de839081d306b400780d5027603940d881b70e0a138c2f98057048605b407481830daa08cc0c384c901861d8c7b8902d1c6a15c479b41c3899a132202bc041220248641de84e70a2614ec02b8390836f1bc433241b1881a1a847708244835b035424b81ad12f21adc0cac195001d06b632f800e833709242f8815681cf039c00740c98192003a0c8c6ff098d061e128824281c7038c0074181890a02420bdc60303d618ba0bbc77f19e103e67dc80f9040a3ffa0b1c4e9086e2ee20a4c14902c636640ff8f1a82c708140fc8d76829336a479581fb1f59051e7dc8fbb07aa3eda09ec1b7055104266e2903907b2411a07bcd871ee60f647bb40d5880a169c03a40bf894201d2049cf8b1caa3a8480f906f1eae02842f381e71269022635b88f0805f0c4c1ce400f801e3154017407b9ace06d44b5404b836a0c42018d1ed00e900be0178a3501aa003a017c02f14de2a744a0804b001e15d40188a650126287c0448aa1018e45cc09e816300f62a542908a49214201d41758627118a22fc965887a811300bc5378093143e00c4532804b153a003c86d8a952142230446290d7230a22bc26e800f21b62a541818523153a15d439c8741217a0224391861900ea1744546409382d6047c0cd815e8063012c54e8941001e33f418490d7154223048508a950e4e12ba017c04b001e160c01894550c36287c3ea816b1a2a25045378b6921ae22240178a6522d6292418381b50126026e32a8248805f515450f804b0b0600c430d800f17fe2a8419c882d00c623d2007c02f14ca012c04d82df1546003c51a88df14de054c4a180bf152a017c26d8a9c817f133489c8d6715423304405409b805e012c0078aa3143e026c0bb8a65128228d4084830906a22a84266830d1ade2a5454684fd2142498448288c10a6e051c0a490d710d6524c05d80bf0e36173c14f829b14920704139828505ba45ac1578a9f038a225205fc4cd152a24fc4a188850986226c33f8a9f07260e6403a80f7123e207454980bf0b5105de50f94551539026e50f9455153a287c017804b001e) (ReplayFast.packedGroup 6 0x29e05380b481cf0334073433b8b6616dc4b743378466002a056c4b90a92152c056802485f71bf4306830485cb19f434b8677070e10cc2e5839508090256087809484ef146c1e8840d0e161c2433786cb08161e145f1827709090b8e1e08074856f1bcc2fa8441045e4bba152c4e909ea100213ec607060909e606880e684ef17cc200422391de1baa0f4c70b016906b618e800a82cb19ac04c41418c1a00f49a081a715c6092c11a83c70789048e20c800a824309f4005411f891e02d207fc6490e0a02d207ac337001501ee1868ab300cb002c03282b723ae01ec59282f9093e2c4c174814080f7019413b839311361c6c85088c51bb213fc03d812300ce06b458e407b80161dac2c182db05d201ec0a48b1b022219f4224849b0271019685088c30c66019416d82e905be048407a807b163903d616d80ff01ea127c58940f585b612ec1ca855d243226e46de406581ea42844618633118a002c0af811f05f2127c0a0895b12b22c4c23a83950aba0f8421e901301be01920a0d0a1118a461427f806707c6242c6d480b509ba1d541a084351691047e85088c51bb2461427f811f00ce242c19d84dd086a2c9208fd0a1118618cc08f8b7d061603fa08fc00b054a0b9458e40ff964a267c5be40f58016015c05a82a507c603d426b8b7c81eb127c58e4057893623e2005c4df093a05941ce815f032a316428481e90282155c85088c5230a107c005806707c6242c13c80b509ba10d4595836d1acd004e01b84470805002e17d815f032a050426f8c5902ca07a407f90a10aae047c1eb80130eb60be4171853d134a26a44d38279118618cc284800b188e015c05a826908f203d406f8fb080af103405f83890f66015c072401380263022005c3d7001e002a0a0c39d18a503fe1ce8c53023e07a40af839d093a065462c806309861d6c09d80db01c2137c28485572142467413c88c3118a03fc26e8633230a513429e853b27da0be445c8223165610d41eb808500f20b8c27c84db072200941e081411132360a111c53b0a7a14cc265866a83d3137c0b282e9083d05965c2811f061605943a087a882cb2e140b2857303d2020c03b813b072107a65c28165023e2e140d6c30b00f7127c03d416582760ee462c84df03d2143408f84cd14b2162446186330616004c0da81ad0aba30041118164835b047c0d68164845315a40ca834c83d3047c0f4808f0451138e20680b489471014251400b8ae6133429d800a80cb01940908e2d1d1225440508a531019132ea5c87830e36177c14f44c38026137c6008c2916410e76266811e835b004c08f8bfd1336088a009c41f035a047c2618012835b137c0d6841e865710041b88074823f138c62c832b09be047c630849d09960e72271cc5f1eba0bea22ac70f077f020c03b839086570cac0af4185877e0612195c49d032a0cac62c43e380ce115423d8625118a46146ec83e313010c060f48301039e023c11344e18b42166c2b38090869b14641a644df876e2b6a195c32b1661136e90c89e116dd135e185807a8997065424c89aa898b1b5409c40f5a14223146ec855709fa459c13c8e19177e39e407a80f3097a011c86a44c3832a431a19ac2f906ca046419a44bf85ca02d225ac0bf071112c605f80b4861300dc23182ab8d9a02d2138c6d508f618941828fd4812b0f0c27c4013876e0aac62c857705f60d4418484cd09622b644d189a118a20b7c284801304e212d404a90a089630bec1848c590eaa040c56d430998b20c2462f42ab876e31641558ada856f13f415b4223836a088c12182490cea0a6424044a38782100224fc1b504410ee60ca815e869b079c2cd41ad820606b20b2c1b502ca055a0d6c15f032a3162081c34d016a0a942848103035a0bec009835106122414031916b093e0ee462e449f8aea059c0a2926118a50bee24e8b30835b02d424e82a505be15bc251849f09622cac0d6800f05f6436c59644b18a124b3446290db165a1d4430e83db2215128e2b780b5054a14240b38145213a435c46092cd08aa0f6c9c083a1188d0ee60438b82869b0a94155c49d166226a41dc805f0ade314a152c4a30a1202d416f8103054a004c0948dd9118a47542c484550aaa04ec1558079010a0e42155c46701ca034425842a5894602d403182ab0b0612742ba82a5069a12c48ea88c5095622fc0b389dd0e36428c5b144b18aea127409d846708e611e40728b45019219544768390869b127403180d101ca119c22391d5118a22fc9048b62854b127403182ab054a2d4406880e5088e019c25842a5869a11cc15282690963021c58e42aba42a0e0486b846708e611e446080e50d0203442aa81670a9e0aac65744a3949602d4251801304e20c241c0806304d2119c23980e501a2331c0438ba28947292c24e8b6489430344072449f893a2cba237c3d7006e01d205ac49d0169002ea5c871b0015117e01b845e801f11bc0074447888e003a042c085001d02fe05f800e811f023c007407980f2003a046c08d001d126e24d800e8933126400744838906003a247c48f001d037e06f800e81bb037400740e181c2003a041c083001d0346068800e819b0334007418d831a003a03bc077001d06260c4800e818b031400740db81b6003a24ec6bb001d07fe2b08da680f735bc03d4197832e18020a4c1ff0bad03e607c814885ff)))) (q (q (q (ReplayFast.packedGroup 6 0x81446042238bfa475455c4205a1ae2c742b68b691581076658a80c71741068e00a816907e20fd41f383f3017e003c08d8c55093a068c3a989090186082c68088d1063e253468e41a3802a05a41f883f507ce0fcc05f844701be003c08d8c55093a09242f9867d0d2e04ec121846707260814129824b06ce2344112843b03a6185c2b5418f849217cc0ab90db075905a60b4801511d20924121813b0be619d404f83ad007e15bc0af816701be153c0c78157266e436c0f8873710f5063e0af80df0ade46dc0b3813b068e005412482430cea17cc33e88e9093a119c1c9848f0e7a1bcc37f81a3031e0f9411284cd03a7252418185590b16230c45484911749063e0ec82970e76133424081d3031d07664bd871303b607620d1c243053e0a7419881a30ea608167a48e4b1d2a418c6e880a1094d075600a83ad0cb209220c7c1db062105a609f85f308820eb40ca8168827f0054124411b849217cc0ab410f883e27d437486e1208d022634a807d8f9202d2020cd391a3e1b8469f4017802e0e4200ac089243200542fd8041013e01f40449219002a17ec02081a5077a043c1c8407d834a01f41c78a18802b022421e801481d324cc00540a98df6264200ac089243217ec020809f07b608bc0da81a507260ef424e90ef0e3646dc0af8391032a01e400a8303129202a42ac8195093a119c05f858b016a09fc46181491152234c660872d17610056044921902be06542fd8041077a46dc00581a50722027c1ed90ef0e760a4c9f5822f036a14ec29e84c901d2046c0ea835b002a08dc24a4015811248649f585fb0082027c1ed90ef05260ef48db800b034a0e4403c853d0a760f0c08d84f9027e00540f68205042e363a09fc0031fda401c7da81ef062a3dbc166901081d317ec020809f00f21d9c06480031f6a03941048469204102a606480e4811302a424c8195011102a605481a5008217ec1de80e9044611040d2823101c903a605486a1088210fc32a8241093a0edc6b780410bf606941d98d67099a0e3c0da84090c5a02d400580c901ae039402981b101d20b6c14787f108f611c417f8b4d0c964f2c66240e9881218b405a813f031e3f74074907f06de1c5c2d8418f88f611c417f8b9d05de330a09fc3c7203d02a624e85fb0082057c1db8d6f036a069412280970936003c07080df016a0ecc6b38743099a0e3c054862d08121b5c1278253130e1a2c09f8355031e030c3b388e0856f1e2c1f484f884bb0a5423e4259890a132209fc2951af5043e02085fb05e6043c89a8295027d08c60648390844701e41c840e980f2014c312901a804f19841184003844636446a38003016a365c0748db3048235d40138db104161ba42ed815f126a36bc06f80a11ab1009e6a382231b2203a46d982411aea365c00180b5004e36d43708daf1b7209646db85e5269e356406f8d6c84b317a43dc877702ae126431640e99b2e000c05a86db0dca36d40138db08007351c1118d910daa03a41208db304b2000c4068813101e239c978825d056e36c41aa82270baa18ac3b1849d02be065402b8302856f1b5412c82231b2203a41208db31a8e000c40988e725e2202445d80271b6a198c35e425d844636446dc825d0e020e6212ecd4704b2000c40988e70446364407482411b6636e46cb8db10baa2b446da86f9073109661118d9101d209046d98d47084210b44ff8daf0bf6010404f80be81d303a412c829681d309246ba8d970daa351c6c2914d1b721bec3788db11b6a176c0748005126909661118d91049219d46a38d750066365c12c8841102221f41268d5884b3351c01988e3126236c46db860d0b45088e11582230486069412285f504ba184415b800b071a096419e42b7889236a212ec22b048a351c1118027048636c46cb83551b0a057c6dc86f1016a1ba46d782b701be36b46ac87ad2695067e0cf800a844736d46a380a32642215440884bd1ac9009e6cb8d47044636cc1228249004e10d46d740278bde36a430386f704aa356405082531b560dac12e802708d220446d6885f090e09ac0f1830484bb10840078003060a20440f191bc8447351c24f82230646356412a84b91b22090c220825d014636b438e83168647127c377866f0646120c09543239a8e088c001880921f22034875884921ca028424f86ef0bd2181c1918d91048611a41188dad0b4a16ac01a839b060a078c10893171b090c8e2f486ef06464bba111c49f0dde02d42f4867d1a8e1ae421092ef09723564013880d21ca088c191c9991aea00cc4988db70f7236e2111cd470842009c40490f90142119c6d4861919da33bc6c88243119611a41188323064a36b4336842f044512e624f8d4704aa090c12e831710aa20446a380271ab209546c88243014611a405780351b59009e9a5887d1b5a009c8e1449f893e039218bcdab1b5209046c883171195127e33786ef01a204aa21ac6e7086a02d2224c31704b236aa21ac6f51b7107860d3838f03c2022c6c1816688330934072824f0832090407f4419807a17bc9a08a63011506b67c78fb91f52067c0d643279b760f6481440f5864e106407a441f93ea40f436f9040883326b418b83151f290f463d58688878f40843748fb4873b0954072436d8a3214441d942f385e6145c1d9434d82c213e213bc7d104ed0b469b382d0867f04ec3558969067d) (ReplayFast.packedGroup 6 0x5a027c7090169010605f80ff02d2185c1e0822f013d007e05f800301fe00340f18169002a0d5c00f8d1711a20804020804f06220bcc098805b096613b43b781aa80b713e41f593af013e03441e7404f802a000c006801f11a202fc0b48357009a12dc121805b04ce013c011405b802a000c006820111a2345c05f80ff02d208bc5b7809f07b60fac15f404d82760d6a020c16914f60b043ae898f06b5007e05f800d03c605a400a8357034e0d6c00f875d29024cfc072401f802a02fc0068003003e14ec05a816906ae069c1ad84b701fe078c020836d16fe1f24048830f08261ee41b887190576082a020c3390169007e05f800301fe1a840b48b6f013e0f6c00a8357034e05fc1ad4003801a078c05f8169002a0d5c00f804d008201d47808b6f013e12cc02d8003034e0d6c38a806f09e21d840b18cd3046a4d54123406f8966078c29d81b28007078c1f483f7002a0d5c67483e519d62714123835b00de08d400184f904b21c4497187c0800733a427b843700060254060400383c61d9c18882850005016e02680bf02d201d404f8f0100b501d6020800d03c6005403a8529081101d600a8041001a078c05f816900ea14a432b407587f6016e00a8041003e0034306840709560f92020c015001a02fc0b4804d00b601d402083e50eee01fc8a883b280ff02fc0b4804d00b604ec00a8041001a007c03a83e50eee101420689f7098d010605f8169001a013402d8075002a0d5c09d8485048608d41da81e307f64ba4259807f06b618d402081650cd603044394041816a3424386804080ff16fc294830480eb00541ab813b04860ed405f860d049a0d6c07292e90e6635ea02dc04d017e05a41da800d03c600541ab8f0116de027c2598405081a016c0d3848506b61ccc03a80b50efe1d84020878e80eb069c0f1801519ce0adc0dd816280b7013405f816916de3c04006801507ca1ddc8a8404d803e003405f8015007e0a5c12483e50df612ac4538cf0803f02fc0b4801506ae013402d91e1003e092403a83a504ee1ab203ac075031e12b41d640758a3605dc8d1401f80b6146c05f8169003e027c1d991a30eee4dda00fc05b017e478400a8169009a09dc0ab83e900b6146c00a8357017e05a400681e3009a12142be840506b612dc27c8277016a0fec12191a3046a08cc3bf838502c610dc00f8f2f06ce1d4c370915480b7005400681e300b6125c2b28409030a0c3c124405b80ea003400a807f00b602220b0c26704c608d4119843706cd022605f800d03c610241fb819509c101fe7808a5080fb101c05a4075802a02fc00681e302d2195c594849700ea244c5b7829707c901d600681e3017e05a400a865700b71bec124404d8352090a006c0bf010e003400bc70900f9003600a8357017e05a41578017131e098404380ff02c213b404487490456099c006848d0d4201341eb85150759013600a8357090a002c05d80bf0a7608f43e18273030600fc112807f018613340a481d5029605c4171882f075621dc19787c4801b03fc0058267131e05a426681d301860134006804f00b60ecc1da8074809b057c05a82cd05de19548f083ad08de2ebc026847908e62e5a026c04d1efa39144e5905885df065426342cd807e060a0e9c225007e0ecc0474161817e021c07f815f02c205b43848181832a13220b0c0b50f920654255408781120abc00b874904ce263c05f8169002a0d5c12480c90302058429d815f0a7a060c0ca818d01b6074c2668087075a030c04d86a1098e0b3405a41d3802209241fb83e9074a103420284f902ae26ec08e4161802a02fc0b482af002e263c13387490112032406882490cfa057c0ca80db030605840e98639016a12ac3878753059b419c7e586e120b9074e0ca8393059a0e9420381d30606252423c80b4859b0654204805703a6070e18184751291058605f8169002e263c15782670192060c0af80db032a00541ab874901120604068824902c2070c16683a505de1c3c32b42ef82da107437d80c306062ecc8188cc102910b3638787b683871d4c0af819501b6063429e853b017e05a4008811d09f20fdc1e692d706c6070c36a90671ba23e145048fca82c305841f44181890a072438a92d081130abc00b80cd04cd005e1578017002a0d5c1288015048606a405f8169007e4ba41de83b316de03fc27683dd01361a84044857d0b3206040fbc66b072102262638088802f094401f856f002a06ec05f816906ae04ec00b802503ee027c03c41f78276005412480bf02d2026c35081f71226060446d41f7802a09243508051007e02fc03b81f701120b2626684aa83ef02d41d084b3017e05a4182840910e607dc0204251817e0054121825101c90abe00a80bf04620a5e01f828d8732090a118c1a7017e05a400a83bd048609341c8805301c908be187808884470d2c061838d017905a62f985ed01fd02fe0b481e7017d017602e82c91b1507161a08374834719bc20d417f8e7643ba05fc15f002a09240b480bf001e046c0d187b90f6a111c12183f307ea0fc42338233095604ec12485f30d2e172c12180ab016a12740c6822f04460714680881502fe16fc0ed828d053905fe34b84850b960d6c2c282bb02fd088e12485f30d2e0ec20e2c0c3175e088c460886b053a071416d827305760abc5be422f801623441128baf0446)) (q (ReplayFast.packedGroup 6 0x15b20dcc24f04a608d41d14183801a1d9c4a483030306113c2ac820521de230442841a59ece3a1c7d792f52019042e00a810b0b6606e42fc90c90649042e00a810b0b9643243c585bd09e626f40c3410b8e8200540858389030e13cc1e086910f1606d40ae8579046e091400780e304ae4922085c00d002a06941078053064e0cbc2de801f0c22042c25880e10d860ad2197c20f007a014c1938735052600540d289bd08160acc3ad82370f1a02240f3831f2292095c0f043278b964324411432582ba4cfc0c34323866e090a18fc51908010c4e36a89fa81371b54189809a84fb1b5413e401d8daa0072164c6d50591046e36a811a80f70c4c03d400b867e002a182c6d506090c5e36a933685070a0c00540b5866a02d2168c2d100150196189806482070c4c36a8102861f0cec05a42ff8daa4b5a17dc6d508110bce25a80b485bb0b74005427b84f6002a175c2eb0015045608a80b483371b540cd40b9862602e2170c31305c1055e36a815682e71b540b942ef868a02d209ec13d0169065e189819684ff1b5413f42b18562002a0a1c6d502850b8e189852a81d703ac00542cd816a0c4c3e242c18daa1702086c31302190afe36a85c88577119405a40818102002a05bc0b701690ade48080b4856725bc05a42af8daa12ba151c6a901690a5e3fa800a851b133c05a42858b8e002a13bc00b10da02d20b6c16d016909ce36a88dc84c30c4c52f42598a5a002a123c3130ea5030e18980c2847f218c00542399032002a119c6d519ed08c65f280b4845f2f3405a42219122002a105c6d50da507e636a911883cb120405a41e38daa32820eec7550169075636a899083a7512400541b388ae002a0d5c6d52835069e8db800a83233154005418f8daa1e5a0c2c6d50b8902f605e800a8307467c005417f8d56002a0adc15b001505e689b800a82ef0e3400541758f46002a0b8c79f001505a634980b482c71f4405a41538e0202d20a4c6f5016904e637980b482631bc405a412b8dde02d208ec6c70169044e32780b482131b2c05a40ef8c6a02d2073c7070169035632c80b4819b190405a40c18dfa02d2059c6fb016902460a9800a81131b54263407f8daa12aa039c35f001501be189836680c3087412440599aae39ec1ec8e7e808706fc021405587fa1212007c597032100360af80910112003405f818d093a037c0708055093602d4241800f0932119c2108061048601cc119800b00de01fc82a824b00b101fe312807f0dbe39340348f4c80ff38740348f1e80df092433e80b5016618941ec807f04960894037805706820354084407f80fe05e2059c059049602540bc4059849219f411288d100de015c1a081091b8238ec7bb80591d1902566e68e471d263d1c05081fb0f9501fe36f81f880e7003403082490cfa090c04480bf031a12740708055093602d4241800f0932119c127822511a208cc129800b012a01bc1a0805680c3003405f8073001a15cc09d80df01c2120c24d8699048202cc46e87d707221dd4045843700c2098a037c07f0c4a01bc55f407580ea01be0378b1a8137002c972823f0a6237c422940979fa636941ec8fe2812b0c9c8164091801a02fc32a80728113127400680e100aa126c00784990112026c1218233012224243a940918466092424e80e1016a030c312819105450226048800d017e0222048c00d0fde0d2c06f849b0906237202ac055036a01542f7800d017e126c007815f060a09f406f860d04c60226120807280df19ec5d640578bae02543574055893a015430c800d093602d424c8483001e119c12482430cfa17a4119800b00ae01bc0af82fb031a038406f8267069601fc0448505022229b40488149012b37c428e409183220f92044c34b001602d404486af08ba192c29a935f10660aca044c00b068204e203fc07f175a18145818cc504d21434450407fa5ca2fec46090d700ea4d7c862844a80eb2afc134854280df015c0068243046609242f485730936003c03792d70c1a127409d845502be0d9c06f826680df01bc0f1800d048608cc124849d00aa1264210819104421d4c1b38e4b00d23d22037c00d00b703840af4057801a1fbc241849b0255015600680bf0936003c3b586550e8209240da840880a338d4816902b126e40a2026c2390015010649e8fe2801b00343c140239d2a418c725905d12fe415a00ec607043a0c12006c01d02be06540118057012e1a7433780b50276127421f8015048614ec6b782530016095412780e50a6600fc06b805500f201dc02883b3095212ac204800d0706030c82e400d88e211ec00681e51739008e0018782804319ac3e180e4803f0f5c251400d8c96044c1a78b4c800702fc00a800d0006007c01f829711a1007e29d80bf000605a400a83570462007c09d84ec803f02fc00a8357003e01040118169076a19ac010402382d204ec24240218042003405f804102d2007c1da81e300b613e41e083b3068e0262010c015000600341188201008202fc0b4801f076a0d5c27a84f700a2185c0378021009a0afc121802304cd00860988051023a0084077840b053901be066826702ea039a020c0bf0006003400a828d11a1007e05f800302d2003400f801506ae01040ee85c3030501060f180bf002a2344100804101fe01d42e181690ebe01bca2a831080eb19541b8406f84b2) (ReplayFast.packedGroup 6 0xbe400f81310045007e00680db003604ec070801100420104493812305f214ec0b1875b03ba03fc490804b0b6616f400f81db1c62185c05a836104c6041c27684f504820d2c567818d116a01440278147293a0bf2028c0570b3d013e1a08bb48097036c00d813b01c20044010804101fe012c1218263268e00f40e7930102d20eaa025c01b02760044120867505320792020c75b027602cc0a480ef0efe0924122826d047e050411a80d305660b8413340218276008407784e3019a044c02080e702d20be405b840b06b627bc14c809904824d1a020c2f90256008e122826d037100860278581023a042420540118276038400d80db00220c3c0118243048a1fdc146816900420424118812b00a20742011c00d0036004409d80e101b60cdc11b808d093a1334037903120ba3a5472580231e0203bc9a090570816099c9a5842920d204ac409906511ce0f42011c00d03d224840114011803601043bf87730266038406d804b0022092407f8109078a0146a26825c80230cdc098824100060044109809e8023027c029933f0b7e007c04c8011224208f2025c243048a086409880208083006c06d80e1008204c402580e101b6006c0208169026202cc33e8241066e027c125800d0276027c0498795011a000c0b1829f0e36102c3a2801f0642210c3d7891d17e222cc0ae805108c60d0434392e705ee1a3204fc26701171274037404181b6006c0208249048a09b419b80930116052407784e30efa1dc410e93410a760f1413384b7013e01ba045c13b01c2006c1228337011a08dc124801501fe0bbc084824f00a20704205848504be06d40c186c90f56022a049c49d0599022e83081f51f05010609d80e10036036c0208249048a09b419b8235011a022c049814901de138c3be8771268214ec1e28267096e0b8404fc18902c9024e122824901fe0bbc12781a48117044c10782ef03490106070801b01b602cc0988003093a010419b804b8486098c107802080830234037900b1c56402449b900c8043000c09d828d0486098c9a3803d137a057405693010a76007c09681648037036c07080ab003605b401081550096022c0c0901f1c66010480c408b801a00540018f010486094c12783230402030a020ce8b01423ed449b80350852408497b812b268232f457182628043065424e80210f6100fe0d4848a8043003424e80210266048c00d816d0cfa00fc4ca8a3902221d3a01fc00d004204cc05580d9093a006c0b684c9007e048c16d80d50276036c070856f289a0e449ec80790462027c2c6804f235203b41a586190e36024a01fc00d01160084099812305b6006c0b680db01c200f401f808504860104084826706960d94198829d0e362b0c9ba84c901da013c30c87b10127024c26a8911111e0dcc51c83410e9d024e0068093143a32ec5848b6108ea19ea049c00d06820eec1538cb28083003401e8243010a00fc04580ab0246006c06a816d0276036c07081e50f6e1d74140810d04ce0b6409881190362008c020831504460dac05c81c71fe9022e0108133015614ec00d80d502da04ec06d80e100a6076c1618989058a079425b80930116026401e8243049e013c26480a70b2a0d32045c2bd010a048c0ca808b099208d407a40938f6e02141ff81b28043006c06a8169015604ec06d802102560724049826504ce08d40ed81e50f6e02142c6843705160b4a049c00d003605a409d80d50042072409580ab02da02a4780836501260b2c0ed81e50f6e12dc1ff83ef0a7613e2049c01b01b6098c120800d0156036c0708195012606f4181894902b611ac18481d8837b06f44c98fb4837b33fc79481ed1e2d056e00681c28043006c0b680ab01b603840ad82770042090c086c2530379008603980d5027600f4120801504c614ec11884b70eba0a04a1182d50042043404c82a484ef02ac06d80530496076c121803d03c1056e00d80d502d204ec06d815b00a6076c0f28277007a090413282dd050204c407a4277803605b40708243049e06f60c0804e82b7006c06a813b01b6099c16782810461006e09d8249048a09b40ad810904a6093c00d8235086e06f416b875d056506f609d828f05661d744e9404b82660c4200dc0ab02aa036c0ad810900360914127825304920cdc025808d034905560c68766809704cc025408d893a091a00dc00d048a093c129826d049204ec78085ef05121edc19b8235011a01e401281550036091c3de8767201e40244338e2a82b7092405580e101ce0adc0ad41b380f20fbc05684f882b7091412480e101fe08dc19b826d0276036c24e819508321324133816100de07241d38115a89a16e2055c0e10156045403080fe822b02ac070816d032a13240b4804f043e087408a40ab836a00340ad80ab010601dc047813b01b603841248243026204ac129823501aa009404f8155048e008a0adc15b049204ac985415b843a1c0a055c32301c2036c15a82ab0212047403b813b0106056c10e80ab048a17d416e40ab801a09dc09d8241015607a4264857d0b2206f40d942b58646087410780ff0482098a12bc25703ba124a12bc1950351081629f8390835305ac3d840c38256069424e80c28307093c1298109023a06a40c1847f08161d9c167844f05020a4c4bd874d27ea09220c1c15f049e094c4f7849d032a060c0dc8b7d082e))) (q (q (ReplayFast.packedGroup 6 0x25dc6ab813f81be057a03ec0330002020c00280a102f604fc06e807c827f39f41268f5e8107176c9a6407d81c2399201bc7b9033500060418001006e19d4120807d039e387478f85db269e39ec06d8ed080fb00dc120808300fa119c1ce8e251e4a368c03fc4a7000a20aa01bc083000201fc09f8fd08003000403f80830bb20f5446c8e2280030f542ec808300fa23647128083048217641ea80370726119c30c81ab000100de7138f2900662272000c3d50726119c30c825503a200dc086800083a3020c713897f1d0500de01b831f004906ae0e881ab063e0f5c01141d1878200dc00041cf834a17cc06041cda63624d20e4c569032a0882083c5f3020e03b415640bd82e202f2000c313000101d603a80008137026c00041c784fa000200ec01d00010716164800082370714000400d801a046c00041c38db200020dfc305000106f6000800d062d043e0878000837309c400041b387c60002081c103000106c600683ac8357003419541a985fe00020d3c2fb00010696006837083370004006819a82b305640004157800200340ab4173801a05cc0004197898a000209bc1370001063e13f800082870004006814283171d1c0004189858200020c2c00d13bd060e000800d057d0606006948882df00341ac416d8bfa00020b4c2af00010596442800082c709cc0004161801a28720adc00d11590556006894882a700345f44149801a1d2a0a3cc4d000105061bc8000827b0004006823282732dd4000413384160002098ca83000104b6006880a8257000400681f882531344000411f801a078c000411da2d6000208cc001001a0752089c00d295504464168000821b000400681aa821300349f54107831e0002082c00d030a000207fc00d1ab903e6812800081eb1a6c00040f1801a3c02077d1a5000103b6000800d2621039e285800081b31b7c00040d58c460002069c269000103360068c2281931b9400040c58db60002061c6830001030600687e5000102ee0068b4a8173003435240b7801a2bc205ac00d196502ce0068cb6815b003459240ab801a32c2054c00d168d029e0068af2813f00344af4099801a27aa049c46d0001022623b800081071ba4000407f8dc6000203ec6dd000101ee23c800080ef1bac00040678c4a0002032c6210001015e23d800080a700342f1404f801a32fa025c00d1731010e0068b128083003455c403f801a2bd2017c00d155500960448000804701fc00040218dda000200dc71b075d0006000815e8023006c22e400b89124d3a000c0010122004419b813b0042091412181bf004a039409c80c1034e0cdc12181bf027615041418d830046002a012c0c501920e441418024804301340b4824480370034027868c800306540109445001a008401f879502760c3c0088195031a12741a0802f099a006c1d6813d04920914000822b02960d3c1968879106a2da4582402f801a00fc1a08021002206540c6849d17d200bc422943d05d20b7c4a4870f185500be010849d032a2d72010c03f0f4e00440ca818d093a00bc1a0804100861424088867d0492005401082f30992286a021cab3001a277c0a5834f020a1f640b7898d05b624742b791471ab9010600683410f2a04ec187849d097e133400d83ad0a0a04f4a2f8111048a230411590d710ea0104021814b069e0cb2021c00d027a2aac5528aad08ea280c03d80f902a6062a020c00d00962da458b8cb100ce09ba017c00d007e04ec1878011031a127402084bf099a006c1d6850528be230446188c521ae18cc8c28dd90a4e00bc34f85d7089a11d40338395111a3674092820707c100be00687950296516c6f880bb01ca047c352863f0ed200ba020c18d093a010422180c70a8d01060ca81a9001a00fc0ca850928be23146ec88bf118622a4460849d0c3e156c008848b008212c407280bb01a2199c22c86b90006008417940418aee11d441385d70e1e06d4229824905ce25548f38ecb0cfa0f642978432807f0034008813b032a063424e803f0082095c221869f0896156415d82a3091600540da80210bae209c1794041807e04ec0088195031a127402982bb054601041b18015036a15644ca80210b120bcc46090d700862acc5b188271639014e01f8011031a1274029805716ca00345b480c721ae302c65d40579562031c5844053801a12742668a59003614142c488c121ae065c586804b96d2019200dc4b10096006c072403f801a004409d8195031a127401f805316b62c0c50e814b069e04045b484bf099a20c45d68ccd1bb20ba42818981228204a402584e3041207ec00a82511e8d014e006813b032a127415d8a38807f0034346845d0c0a1f9c15d803e80a3018c24e8b1b011e020c03b81b508ea0e3c50c8b55072a157416d83e0809f1f9c2114001801a04f40008b47036a2abc13780671631012e27182f28087031c5b48b0a808300340ee880a8047009464b868b039900860088021096201f409d80e5056603140648043004a0a1c07884e909ea100a010c011093a04ec01080b30182039406280c9008600949f6808d00de0aa2010c13b061e063424e801111da09141248235036a1edc084860b0c1a182401080df09de099c29d816100de13e41d391a90799008609d822f01ca03241c792050991007e2ba8970803700543e780028023038400d80110042) (ReplayFast.packedGroup 6 0x408c803834100b634840da8065023e05d4339809111262faa032c7a70012003400880550992030c81190070682016c8108065011e072a02dc4c90232408406a82b102a9015602a8011001a1e9c24e8b59076e054c0a382df05d230ac5d581b503360a5a02ac011001a0bb43f3849d076e2aba008c055001b00340988011084d003600680090f4e132402d80c30f4e02446608f03227204143b280cb0231016e213800d02da2334447801100b60d4408e82391765016e0918c330023045c006c49d0ac201ec0068b6b1186234c00480c30f4e00443ca80f50f5e1c6c093856f01fd00462228091001a00243d384c9066e090c0c193311db2005c0b980150bea063408681750ce6067c040889305261b147598b56801b12745b140098f4e014c3d3800905621324008800d084e1e9c01482db0c7e158403d8b6b118a22fc0ac8725240e414c3a8807102be3fe4063812108a500363d380292352042400640098f4e014c014805b00121c9421340098f4e00a42648053001201f402d849d024e33040af407d8ac20b6c877856f07b6022402a8b6b01ce2312004c4230c6201ec8d480bf0011016e3ca856101861ebc48b891d17e2016c03d8a2d24c62dac27d90ef0c6101a624e805300d101b6123806f1de101a603d84cd061a0be4171879502ca05641858763001202fc2b6824700de026c82b837b1d71016e86b805b072e127490a845c80b70be402ac49d0021014e01280530682046c098805506fe022c8184055804a0be417a811920922ebc06a8cda80a7009404883370306005c0bf82eb021a05da024c0b102ae090c12485d3000238ec74689f91e7900ee2f980ed000500b67138f931d623f4c051821521da12f2014c2950335007e2f880c0803b17a433780ed0c0e15d409a83290351005e1228249002a222c41280170316393c83a80c520ee09541f6801d1d36239422880a102fa254200bc249002a280c412888b048a04ec00b8e59019203140618e571cb617bc3038289003e00742238395038e06a410d93a108b60dbc300401d8c0e19e409940178492005447f88251116091409d8035086222c40af80df01c23a9c4728951008e20344248803002e422c1b4820900d9005e69e85ef002e3e34306818914c606fc11b83d700aa085c5dc401783de4c4c2f081c72121002600280e51caa377c7ee80290012003c7ab824303f6000433a907f023e1e9c00b906f0486095404340178692410a007cddf04823e8c05189fd101a202442490f906fa4c847c5825b2109002600280e5048a09540e1400580b600240028249052a00541e5839f104a014a004c05b1caa00140af80db1d42002483f80f120de00d49a5880d1012439487c800f048251b47ab400f9caa090c7d188cb051e1fc2004c6190002005c121866f052a4f8c0a140059fba395400282490386420c00a80c920de41fc43385ef0039001609d800501ba3a82002d01f1caa00147ab8907125d001672a80a11fba005412085f520de3e8c9a58809102243e442f9321119609ac84287f1040e03b4149907f026a1ca2000c07d0bb601640fe800513f2036400080091c7e38e405f8e37033a20e4892894b049e3842004c00500b201f40fe85db00024d3c0d788391076449442d894b00124c8c129824f1c2500260fe85db035e2104402934f01b2394c05f8e4d0076002407083331a9d002606c8dfc800b001402d8008800b002405f805900fa07f406c813f0106001400783d913b620e4892824f119e39ca007c009000a04fc07180bf00b218640f58241006e019403e81fd0bb635046ad8d6111c620fc0348b71072a1cbc3d3800e800b016406c807d03fa002405f813f0106176c127802d1a8235540198935000a05ea016c5db13b600b44208805039a01b40248de8810718646af8e9919f237bc4e884a68013016403e81fd0bb60364000808301fa238c0198841100a00240e6839d1bb5002602c80d9000200241ce906c8013016403e80d901fa238c41f88210bb607f449a8009006600042f981b109760e7407d8eba81fb00041ce8e52810719d40e7805900fa07f42ed82410002057c06d8ded1d423a5c49a803700123a7c3958e6080fb19d403e81cf00b20364120800101063d4c7048f4b049e3c440d580fd1cd906ae03e80dd81b6057a041c07d00b2036412080e11d9201f40708675039e0904763824f00fa038402c824101063b0407e8df88107090403e80e101ba398a03ec05901b2090403e8083017e251409f824f035505f6023817c8357038c0ca81bd08a206ac1ec8d531a86225c6b841ab9e1e381c44b8e6a8107016406c82410002020a03ec05901b20904000807d01070e747a9407d80b2090405f813f00fa093c5e980831aa635e46a18d7101fb00d449c887c810718642c980831bce399c6878e6a810723543ff8801224a1ff443e830680fb03647a68d7f1cde383401a820901f90166120800100b23c8403e813f017e3c7c6b98f29006e3c9c7008e6912a2203487591871d5101f602c824100023c840708ec280b301640008e1f00fa35140708dfa80fb01640008e1f017e38741ec820312ee011c6f580df1bf5016630c807d00b206dc1ce800280b3020c03e80bf014206ac02c8e7b01be3b420d5c2410c32080c468824d1aad016605080050c3201f405f81ab07b2016406f8d6a8357)) (q (ReplayFast.packedGroup 6 0xca01bc02f011200a4076857501ca04ec02180370485010e002800104a640f47ea836b20b100de01e8390805300bc00e849d01120ee430c803700761ae430381a9005219f4076807711ee2fc434288a504f20344766818d21b603945a98aaf00c604941784029807600a41228061073900ee09780d108c100a601b80d1005100de2f485ef0491007601d803f003a00ce01780890492090c33a800102ae047c2e9802d1e9e39444fc80d11d39007601d82490486000401f801d0066034401782490cee0224121800101ca06940148f4f1ca2002c74e40338aea04ec06883bf01c9007601780050112092433e824302761c6c01b819b019e410c7ee8e5520fe0a84069836f0066007480f90850ef6092c0d38f8b043e23ec6ef403f82760344072845f00f20214102403b802a057c0978043005e0654660812f01ae513429e813b0afe06d401d80f7007a128201dc02f000a0024044803b072a00fc0698bb127062e9a01fc02f001202247ee8e1f0992016c9c185f5021a2e9c0dc8ccc80770094837402d805e001404480d300ce3f52014c29b037d00260178009005202241144029805200bc002811b005900a60148005068200b2014c03f0012012c114803b000a1e9c0868fb9021e034c2f4811f037e055c33a82110051012e01f87a701da19bc2f4903d000205ca01dc7a7007500fe00481e7005e0014016834101ea1e5448b815f005e02fc004857d0ac21e9c2cb80e10b1e34bc699903b1c8234c450d84250bd214e40a2812a805b07240044029a0823e6c8198e391eea028c01a81992255002600487a7032d002601780050f4e0d040128053066e090c0b980150cc2002480c8e331f3200d46354009805e00143d3805300120d040128337048a090c0c185f5021a067c1498787002a0dbc7f5802d047206fa00cce9d1ca24d3c7a740058052001402a87410032481435393e3029a0be43e384450326013ca224019805e0154266863f005214ec252804b0cee1a5c2428575000a015c00c944500f6498c0b3853d072223040a28151029a053c86b8445009e064c1d4803f13760d2c1e4918f09f2148c2934057805201543a0853b094a012c33b8697090a15d417c805f00ae090414787750a7a0e442c287f3013a1f0c368816280af00a402b856d00be015418682f90e8214ec252804b0cee1a5c2428575000a06ec14e826103ee229c0ae84f9070a017202fc0550e821e049f1405780520154026c1b512c1012e01480550e820452014c02f000a015424980c30f2a0ee4a22802500f600a484180bf20ea133431f8165072a1c6c1eb80690f0e1e242028757078900a602a8029099a18fa014c02f005204341dc9445004a0014249879500aa059438d806917b61e1c0df83d70f1212743ad8445009e064a014c3b9004a01541858bdb018206d41ab401382da00ba002c00503925112002c02f00ae19f42c1807b00aa012c02f93830c7e01940c88025092600a42da8671009a09ec00283f90026055c3438293087208b413a8a54800b009402a83d7000900a60178583004a01541eb807b023e0016002802880cb017c02a804b07ae015c04884a300ca05c433b869705a10196017858300f6015402f93830c7e498c46180570cfa00942498ebd208641bc260908703fe007c02688eb1f45017e017804b00ae19f42c1807b01220e4c05f805f0c7e498c0c888c3020e22a4248868680bf02fc2f9853d00aa15bc86d81c51a7204aa025c09100be2864025405f805e15642c18b79118622a402b867d00f601549c1863f23ae04e40c88395004a40ec21984110686220c25e4057805e015c2c18025002d016e01793c11fad015e142805580aa438c02a85830291015624e87b102bd013e017835324b205b2025c015036217cc1244029830e2f8c01486908087034422f4013805e0f5c2238013020e03ba01fc73905f2077a017c0b9093a00ba018c19510c100be01780b3032a012c430812c805f00bc02780bb007e06441c08b6900ae435c01888c1214202aa01fc043007e0334096818d1101010e0218055082a00fc1a380aa8087024402580432259012e027802f809602ec01782b0809702e41dc804b005e074c055805b0166026402f80cc80b700bc091404b82be010e0c6803e80830cdc039825902e500be0af819501720d043d3818f008202e41a0815f076e00bc24e81950152027c11d8a4b119a02b44478141008500be020849d005d01060af818d01720d040af806500821d8c02d8137108a0ba40ca804a8083019405c8071014e0444020406582d6057c0328071032a0612038c0b9069e057c6f8943d032a02d2032c14b01720d3c1a0879500b6463c41781b510ee0cb4115824280b702e43b1813702be065405b404386c2010a02ac3b7005d0036004800d285e0a44719805b1e6a015480c81a5030202fc6dc92050d4e407c0a6871b00f610ac03f816f227a336a02ace330852015480f405ba00e09040758f99063a3fb414993e280ab00d480385e70f4a3b649a780df1d150036004800d093a05849d0807b017e407a006c009001a3cd424e81611c6601ec80f8ee3017e037c070901919a63a2c008c5e713f100360e081b501da046407c40098f4e030c2648009001a004402a900720460d0402d81d31996041435381131d65016e3d38009001a004402a84c90186) (q (ReplayFast.packedGroup 5 0x134c569871b07be1d6c097944d0b721864033800103e21614560941305720b1c113400980120edc582400b83220012004c0050062160ca2a816b02b500161dc800b0122003c05f8009037a15fc0688041066e0094122824302e6043436781a303e6098c27284f3137a2dfc1088197041a001404b400b8306014c038800916f2230c31988c500161274055805b014e02a401b803300a21c3a007c053003a010c004805b0016127401680a70122009469c815f0116022435c809d007e15bc28a813d0385002e1db804a801308a40af8029005e005c24e818d0016003c33a82410002047c06085d30be600243ac80db0711002619b8061031a127400c80e10092018c00482250496025482a400f802e04340b9866f001e023c06d808500f20784131400f802e05cc3378243002a002c030818d093a00a4017800f0712037c1318265069600940cb806901f2083415e828f001203a43ba400f802e090c005818d093a00a4017801f0eb200940078e54803f005c0b9866f0486002c0308263042200f2005c0170cfa00a4017800b0c32008447b8bf10026014a005c01700aa02fc06f80e1001605cc337801f006a37ac70e8d451c2e02941c5802b008e06840138df310a643ac40187ed0f9a03cc035403580aa037c0708017017e002c0b9866f003e090c0228e831cf6355c73b84c9006a272c05183d7015e39c4406810b21d61de44f687cc808b005c02a80bf01be038400581730142011440490f9004e00947c940458142254405780351b39007e7c88e7f1c4236840228fe0801719d41208059023e007c73f8e2100163c8a02ac017005200bc7ee84c900aa19d402c811f1fa901563b1810d0306090c00a85f51f9a06b4757829301063f6a00bc025002d00be02b805d00a90036006802e802f005c0174009801201d2028c02f00120142002c3d3000902b6172802e815706cc00240a98206001201cc0390009029e1c08004813f0a84002409d80121d3a04dc00509b200ba04cc1410009024e3b4802e81170d740174089825200ba043ccc1005d020e00487988103485c017407f8fce00ba03ec67f005d01ee9e3800480ef0e540174073881e00ba038c559005d01a61b7800480cb0ba4002406386d60012030c0d30009017e1a7800480bb024c017405b811200ba02bc07b005d01560048cc480a7002466e404b80122c32021c009199100fe0048cd4807b00245da403b86ee001201bc009163500ce0048b26805b00245b24029888e007601f84a1003a12740198249005200b401e803b0aea00da01dc13b025e035c1c84037801206d458d4033807603440198037025e035a019c6770bea) (ReplayFast.packedGroup 4 0x3b90016000424e800716ba000c0048bae80030004002800d01520642006c00b000e003c046801516fa00260268004800f001c24e8008800f00140078575000e1dd400280bd093a008c00782471f95001e002849d0046003c003806d02f1001e1db8013017e0184011800f01be001c0348063001a0c4400285750046003c0da87751c963a547a4801120ad004e0028023093a003c821809f00de0642007c49d000a048c0098003001e15d45d7813b08a9000e00081010005004e5ae800f8002003c02b8123014e004c01480ab00fa006c58e40138002003c00988cd111e230c02b8123014e2d4400b8b1d0132005418d83190125005e000800f00ae048c0538b51011225b404780050e7222c435a81d7070d0056000805700c2019401c400f800a05a400080570246029c5ab400988ce015c02e801d169a01fc661400380c2019403d4001893a00041db8ab280030edc0028191000a003c000813b0012004c466888f118622a446088ab00e2015c02f814b009e2bdc2698ad300e6026c04087910d72000c9758aff01120f5c1808ac100c200ec16d87390e8202b42dc400f82be021c5854001800a007405f800902be111c28280e101a204ec0438013118a4614038805716164bac0c88aff00be052c027807d00ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30296 : (runProg 6 (evenMask 217) (s30296,get4 s30296 0) p30296).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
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
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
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
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h63 h64 h70 h74 h78 h87 h88 h90 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30296 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,(R Z7736 u94 94),(R u1 Z3 1)⟩,⟨Z1004,Z4704,Z1004,Z1004⟩,⟨Z1884,Z5657,Z1884,Z1884⟩,⟨(R u49 Z2578 49),(R (R Z6934 u70 70) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z178,Z3602,Z7837,Z178⟩,⟨(R u90 Z1284 90),(R Z4871 u8 8),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2078,Z5776,Z2078,Z2078⟩,⟨Z2742,(R Z7116 u88 88),Z2742,Z2742⟩⟩,⟨⟨(R u43 Z519 43),Z3848,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1448,Z5048,Z1448,Z1448⟩,⟨(R u43 Z2245 43),Z6012,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2883,(R Z7392 u16 16),Z2883,Z2883⟩⟩,⟨⟨(R u78 Z804 78),(R Z4340 u22 22),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1670,Z5368,Z1670,Z1670⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6792 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3097,Z7542,Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3417,(R Z7762 u64 64),(R u65 Z31 65)⟩,⟨(R Z1036 u88 88),(R Z4768 u8 8),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1943,Z5682,Z1943,Z1943⟩,⟨Z2645,(R (R Z6977 u70 70) u88 88),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z195 1),Z3654,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1360,(R (R (R Z4902 u8 8) u63 63) u127 127),Z1360,Z1360⟩,⟨Z2094,Z5802,Z2094,Z2094⟩,⟨Z2775,(R Z7162 u64 64),Z2775,Z2775⟩⟩,⟨⟨Z579,Z3962,Z579,Z579⟩,⟨Z1473,Z5247,Z1473,Z1473⟩,⟨(R u107 Z2277 107),(R Z6568 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2952,(R Z7428 u88 88),Z2952,Z2952⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4545,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1768,Z5400,Z1768,Z1768⟩,⟨Z2486,(R Z6824 u88 88),Z2486,Z2486⟩,⟨(R u109 Z3150 109),(R Z7617 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3495,(R Z7784 u94 94),(R u65 Z71 65)⟩,⟨Z1128,(R Z4792 u8 8),Z1128,Z1128⟩,⟨Z1981,Z5720,Z1981,Z1981⟩,⟨Z2665,(R (R (R Z7008 u64 64) u70 70) u94 94),Z2665,Z2665⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3758,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1393,(R (R Z4951 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2175,(R (R Z5842 u63 63) u127 127),Z2175,Z2175⟩,⟨(R (R Z2811 u23 23) u63 63),(R Z7293 u16 16),(R (R Z2811 u23 23) u63 63),(R (R Z2811 u23 23) u63 63)⟩⟩,⟨⟨Z616,(R (R (R Z4046 u8 8) u63 63) u127 127),Z616,Z616⟩,⟨Z1523,Z5277,Z1523,Z1523⟩,⟨(R u109 Z2316 109),(R Z6713 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u90 Z2985 90),(R (R Z7460 u64 64) u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u90 Z927 90),(R (R Z4586 u63 63) u127 127),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u107 Z1818 107),(R Z5452 u22 22),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2513 113),(R Z6851 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3209 u94 94),(R (R (R Z7659 u64 64) u88 88) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨Z139,Z3553,Z7810,Z139⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z4844 u8 8),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2046,(R (R Z5752 u63 63) u127 127),Z2046,Z2046⟩,⟨Z2681,(R Z7047 u74 74),Z2681,Z2681⟩⟩,⟨⟨Z397,Z3813,Z397,Z397⟩,⟨Z1420,Z5016,Z1420,Z1420⟩,⟨(R u43 Z2225 43),(R (R Z5871 u63 63) u127 127),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2850,(R Z7360 u16 16),Z2850,Z2850⟩⟩,⟨⟨(R u78 (R (R Z719 u70 70) u74 74) 78),Z4224,(R u78 (R (R Z719 u70 70) u74 74) 78),(R u78 (R (R Z719 u70 70) u74 74) 78)⟩,⟨Z1610,Z5310,Z1610,Z1610⟩,⟨(R u45 Z2337 45),Z6746,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3047 u127 127),(R Z7507 u88 88),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z986,Z4628,Z986,Z986⟩,⟨Z1859,(R (R (R Z5487 u22 22) u63 63) u127 127),Z1859,Z1859⟩,⟨(R u49 Z2529 49),(R Z6877 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3315 u127 127),(R Z7679 u88 88),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3372,Z7741,(R u1 Z12 1)⟩,⟨Z1008,Z4713,Z1008,Z1008⟩,⟨Z1888,(R (R Z5662 u63 63) u127 127),Z1888,Z1888⟩,⟨(R u113 Z2603 113),(R Z6940 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z182,Z3614,Z7843,Z182⟩,⟨Z1293,(R Z4878 u8 8),Z1293,Z1293⟩,⟨Z2082,Z5781,Z2082,Z2082⟩,⟨(R Z2758 u22 22),Z7130,(R Z2758 u22 22),(R Z2758 u22 22)⟩⟩,⟨⟨(R u43 Z531 43),Z3859,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u90 Z1453 90),Z5054,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u43 Z2249 43),Z6296,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2891 u88 88),Z7401,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z808,(R (R (R Z4367 u22 22) u63 63) u127 127),Z808,Z808⟩,⟨Z1678,Z5378,Z1678,Z1678⟩,⟨(R (R Z2458 u16 16) u64 64),Z6800,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3101,Z7552,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3437,(R Z7769 u94 94),(R u1 Z36 1)⟩,⟨(R Z1041 u88 88),(R Z4776 u8 8),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1956,(R (R Z5697 u63 63) u127 127),Z1956,Z1956⟩,⟨Z2649,(R (R Z6992 u70 70) u94 94),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z237 65),Z3672,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1366,Z4927,Z1366,Z1366⟩,⟨Z2099,(R (R Z5815 u63 63) u127 127),Z2099,Z2099⟩,⟨Z2779,(R (R Z7190 u74 74) u88 88),Z2779,Z2779⟩⟩,⟨⟨(R Z590 u16 16),(R Z3984 u8 8),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1480,(R (R Z5257 u63 63) u127 127),Z1480,Z1480⟩,⟨(R u45 Z2299 45),(R Z6587 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2968 u26 26),(R (R Z7433 u64 64) u88 88),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4551 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1775,(R (R Z5407 u63 63) u127 127),Z1775,Z1775⟩,⟨(R u49 Z2494 49),(R Z6839 u94 94),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3165,(R Z7637 u88 88),Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3501,(R (R Z7790 u64 64) u94 94),(R u1 Z91 1)⟩,⟨(R (R (R Z1147 u70 70) u88 88) u94 94),(R (R (R Z4798 u8 8) u63 63) u127 127),(R (R (R Z1147 u70 70) u88 88) u94 94),(R (R (R Z1147 u70 70) u88 88) u94 94)⟩,⟨(R Z1992 u70 70),Z5734,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2669,(R Z7013 u70 70),Z2669,Z2669⟩⟩,⟨⟨(R u87 Z332 87),Z3762,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1400,Z4991,Z1400,Z1400⟩,⟨Z2202,(R (R Z5852 u63 63) u127 127),Z2202,Z2202⟩,⟨Z2819,(R Z7304 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R u45 Z633 45),Z4088,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z5290,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2322 109),(R (R Z6722 u70 70) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u90 Z2990 90),(R Z7467 u64 64),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R Z958 u23 23),Z4596,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u107 Z1830 107),(R (R (R Z5472 u22 22) u63 63) u127 127),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2517 113),(R (R Z6855 u64 64) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3303,(R Z7664 u88 88),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3560,(R Z7817 u64 64),(R Z162 u8 8)⟩,⟨Z1219,(R Z4850 u8 8),Z1219,Z1219⟩,⟨Z2050,Z5757,Z2050,Z2050⟩,⟨(R u49 Z2694 49),(R Z7070 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z3818,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1430,(R (R Z5020 u63 63) u127 127),Z1430,Z1430⟩,⟨(R u107 Z2230 107),Z5976,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2859,(R (R Z7368 u16 16) u94 94),Z2859,Z2859⟩⟩,⟨⟨(R (R u78 (R (R Z723 u70 70) u74 74) 78) u94 94),Z4246,(R (R u78 (R (R Z723 u70 70) u74 74) 78) u94 94),(R (R u78 (R (R Z723 u70 70) u74 74) 78) u94 94)⟩,⟨Z1625,(R Z5317 u22 22),Z1625,Z1625⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z6763 u64 64) u74 74),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3074 u64 64),Z7525,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z992,Z4644,Z992,Z992⟩,⟨Z1866,(R Z5499 u22 22),Z1866,Z1866⟩,⟨(R u113 Z2549 113),(R Z6887 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3319,(R (R Z7686 u64 64) u88 88),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3378,(R Z7747 u64 64),(R u65 Z21 65)⟩,⟨Z1019,(R (R Z4720 u63 63) u127 127),Z1019,Z1019⟩,⟨(R u45 Z1899 45),Z5668,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2614 113),(R (R Z6950 u70 70) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z187,Z3620,(R Z7850 u64 64),Z187⟩,⟨(R u90 Z1337 90),(R Z4885 u8 8),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2086,(R (R Z5787 u63 63) u127 127),Z2086,Z2086⟩,⟨Z2763,(R (R Z7144 u64 64) u94 94),Z2763,Z2763⟩⟩,⟨⟨(R u107 Z548 107),Z3864,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1464,Z5198,Z1464,Z1464⟩,⟨(R u107 Z2269 107),Z6332,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u113 Z2921 113),Z7405,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z816 78),(R (R Z4509 u63 63) u127 127),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5382,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2477,Z6808,Z2477,Z2477⟩,⟨Z3105,(R Z7573 u88 88),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3463,(R (R Z7775 u64 64) u94 94),(R u1 Z40 1)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z4780 u8 8),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1962,(R (R Z5704 u63 63) u127 127),Z1962,Z1962⟩,⟨Z2653,(R Z6997 u70 70),Z2653,Z2653⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3712,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1382,Z4935,Z1382,Z1382⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5827 u63 63) u127 127),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2783,(R (R (R Z7237 u64 64) u74 74) u88 88),Z2783,Z2783⟩⟩,⟨⟨Z599,(R Z4004 u8 8),Z599,Z599⟩,⟨Z1503,(R (R Z5267 u63 63) u127 127),Z1503,Z1503⟩,⟨(R u45 Z2308 45),(R (R Z6598 u64 64) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2973,Z7448,Z2973,Z2973⟩⟩,⟨⟨(R Z906 u22 22),Z4560,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1780,Z5415,Z1780,Z1780⟩,⟨(R u49 Z2505 49),Z6843,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3181 u64 64),(R Z7646 u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3519,(R (R Z7795 u64 64) u94 94),(R u65 Z116 65)⟩,⟨(R u87 Z1188 87),(R (R Z4805 u8 8) u22 22),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1996,Z5741,Z1996,Z1996⟩,⟨Z2673,(R Z7022 u70 70),Z2673,Z2673⟩⟩,⟨⟨(R u87 Z336 87),Z3773,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1408,Z5000,Z1408,Z1408⟩,⟨(R Z2206 u74 74),(R (R Z5859 u63 63) u127 127),(R Z2206 u74 74),(R Z2206 u74 74)⟩,⟨(R u87 Z2832 87),(R (R Z7336 u16 16) u88 88),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4116,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1578,(R (R Z5297 u63 63) u127 127),Z1578,Z1578⟩,⟨(R u109 Z2327 109),(R (R Z6730 u64 64) u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u43 Z3009 43),Z7475,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u87 Z968 87),Z4612,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1843,(R Z5477 u22 22),Z1843,Z1843⟩,⟨(R u113 Z2521 113),(R Z6862 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3307,(R Z7669 u88 88),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3578,Z7825,(R Z166 u8 8)⟩,⟨(R (R Z1226 u8 8) u23 23),(R Z4859 u8 8),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2055,Z5765,Z2055,Z2055⟩,⟨(R u113 Z2712 113),(R Z7083 u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z455 u74 74),Z3828,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1437 u26 26),Z5031,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u107 Z2237 107),Z5992,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2868,(R (R Z7376 u16 16) u64 64),Z2868,Z2868⟩⟩,⟨⟨(R Z748 u16 16),Z4272,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1647 u64 64),(R Z5325 u22 22),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u109 Z2363 109),Z6779,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3083,(R Z7531 u94 94),Z3083,Z3083⟩⟩,⟨⟨Z996,(R (R Z4672 u63 63) u127 127),Z996,Z996⟩,⟨Z1874,(R Z5504 u22 22),Z1874,Z1874⟩,⟨(R u113 Z2553 113),(R (R Z6902 u70 70) u74 74),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3323,(R (R Z7704 u64 64) u94 94),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3385,(R Z7753 u64 64),(R u65 Z27 65)⟩,⟨Z1029,(R Z4734 u8 8),Z1029,Z1029⟩,⟨(R u109 Z1925 109),Z5672,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2628,(R (R Z6972 u70 70) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z191,Z3637,Z191,Z191⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z4895 u8 8),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2090,Z5793,Z2090,Z2090⟩,⟨Z2770,Z7155,Z2770,Z2770⟩⟩,⟨⟨(R u107 Z557 107),Z3874,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1469,Z5203,Z1469,Z1469⟩,⟨(R u107 Z2273 107),(R Z6456 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2942,(R Z7424 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z822,Z4516,Z822,Z822⟩,⟨Z1749,Z5392,Z1749,Z1749⟩,⟨Z2482,(R (R Z6820 u88 88) u94 94),Z2482,Z2482⟩,⟨(R u45 Z3125 45),(R Z7596 u64 64),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3488,(R Z7779 u94 94),(R u1 Z44 1)⟩,⟨Z1077,(R Z4788 u8 8),Z1077,Z1077⟩,⟨Z1967,Z5711,Z1967,Z1967⟩,⟨Z2661,(R (R Z7003 u70 70) u94 94),Z2661,Z2661⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z3719,(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨Z1387,Z4944,Z1387,Z1387⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5834 u63 63) u127 127),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2787,(R (R Z7271 u64 64) u74 74),Z2787,Z2787⟩⟩,⟨⟨Z611,(R Z4036 u8 8),Z611,Z611⟩,⟨(R Z1514 u94 94),Z5272,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2312 45),(R Z6672 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u90 Z2979 90),(R Z7454 u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z922,Z4576,Z922,Z922⟩,⟨(R u43 Z1789 43),(R Z5445 u22 22),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2509 113),(R Z6847 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3195,(R (R Z7654 u88 88) u94 94),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3545,Z7803,(R u65 Z126 65)⟩,⟨(R u87 Z1192 87),(R (R Z4811 u8 8) u22 22),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2020,(R (R Z5746 u63 63) u127 127),Z2020,Z2020⟩,⟨Z2677,(R (R Z7033 u64 64) u70 70),Z2677,Z2677⟩⟩,⟨⟨(R u87 Z346 87),Z3799,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1412,Z5010,Z1412,Z1412⟩,⟨(R u43 Z2218 43),Z5866,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2843,(R (R (R Z7342 u16 16) u64 64) u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u109 Z660 109),Z4189,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u87 Z1603 87),Z5304,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2331 45),Z6738,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3033 107),(R Z7482 u64 64),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u87 Z979 87),(R (R Z4619 u63 63) u127 127),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1853,(R Z5481 u22 22),Z1853,Z1853⟩,⟨(R u49 Z2525 49),Z6870,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3311 u127 127),(R Z7675 u88 88),(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨Z174,Z3595,(R Z7832 u64 64),Z174⟩,⟨(R Z1278 u26 26),(R Z4865 u8 8),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2063,Z5769,Z2063,Z2063⟩,⟨(R u113 Z2720 113),(R Z7108 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3842,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1443 90),Z5042,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2241 107),Z6006,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2874,(R (R Z7382 u16 16) u64 64),Z2874,Z2874⟩⟩,⟨⟨Z772,Z4308,Z772,Z772⟩,⟨(R (R Z1651 u16 16) u64 64),Z5358,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6786,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3091,(R Z7535 u94 94),Z3091,Z3091⟩⟩,⟨⟨Z1000,Z4688,Z1000,Z1000⟩,⟨Z1878,Z5653,Z1878,Z1878⟩,⟨(R u113 Z2557 113),(R (R Z6917 u16 16) u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3328,(R Z7732 u64 64),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3353,(R Z7737 u94 94),(R u1 Z4 1)⟩,⟨Z1005,(R (R Z4706 u63 63) u127 127),Z1005,Z1005⟩,⟨Z1885,Z5658,Z1885,Z1885⟩,⟨(R u49 Z2579 49),(R (R Z6937 u70 70) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z179,Z3603,(R Z7839 u64 64),Z179⟩,⟨(R u90 Z1286 90),(R Z4872 u8 8),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2079,Z5777,Z2079,Z2079⟩,⟨Z2748,(R (R Z7117 u64 64) u88 88),Z2748,Z2748⟩⟩,⟨⟨(R u43 Z522 43),Z3849,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1449,Z5049,Z1449,Z1449⟩,⟨(R u43 Z2246 43),(R (R Z6098 u64 64) u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z2888 u88 88),(R (R Z7394 u16 16) u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u78 Z805 78),(R Z4355 u22 22),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R (R Z1672 u88 88) u94 94),Z5371,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨Z2435,(R Z6794 u88 88),Z2435,Z2435⟩,⟨Z3098,Z7544,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3418,(R Z7765 u64 64),(R u65 Z32 65)⟩,⟨(R Z1037 u88 88),(R Z4772 u8 8),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1949,(R (R Z5686 u63 63) u127 127),Z1949,Z1949⟩,⟨Z2646,(R (R Z6978 u70 70) u88 88),Z2646,Z2646⟩⟩,⟨⟨(R u1 Z200 1),Z3656,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1361,(R (R (R Z4903 u8 8) u63 63) u127 127),Z1361,Z1361⟩,⟨Z2095,(R (R Z5806 u63 63) u127 127),Z2095,Z2095⟩,⟨Z2776,Z7164,Z2776,Z2776⟩⟩,⟨⟨(R Z586 u16 16),Z3966,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1474,Z5248,Z1474,Z1474⟩,⟨(R u107 Z2278 107),(R Z6574 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2957,(R Z7429 u88 88),Z2957,Z2957⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4547,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1769,Z5401,Z1769,Z1769⟩,⟨(R u49 Z2490 49),(R Z6826 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 Z3151 109),(R Z7622 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u74 74),Z3496,(R (R Z7786 u64 64) u94 94),(R (R Z87 u70 70) u74 74)⟩,⟨(R (R (R Z1142 u70 70) u88 88) u94 94),(R Z4794 u8 8),(R (R (R Z1142 u70 70) u88 88) u94 94),(R (R (R Z1142 u70 70) u88 88) u94 94)⟩,⟨Z1983,(R (R Z5724 u63 63) u127 127),Z1983,Z1983⟩,⟨Z2666,(R Z7009 u70 70),Z2666,Z2666⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3759,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1394,(R Z4954 u22 22),Z1394,Z1394⟩,⟨Z2176,Z5844,Z2176,Z2176⟩,⟨(R (R Z2812 u23 23) u63 63),(R (R Z7295 u16 16) u88 88),(R (R Z2812 u23 23) u63 63),(R (R Z2812 u23 23) u63 63)⟩⟩,⟨⟨(R Z617 u74 74),(R (R (R Z4047 u8 8) u63 63) u127 127),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R Z5284 u63 63) u127 127),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2317 109),(R Z6716 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u90 Z2987 90),Z7461,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z932,(R (R Z4587 u63 63) u127 127),Z932,Z932⟩,⟨(R u107 Z1819 107),(R (R (R Z5453 u22 22) u63 63) u127 127),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2514 113),(R Z6852 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3210 u94 94),(R Z7660 u88 88),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨Z141,Z3555,(R Z7811 u64 64),Z141⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z4847 u8 8),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2047,Z5753,Z2047,Z2047⟩,⟨(R u49 Z2682 49),(R Z7053 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3814,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1421,Z5017,Z1421,Z1421⟩,⟨(R u107 Z2226 107),(R (R Z5872 u63 63) u127 127),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2852,(R (R Z7361 u16 16) u64 64),Z2852,Z2852⟩⟩,⟨⟨(R (R u78 (R Z720 u74 74) 78) u94 94),Z4232,(R (R u78 (R Z720 u74 74) 78) u94 94),(R (R u78 (R Z720 u74 74) 78) u94 94)⟩,⟨(R u87 Z1612 87),(R (R Z5311 u63 63) u127 127),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2356 109),(R Z6747 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3052,(R (R Z7511 u64 64) u88 88),Z3052,Z3052⟩⟩,⟨⟨Z989,Z4632,Z989,Z989⟩,⟨Z1862,(R Z5489 u22 22),Z1862,Z1862⟩,⟨(R u49 Z2530 49),(R Z6880 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3316,(R (R Z7681 u64 64) u88 88),Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3373,Z7742,(R u1 Z18 1)⟩,⟨Z1009,Z4715,Z1009,Z1009⟩,⟨Z1889,Z5663,Z1889,Z1889⟩,⟨(R u113 Z2604 113),(R Z6941 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z184,Z3616,(R Z7845 u64 64),Z184⟩,⟨Z1296,(R Z4879 u8 8),Z1296,Z1296⟩,⟨Z2083,(R (R Z5782 u63 63) u127 127),Z2083,Z2083⟩,⟨(R Z2759 u22 22),(R Z7136 u64 64),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u107 Z542 107),Z3860,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 Z1454 90),(R (R Z5055 u63 63) u127 127),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u43 Z2250 43),(R Z6304 u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2892 u88 88),(R Z7402 u94 94),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z810,(R (R (R Z4368 u22 22) u63 63) u127 127),Z810,Z810⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5379,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6801,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3102,(R Z7556 u64 64),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3439,(R Z7770 u94 94),(R u1 Z37 1)⟩,⟨Z1042,(R Z4777 u8 8),Z1042,Z1042⟩,⟨Z1958,Z5699,Z1958,Z1958⟩,⟨Z2650,(R Z6993 u70 70),Z2650,Z2650⟩⟩,⟨⟨(R u65 Z239 65),Z3680,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1367,Z4929,Z1367,Z1367⟩,⟨Z2100,(R (R Z5816 u63 63) u127 127),Z2100,Z2100⟩,⟨Z2780,(R Z7195 u74 74),Z2780,Z2780⟩⟩,⟨⟨(R Z591 u16 16),(R Z3988 u8 8),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1489,Z5260,Z1489,Z1489⟩,⟨(R u45 Z2300 45),(R Z6588 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2970 u26 26),(R Z7444 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4552 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1776,Z5409,Z1776,Z1776⟩,⟨(R u49 Z2495 49),Z6840,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3176,(R (R Z7642 u64 64) u88 88),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3505,(R Z7791 u94 94),(R u1 Z100 1)⟩,⟨(R u87 Z1185 87),(R (R Z4801 u8 8) u22 22),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z1993 u70 70),(R (R Z5737 u63 63) u127 127),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2670,(R (R Z7015 u64 64) u70 70),Z2670,Z2670⟩⟩,⟨⟨Z333,Z3763,Z333,Z333⟩,⟨Z1403,Z4992,Z1403,Z1403⟩,⟨(R Z2203 u74 74),Z5854,(R Z2203 u74 74),(R Z2203 u74 74)⟩,⟨(R u87 Z2820 87),(R (R Z7311 u16 16) u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u45 Z634 45),Z4092,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1572,(R (R Z5291 u63 63) u127 127),Z1572,Z1572⟩,⟨(R u109 Z2324 109),(R Z6724 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u90 Z2991 90),Z7468,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R Z959 u23 23),Z4600,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1833,(R Z5473 u22 22),Z1833,Z1833⟩,⟨(R u113 Z2518 113),Z6857,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3304,(R (R Z7666 u64 64) u88 88),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3572,Z7818,(R Z163 u8 8)⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),(R Z4851 u8 8),(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨Z2051,Z5759,Z2051,Z2051⟩,⟨(R u49 Z2699 49),Z7075,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z406,Z3823,Z406,Z406⟩,⟨Z1431,Z5021,Z1431,Z1431⟩,⟨(R u107 Z2232 107),(R Z5984 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2861 u64 64),(R (R (R Z7369 u16 16) u64 64) u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z724,Z4248,Z724,Z724⟩,⟨Z1627,(R Z5321 u22 22),Z1627,Z1627⟩,⟨(R u109 Z2360 109),(R (R Z6767 u16 16) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3075 u64 64),Z7526,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z993,(R (R Z4647 u63 63) u127 127),Z993,Z993⟩,⟨Z1867,(R Z5501 u22 22),Z1867,Z1867⟩,⟨(R u113 Z2550 113),(R (R Z6889 u70 70) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3320,(R (R Z7687 u64 64) u88 88),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3380,Z7748,(R u65 Z23 65)⟩,⟨Z1023,Z4724,Z1023,Z1023⟩,⟨(R u45 Z1905 45),Z5669,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2616 113),(R Z6951 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z188,Z3632,(R Z7851 u64 64),Z188⟩,⟨(R u90 Z1342 90),(R (R (R Z4888 u8 8) u63 63) u127 127),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2087,(R (R Z5788 u63 63) u127 127),Z2087,Z2087⟩,⟨Z2764,Z7147,Z2764,Z2764⟩⟩,⟨⟨(R u107 Z551 107),Z3866,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1466,Z5200,Z1466,Z1466⟩,⟨(R u107 Z2270 107),(R Z6356 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u113 Z2928 113),Z7406,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 Z817 78),(R (R Z4511 u63 63) u127 127),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1731,Z5386,Z1731,Z1731⟩,⟨Z2479,(R Z6809 u94 94),Z2479,Z2479⟩,⟨(R u45 Z3111 45),(R (R Z7577 u64 64) u88 88),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3464,(R Z7776 u94 94),(R u1 Z41 1)⟩,⟨(R u87 Z1070 87),(R Z4782 u8 8),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1964,(R (R Z5706 u63 63) u127 127),Z1964,Z1964⟩,⟨Z2654,(R (R Z7000 u64 64) u70 70),Z2654,Z2654⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3713,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1383,(R (R Z4936 u63 63) u127 127),Z1383,Z1383⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5829,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2784,(R (R Z7256 u64 64) u74 74),Z2784,Z2784⟩⟩,⟨⟨Z608,(R Z4016 u8 8),Z608,Z608⟩,⟨Z1506,Z5269,Z1506,Z1506⟩,⟨(R u45 Z2309 45),(R (R Z6599 u64 64) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2975,Z7450,Z2975,Z2975⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4566,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1781,(R (R Z5416 u63 63) u127 127),Z1781,Z1781⟩,⟨(R u113 Z2506 113),Z6844,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3182 u64 64),(R Z7647 u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3521,(R (R Z7796 u64 64) u94 94),(R u65 Z117 65)⟩,⟨(R u87 Z1189 87),(R (R Z4806 u8 8) u22 22),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2006,(R (R Z5742 u63 63) u127 127),Z2006,Z2006⟩,⟨Z2674,(R Z7024 u70 70),Z2674,Z2674⟩⟩,⟨⟨(R u87 Z340 87),Z3774,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1409,(R (R Z5001 u63 63) u127 127),Z1409,Z1409⟩,⟨(R u43 Z2212 43),Z5860,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2834 u127 127),(R (R Z7338 u16 16) u88 88),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4117 u63 63) u127 127),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1584,Z5298,Z1584,Z1584⟩,⟨(R u109 Z2328 109),Z6733,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u43 Z3015 43),Z7476,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u87 Z969 87),Z4616,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1847,(R Z5478 u22 22),Z1847,Z1847⟩,⟨Z2522,Z6863,Z2522,Z2522⟩,⟨Z3308,(R (R Z7672 u64 64) u88 88),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3581,(R Z7826 u64 64),(R Z167 u8 8)⟩,⟨Z1254,(R Z4862 u8 8),Z1254,Z1254⟩,⟨Z2057,Z5766,Z2057,Z2057⟩,⟨(R u113 Z2713 113),Z7088,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z463,Z3829,Z463,Z463⟩,⟨(R u90 Z1440 90),Z5033,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2238 107),(R Z5994 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2869,(R Z7378 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R Z749 u16 16),Z4276,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R (R Z5326 u22 22) u63 63) u127 127),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6781 u88 88),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3085,(R Z7532 u94 94),Z3085,Z3085⟩⟩,⟨⟨Z997,Z4676,Z997,Z997⟩,⟨Z1875,(R (R (R Z5505 u22 22) u63 63) u127 127),Z1875,Z1875⟩,⟨(R u113 Z2554 113),(R (R (R Z6905 u70 70) u74 74) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3324,(R Z7711 u64 64),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3388,Z7754,(R u65 Z28 65)⟩,⟨Z1030,(R Z4743 u8 8),Z1030,Z1030⟩,⟨(R u109 Z1930 109),Z5675,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2634,(R (R Z6974 u70 70) u88 88),Z2634,Z2634⟩⟩,⟨⟨Z192,Z3639,Z192,Z192⟩,⟨(R (R u90 (R Z1356 u74 74) 90) u94 94),(R Z4896 u8 8),(R (R u90 (R Z1356 u74 74) 90) u94 94),(R (R u90 (R Z1356 u74 74) 90) u94 94)⟩,⟨Z2091,(R (R Z5795 u63 63) u127 127),Z2091,Z2091⟩,⟨Z2771,(R Z7157 u64 64),Z2771,Z2771⟩⟩,⟨⟨(R u107 Z558 107),Z3875,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1470,Z5206,Z1470,Z1470⟩,⟨(R u107 Z2274 107),(R Z6476 u88 88),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2946,(R (R Z7425 u88 88) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z828,Z4522,Z828,Z828⟩,⟨Z1754,Z5394,Z1754,Z1754⟩,⟨Z2483,(R Z6821 u88 88),Z2483,Z2483⟩,⟨(R u109 Z3137 109),(R Z7599 u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3489,(R (R Z7781 u64 64) u94 94),(R u1 Z45 1)⟩,⟨(R u87 Z1082 87),(R Z4789 u8 8),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1969,Z5713,Z1969,Z1969⟩,⟨Z2662,(R (R Z7004 u70 70) u94 94),Z2662,Z2662⟩⟩,⟨⟨Z300,Z3733,Z300,Z300⟩,⟨Z1388,Z4947,Z1388,Z1388⟩,⟨Z2155,Z5835,Z2155,Z2155⟩,⟨Z2793,(R Z7280 u74 74),Z2793,Z2793⟩⟩,⟨⟨(R Z612 u74 74),(R Z4040 u8 8),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1515 u94 94),Z5274,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2313 109),(R Z6698 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u90 Z2982 90),(R Z7455 u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u90 Z923 90),Z4580,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u43 Z1801 43),(R Z5448 u22 22),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2510 113),(R Z6848 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3206 u94 94),(R (R Z7655 u88 88) u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3546,Z7805,(R u65 Z127 65)⟩,⟨(R u87 Z1193 87),(R (R (R (R Z4812 u8 8) u22 22) u63 63) u127 127),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2032,(R (R Z5749 u63 63) u127 127),Z2032,Z2032⟩,⟨Z2678,(R (R Z7035 u64 64) u70 70),Z2678,Z2678⟩⟩,⟨⟨Z384,Z3800,Z384,Z384⟩,⟨Z1413,(R (R Z5011 u63 63) u127 127),Z1413,Z1413⟩,⟨(R u43 Z2222 43),(R (R Z5867 u63 63) u127 127),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2844,(R Z7351 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R u109 Z663 109),Z4191,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1604,Z5305,Z1604,Z1604⟩,⟨(R u45 Z2332 45),Z6741,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3035 107),(R Z7502 u88 88),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u87 Z980 87),(R (R Z4620 u63 63) u127 127),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1856,(R Z5482 u22 22),Z1856,Z1856⟩,⟨(R u49 Z2526 49),Z6871,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3312 u127 127),(R Z7676 u88 88),(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩⟩,⟨⟨⟨Z175,Z3598,Z7833,Z175⟩,⟨(R Z1279 u26 26),(R Z4866 u8 8),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2066,Z5770,Z2066,Z2066⟩,⟨(R u113 Z2726 113),(R Z7111 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3843,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1444,Z5044,Z1444,Z1444⟩,⟨Z2242,Z6007,Z2242,Z2242⟩,⟨Z2877,(R Z7388 u16 16),Z2877,Z2877⟩⟩,⟨⟨Z773,(R (R Z4312 u63 63) u127 127),Z773,Z773⟩,⟨Z1657,Z5360,Z1657,Z1657⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6787,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3093,(R (R Z7538 u64 64) u94 94),Z3093,Z3093⟩⟩,⟨⟨Z1001,(R (R Z4692 u63 63) u127 127),Z1001,Z1001⟩,⟨Z1879,Z5654,Z1879,Z1879⟩,⟨(R u113 Z2558 113),(R (R (R Z6920 u16 16) u70 70) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3339,(R Z7733 u94 94),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3357,(R Z7739 u94 94),(R u1 Z8 1)⟩,⟨Z1006,(R (R Z4708 u63 63) u127 127),Z1006,Z1006⟩,⟨Z1886,Z5659,Z1886,Z1886⟩,⟨(R u49 Z2588 49),(R Z6938 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z180,Z3604,(R Z7841 u64 64),Z180⟩,⟨(R u90 Z1287 90),(R (R (R Z4875 u8 8) u63 63) u127 127),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2080,(R (R Z5778 u63 63) u127 127),Z2080,Z2080⟩,⟨(R Z2756 u22 22),(R Z7128 u94 94),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u43 Z525 43),Z3854,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u90 Z1450 90),(R (R Z5050 u63 63) u127 127),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u43 Z2247 43),(R (R Z6198 u74 74) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2889 u88 88),(R (R Z7397 u16 16) u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u78 Z806 78),(R Z4360 u22 22),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R (R Z1673 u88 88) u94 94),(R (R Z5372 u63 63) u127 127),(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R Z2456 u64 64),Z6796,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3099,(R Z7545 u64 64),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3432,(R Z7767 u64 64),(R u65 Z34 65)⟩,⟨(R Z1038 u88 88),(R Z4774 u8 8),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1950,Z5693,Z1950,Z1950⟩,⟨Z2647,(R (R Z6979 u70 70) u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z206 1),Z3658,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1362,Z4921,Z1362,Z1362⟩,⟨Z2096,(R (R Z5810 u63 63) u127 127),Z2096,Z2096⟩,⟨Z2777,(R Z7166 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z3970 u63 63) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1475,Z5250,Z1475,Z1475⟩,⟨Z2294,(R Z6585 u94 94),Z2294,Z2294⟩,⟨Z2958,(R Z7431 u88 88),Z2958,Z2958⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4549 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1770,(R (R Z5402 u63 63) u127 127),Z1770,Z1770⟩,⟨(R u49 Z2491 49),(R (R Z6828 u64 64) u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3153 u127 127),(R Z7626 u64 64),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨Z88,Z3498,(R Z7787 u94 94),Z88⟩,⟨(R (R (R Z1145 u70 70) u88 88) u94 94),(R Z4795 u8 8),(R (R (R Z1145 u70 70) u88 88) u94 94),(R (R (R Z1145 u70 70) u88 88) u94 94)⟩,⟨Z1990,Z5727,Z1990,Z1990⟩,⟨Z2667,(R Z7010 u70 70),Z2667,Z2667⟩⟩,⟨⟨(R u87 Z329 87),Z3760,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1395,(R Z4963 u22 22),Z1395,Z1395⟩,⟨Z2177,Z5845,Z2177,Z2177⟩,⟨Z2816,(R (R Z7298 u16 16) u94 94),Z2816,Z2816⟩⟩,⟨⟨Z618,(R (R (R Z4048 u8 8) u63 63) u127 127),Z618,Z618⟩,⟨(R (R Z1541 u22 22) u26 26),Z5285,(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u109 Z2320 109),(R (R Z6719 u70 70) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u90 Z2988 90),Z7462,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z936,(R (R Z4588 u63 63) u127 127),Z936,Z936⟩,⟨(R u107 Z1827 107),(R Z5459 u22 22),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2515 113),(R Z6853 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3301,(R Z7661 u88 88),Z3301,Z3301⟩⟩⟩,⟨⟨⟨Z150,Z3557,(R Z7814 u64 64),Z150⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R (R Z4848 u8 8) u63 63) u127 127),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2048,Z5754,Z2048,Z2048⟩,⟨(R u49 Z2687 49),(R (R Z7056 u16 16) u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3816,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1422,Z5018,Z1422,Z1422⟩,⟨(R u107 Z2228 107),Z5970,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2853,(R (R Z7362 u16 16) u94 94),Z2853,Z2853⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),Z4236,(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨(R u87 Z1615 87),(R (R Z5312 u63 63) u127 127),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2357 109),(R Z6754 u74 74),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3067,(R Z7522 u94 94),Z3067,Z3067⟩⟩,⟨⟨Z990,Z4636,Z990,Z990⟩,⟨Z1863,(R Z5497 u22 22),Z1863,Z1863⟩,⟨(R u49 Z2531 49),(R Z6883 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3317,(R Z7682 u88 88),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3375,Z7743,(R u65 Z19 65)⟩,⟨Z1017,Z4716,Z1017,Z1017⟩,⟨Z1890,Z5666,Z1890,Z1890⟩,⟨(R u113 Z2605 113),(R Z6943 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z185,Z3618,(R Z7847 u64 64),Z185⟩,⟨Z1306,(R (R (R Z4882 u8 8) u63 63) u127 127),Z1306,Z1306⟩,⟨Z2084,Z5784,Z2084,Z2084⟩,⟨(R Z2760 u22 22),(R Z7140 u94 94),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u107 Z545 107),Z3861,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u90 Z1455 90),(R (R Z5056 u63 63) u127 127),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u43 Z2251 43),Z6312,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2893,Z7403,Z2893,Z2893⟩⟩,⟨⟨(R u78 Z814 78),Z4492,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5380,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6803,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3103,(R Z7563 u64 64),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3460,(R Z7771 u94 94),(R u1 Z38 1)⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z4778 u8 8),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1959,(R (R Z5701 u63 63) u127 127),Z1959,Z1959⟩,⟨Z2651,(R Z6994 u70 70),Z2651,Z2651⟩⟩,⟨⟨(R Z244 u70 70),Z3684,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1371,Z4931,Z1371,Z1371⟩,⟨Z2101,Z5819,Z2101,Z2101⟩,⟨Z2781,(R (R Z7226 u64 64) u74 74),Z2781,Z2781⟩⟩,⟨⟨Z596,(R (R Z3991 u8 8) u22 22),Z596,Z596⟩,⟨Z1490,Z5265,Z1490,Z1490⟩,⟨(R u45 Z2301 45),(R Z6594 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2971 u26 26),Z7445,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z4554,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1778,Z5410,Z1778,Z1778⟩,⟨(R u49 Z2497 49),Z6841,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3177,(R (R Z7643 u88 88) u94 94),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3506,(R Z7792 u94 94),(R u1 Z102 1)⟩,⟨(R u87 Z1186 87),(R (R Z4803 u8 8) u22 22),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z1994 u70 70),Z5738,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2671,(R Z7019 u70 70),Z2671,Z2671⟩⟩,⟨⟨(R u87 Z334 87),Z3764,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1404,Z4997,Z1404,Z1404⟩,⟨(R Z2204 u74 74),Z5855,(R Z2204 u74 74),(R Z2204 u74 74)⟩,⟨(R u87 Z2823 87),(R Z7330 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4100,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1573,Z5293,Z1573,Z1573⟩,⟨(R u109 Z2325 109),(R Z6725 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u90 Z2992 90),Z7471,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z960,Z4604,Z960,Z960⟩,⟨Z1837,(R Z5474 u22 22),Z1837,Z1837⟩,⟨(R u113 Z2519 113),Z6858,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3305,(R Z7667 u88 88),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3574,Z7820,(R Z164 u8 8)⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z4854 u8 8),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2052,(R (R Z5760 u63 63) u127 127),Z2052,Z2052⟩,⟨(R u49 Z2700 49),Z7076,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3825,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1432,Z5024,Z1432,Z1432⟩,⟨(R u107 Z2233 107),Z5989,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2866 u64 64),(R Z7372 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4250 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1630,(R Z5323 u22 22),Z1630,Z1630⟩,⟨(R u109 Z2361 109),(R Z6769 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3077 u64 64),Z7528,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z994,(R (R Z4648 u63 63) u127 127),Z994,Z994⟩,⟨Z1870,(R (R (R Z5502 u22 22) u63 63) u127 127),Z1870,Z1870⟩,⟨(R u113 Z2551 113),(R Z6895 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3321,(R Z7696 u64 64),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3382,Z7749,(R u65 Z24 65)⟩,⟨Z1024,(R (R Z4728 u63 63) u127 127),Z1024,Z1024⟩,⟨(R u109 Z1918 109),Z5670,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2617 113),(R (R Z6958 u64 64) u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z189,Z3633,Z189,Z189⟩,⟨(R u90 Z1348 90),(R (R (R Z4893 u8 8) u63 63) u127 127),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2088,Z5789,Z2088,Z2088⟩,⟨Z2768,(R Z7151 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R u107 Z554 107),Z3868,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1467,Z5201,Z1467,Z1467⟩,⟨(R u107 Z2271 107),Z6364,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u113 Z2934 113),Z7408,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z818 78),(R (R Z4512 u63 63) u127 127),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1742,(R (R Z5389 u63 63) u127 127),Z1742,Z1742⟩,⟨Z2480,Z6812,Z2480,Z2480⟩,⟨(R u45 Z3115 45),(R Z7587 u64 64),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3465,(R Z7777 u94 94),(R u1 Z42 1)⟩,⟨(R u87 Z1071 87),(R (R (R Z4783 u8 8) u63 63) u127 127),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1965,(R (R Z5707 u63 63) u127 127),Z1965,Z1965⟩,⟨Z2659,(R (R Z7001 u70 70) u94 94),Z2659,Z2659⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z3715,(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨Z1384,Z4940,Z1384,Z1384⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5830,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2785,(R (R Z7261 u74 74) u94 94),Z2785,Z2785⟩⟩,⟨⟨Z609,(R Z4020 u8 8),Z609,Z609⟩,⟨Z1507,Z5270,Z1507,Z1507⟩,⟨(R u45 Z2310 45),(R (R Z6600 u64 64) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u90 Z2976 90),(R Z7452 u64 64),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u90 Z920 90),Z4568,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1782,(R (R Z5417 u63 63) u127 127),Z1782,Z1782⟩,⟨(R u113 Z2507 113),Z6845,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3186,(R (R Z7651 u64 64) u88 88),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3524,Z7798,(R u65 Z118 65)⟩,⟨(R u87 Z1190 87),(R (R Z4808 u8 8) u22 22),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2017,Z5743,Z2017,Z2017⟩,⟨Z2675,(R (R Z7026 u64 64) u70 70),Z2675,Z2675⟩⟩,⟨⟨(R u87 Z343 87),Z3794,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1410,Z5002,Z1410,Z1410⟩,⟨(R u43 Z2213 43),(R (R Z5862 u63 63) u127 127),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2840,(R (R Z7339 u16 16) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4119 u63 63) u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1599,Z5301,Z1599,Z1599⟩,⟨Z2329,Z6734,Z2329,Z2329⟩,⟨(R u43 Z3019 43),Z7477,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z970,(R (R Z4617 u63 63) u127 127),Z970,Z970⟩,⟨Z1849,(R Z5479 u22 22),Z1849,Z1849⟩,⟨(R u49 Z2523 49),(R Z6868 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3309,(R Z7673 u88 88),Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z172,Z3589,(R Z7829 u64 64),Z172⟩,⟨(R Z1275 u26 26),(R Z4863 u8 8),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2060,(R (R Z5767 u63 63) u127 127),Z2060,Z2060⟩,⟨(R u113 Z2714 113),(R Z7094 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z474,Z3830,Z474,Z474⟩,⟨(R u90 Z1441 90),(R (R Z5035 u63 63) u127 127),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u107 Z2239 107),(R Z5996 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2871,(R Z7379 u16 16),Z2871,Z2871⟩⟩,⟨⟨Z756,Z4304,Z756,Z756⟩,⟨(R (R Z1649 u16 16) u64 64),Z5353,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6783,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3087,(R Z7533 u94 94),Z3087,Z3087⟩⟩,⟨⟨Z998,Z4680,Z998,Z998⟩,⟨Z1876,(R (R (R Z5507 u22 22) u63 63) u127 127),Z1876,Z1876⟩,⟨(R u113 Z2555 113),(R (R Z6909 u70 70) u74 74),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3325,(R Z7722 u64 64),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3412,Z7755,(R u65 Z29 65)⟩,⟨Z1031,(R Z4748 u8 8),Z1031,Z1031⟩,⟨(R u109 Z1931 109),Z5678,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2636,(R (R Z6975 u70 70) u88 88),Z2636,Z2636⟩⟩,⟨⟨Z193,Z3641,Z193,Z193⟩,⟨(R (R u90 (R Z1358 u74 74) 90) u94 94),(R (R (R Z4897 u8 8) u63 63) u127 127),(R (R u90 (R Z1358 u74 74) 90) u94 94),(R (R u90 (R Z1358 u74 74) 90) u94 94)⟩,⟨Z2092,Z5798,Z2092,Z2092⟩,⟨Z2773,Z7158,Z2773,Z2773⟩⟩,⟨⟨Z559,Z3878,Z559,Z559⟩,⟨Z1471,(R (R Z5207 u63 63) u127 127),Z1471,Z1471⟩,⟨(R u107 Z2275 107),(R (R Z6490 u64 64) u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2947,(R Z7426 u88 88),Z2947,Z2947⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4540,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,Z5398,Z1755,Z1755⟩,⟨Z2484,(R Z6822 u88 88),Z2484,Z2484⟩,⟨(R u109 Z3139 109),(R (R Z7604 u64 64) u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3491,(R Z7782 u94 94),(R u65 Z64 65)⟩,⟨(R u87 Z1083 87),(R Z4790 u8 8),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1972,Z5715,Z1972,Z1972⟩,⟨Z2663,(R (R Z7005 u70 70) u94 94),Z2663,Z2663⟩⟩,⟨⟨Z315,Z3735,Z315,Z315⟩,⟨Z1391,Z4949,Z1391,Z1391⟩,⟨Z2171,(R (R Z5836 u63 63) u127 127),Z2171,Z2171⟩,⟨(R (R Z2809 u23 23) u63 63),(R (R Z7282 u64 64) u74 74),(R (R Z2809 u23 23) u63 63),(R (R Z2809 u23 23) u63 63)⟩⟩,⟨⟨(R Z614 u74 74),(R Z4044 u8 8),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R Z1516 u94 94),Z5275,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2314 109),(R Z6700 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2983,(R Z7456 u94 94),Z2983,Z2983⟩⟩,⟨⟨(R u90 Z924 90),Z4584,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u43 Z1802 43),(R Z5450 u22 22),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2511 113),(R Z6849 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3207 u94 94),(R (R Z7656 u88 88) u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3547,(R Z7807 u64 64),(R u65 Z128 65)⟩,⟨(R u87 Z1194 87),(R Z4838 u8 8),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2043,Z5750,Z2043,Z2043⟩,⟨Z2679,(R (R Z7036 u64 64) u70 70),Z2679,Z2679⟩⟩,⟨⟨Z386,Z3810,Z386,Z386⟩,⟨Z1418,Z5012,Z1418,Z1418⟩,⟨(R u43 Z2223 43),(R (R Z5868 u63 63) u127 127),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2846,(R (R Z7353 u16 16) u94 94),Z2846,Z2846⟩⟩,⟨⟨(R u109 Z664 109),Z4220,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u87 Z1606 87),(R (R Z5306 u63 63) u127 127),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2334 45),Z6742,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u107 Z3041 107),(R Z7504 u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u87 Z981 87),Z4624,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1857,(R Z5483 u22 22),Z1857,Z1857⟩,⟨(R u49 Z2527 49),Z6872,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3313 u127 127),(R (R Z7677 u64 64) u88 88),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨Z176,Z3599,Z7834,Z176⟩,⟨(R u90 Z1281 90),(R (R (R Z4867 u8 8) u63 63) u127 127),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2076,(R (R Z5773 u63 63) u127 127),Z2076,Z2076⟩,⟨Z2734,(R Z7112 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3845,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1446,Z5045,Z1446,Z1446⟩,⟨(R u43 Z2243 43),Z6008,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2878,(R Z7389 u16 16),Z2878,Z2878⟩⟩,⟨⟨Z774,(R Z4324 u22 22),Z774,Z774⟩,⟨Z1658,(R (R Z5362 u63 63) u127 127),Z1658,Z1658⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6788,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3095,Z7540,Z3095,Z3095⟩⟩,⟨⟨Z1002,Z4696,Z1002,Z1002⟩,⟨Z1882,Z5655,Z1882,Z1882⟩,⟨Z2575,(R (R Z6929 u16 16) u70 70),Z2575,Z2575⟩,⟨Z3341,(R Z7734 u94 94),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3359,(R (R Z7740 u64 64) u94 94),(R u1 Z9 1)⟩,⟨Z1007,Z4712,Z1007,Z1007⟩,⟨Z1887,Z5661,Z1887,Z1887⟩,⟨(R u113 Z2602 113),(R Z6939 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z181,Z3613,(R Z7842 u64 64),Z181⟩,⟨(R u90 Z1290 90),(R Z4876 u8 8),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2081,Z5780,Z2081,Z2081⟩,⟨(R Z2757 u22 22),Z7129,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u43 Z530 43),Z3858,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u90 Z1452 90),(R (R Z5053 u63 63) u127 127),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2248 43),(R (R Z6289 u16 16) u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z2890 u88 88),(R Z7399 u88 88),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u78 Z807 78),(R (R (R Z4365 u22 22) u63 63) u127 127),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R (R Z1675 u88 88) u94 94),Z5377,(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R Z2457 u16 16),(R Z6797 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3100,(R Z7551 u64 64),Z3100,Z3100⟩⟩⟩,⟨⟨⟨Z35,Z3434,(R Z7768 u64 64),Z35⟩,⟨(R Z1040 u88 88),(R Z4775 u8 8),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1955,Z5696,Z1955,Z1955⟩,⟨Z2648,(R (R (R Z6981 u64 64) u70 70) u88 88),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z232 65),Z3660,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1365,Z4925,Z1365,Z1365⟩,⟨Z2097,(R (R Z5813 u63 63) u127 127),Z2097,Z2097⟩,⟨Z2778,(R Z7169 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R Z588 u16 16),(R Z3976 u8 8),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1477,Z5256,Z1477,Z1477⟩,⟨(R u45 Z2298 45),(R Z6586 u94 94),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2963,(R Z7432 u88 88),Z2963,Z2963⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4550 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1772,Z5406,Z1772,Z1772⟩,⟨(R u49 Z2492 49),Z6833,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3158,(R Z7632 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3500,(R Z7788 u94 94),(R u1 Z89 1)⟩,⟨(R (R Z1146 u70 70) u94 94),(R Z4797 u8 8),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨(R Z1991 u70 70),(R (R Z5731 u63 63) u127 127),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2668,(R Z7011 u70 70),Z2668,Z2668⟩⟩,⟨⟨Z330,Z3761,Z330,Z330⟩,⟨Z1397,(R (R (R Z4965 u22 22) u63 63) u127 127),Z1397,Z1397⟩,⟨Z2178,Z5850,Z2178,Z2178⟩,⟨(R u87 Z2817 87),(R Z7300 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u45 Z631 45),Z4056,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z5287,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2321 109),(R Z6721 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2989,Z7463,Z2989,Z2989⟩⟩,⟨⟨(R Z957 u23 23),Z4592,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u107 Z1828 107),(R (R (R Z5463 u22 22) u63 63) u127 127),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2516 113),(R Z6854 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3302,(R Z7662 u88 88),Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z161,Z3559,(R Z7816 u64 64),Z161⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z4849 u8 8),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2049,Z5755,Z2049,Z2049⟩,⟨(R u49 Z2688 49),Z7068,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z3817,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1423,Z5019,Z1423,Z1423⟩,⟨(R u107 Z2229 107),Z5972,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2856,(R (R Z7366 u16 16) u94 94),Z2856,Z2856⟩⟩,⟨⟨(R (R u78 (R (R Z722 u70 70) u74 74) 78) u94 94),Z4240,(R (R u78 (R (R Z722 u70 70) u74 74) 78) u94 94),(R (R u78 (R (R Z722 u70 70) u74 74) 78) u94 94)⟩,⟨(R Z1621 u127 127),(R Z5316 u22 22),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u109 Z2358 109),(R Z6758 u74 74),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3073 u64 64),Z7523,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z991,Z4640,Z991,Z991⟩,⟨Z1864,(R (R (R Z5498 u22 22) u63 63) u127 127),Z1864,Z1864⟩,⟨(R u49 Z2532 49),(R Z6886 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3318,(R (R Z7684 u64 64) u88 88),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3376,Z7744,(R u65 Z20 65)⟩,⟨Z1018,(R (R Z4719 u63 63) u127 127),Z1018,Z1018⟩,⟨(R u45 Z1892 45),Z5667,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2613 113),(R (R Z6945 u64 64) u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z186,Z3619,(R Z7848 u64 64),Z186⟩,⟨(R u90 Z1335 90),(R Z4884 u8 8),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2085,(R (R Z5785 u63 63) u127 127),Z2085,Z2085⟩,⟨Z2762,(R Z7141 u94 94),Z2762,Z2762⟩⟩,⟨⟨(R u107 Z547 107),Z3863,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1459,Z5197,Z1459,Z1459⟩,⟨(R u43 Z2252 43),Z6330,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u49 Z2902 49),Z7404,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u78 Z815 78),Z4508,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5381 u63 63) u127 127),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2476,(R Z6805 u64 64),Z2476,Z2476⟩,⟨Z3104,(R Z7572 u88 88),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3462,(R Z7772 u94 94),(R u1 Z39 1)⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z4779 u8 8),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1961,Z5703,Z1961,Z1961⟩,⟨Z2652,(R Z6995 u70 70),Z2652,Z2652⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z3708,(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨Z1381,Z4932,Z1381,Z1381⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5822 u63 63) u127 127),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2782,(R (R Z7232 u74 74) u88 88),Z2782,Z2782⟩⟩,⟨⟨Z597,(R (R Z3992 u8 8) u22 22),Z597,Z597⟩,⟨Z1492,Z5266,Z1492,Z1492⟩,⟨(R u45 Z2306 45),(R (R Z6597 u64 64) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2972 u26 26),Z7447,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z4556,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1779,(R (R Z5411 u63 63) u127 127),Z1779,Z1779⟩,⟨(R u49 Z2499 49),Z6842,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3179 u64 64),(R Z7644 u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3517,(R (R Z7793 u64 64) u94 94),(R u65 Z115 65)⟩,⟨(R u87 Z1187 87),(R (R Z4804 u8 8) u22 22),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z1995 u70 70),Z5739,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2672,(R (R Z7021 u64 64) u70 70),Z2672,Z2672⟩⟩,⟨⟨Z335,Z3765,Z335,Z335⟩,⟨Z1407,Z4999,Z1407,Z1407⟩,⟨(R Z2205 u74 74),Z5858,(R Z2205 u74 74),(R Z2205 u74 74)⟩,⟨(R u87 Z2829 87),(R (R (R Z7334 u16 16) u88 88) u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4112,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1575,Z5294,Z1575,Z1575⟩,⟨(R u109 Z2326 109),(R Z6728 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2993,Z7474,Z2993,Z2993⟩⟩,⟨⟨(R u87 Z967 87),Z4608,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1840,(R Z5476 u22 22),Z1840,Z1840⟩,⟨(R u113 Z2520 113),Z6860,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3306,(R Z7668 u88 88),Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z165,Z3575,(R Z7822 u64 64),Z165⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z4858 u8 8) u63 63) u127 127),(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨Z2054,Z5763,Z2054,Z2054⟩,⟨(R u113 Z2708 113),Z7079,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3826,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1433,(R (R Z5028 u63 63) u127 127),Z1433,Z1433⟩,⟨(R u107 Z2234 107),Z5991,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2867,(R Z7375 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4252 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1636,(R Z5324 u22 22),Z1636,Z1636⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6773 u16 16),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3078 u64 64),(R Z7530 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z995,Z4656,Z995,Z995⟩,⟨Z1873,(R Z5503 u22 22),Z1873,Z1873⟩,⟨(R u113 Z2552 113),(R Z6898 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3322,(R Z7701 u94 94),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3384,Z7750,(R u65 Z25 65)⟩,⟨Z1025,(R (R Z4732 u63 63) u127 127),Z1025,Z1025⟩,⟨(R u109 Z1924 109),(R (R Z5671 u63 63) u127 127),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2626,(R (R Z6959 u70 70) u88 88),Z2626,Z2626⟩⟩,⟨⟨Z190,Z3635,Z190,Z190⟩,⟨(R (R u90 (R Z1354 u74 74) 90) u94 94),(R Z4894 u8 8),(R (R u90 (R Z1354 u74 74) 90) u94 94),(R (R u90 (R Z1354 u74 74) 90) u94 94)⟩,⟨Z2089,Z5792,Z2089,Z2089⟩,⟨Z2769,Z7152,Z2769,Z2769⟩⟩,⟨⟨(R u107 Z556 107),Z3873,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1468,Z5202,Z1468,Z1468⟩,⟨(R u107 Z2272 107),Z6384,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u113 Z2937 113),(R Z7410 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 Z819 78),Z4514,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1748,Z5390,Z1748,Z1748⟩,⟨Z2481,(R Z6819 u88 88),Z2481,Z2481⟩,⟨(R u45 Z3124 45),(R Z7588 u94 94),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3467,(R Z7778 u94 94),(R u1 Z43 1)⟩,⟨(R u87 Z1072 87),(R Z4787 u8 8),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1966,Z5708,Z1966,Z1966⟩,⟨Z2660,(R (R Z7002 u70 70) u94 94),Z2660,Z2660⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3716,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1385,Z4942,Z1385,Z1385⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5831 u63 63) u127 127),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2786,(R (R (R Z7264 u64 64) u74 74) u94 94),Z2786,Z2786⟩⟩,⟨⟨Z610,(R Z4032 u8 8),Z610,Z610⟩,⟨(R Z1513 u94 94),Z5271,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2311 45),(R Z6650 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2978,(R Z7453 u94 94),Z2978,Z2978⟩⟩,⟨⟨Z921,Z4574,Z921,Z921⟩,⟨Z1784,(R Z5443 u22 22),Z1784,Z1784⟩,⟨(R u113 Z2508 113),Z6846,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3189,(R (R Z7653 u88 88) u94 94),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3525,(R Z7802 u64 64),(R u65 Z125 65)⟩,⟨(R u87 Z1191 87),(R (R Z4809 u8 8) u22 22),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2018,Z5744,Z2018,Z2018⟩,⟨Z2676,(R (R Z7030 u64 64) u70 70),Z2676,Z2676⟩⟩,⟨⟨(R u87 Z345 87),Z3795,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1411,Z5007,Z1411,Z1411⟩,⟨(R u43 Z2214 43),(R (R Z5865 u63 63) u127 127),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2841,(R (R Z7340 u16 16) u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4120 u63 63) u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1600 87),(R (R Z5302 u63 63) u127 127),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2330 45),(R Z6736 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3028 107),(R Z7478 u64 64),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z971,(R (R Z4618 u63 63) u127 127),Z971,Z971⟩,⟨Z1850,(R (R (R Z5480 u22 22) u63 63) u127 127),Z1850,Z1850⟩,⟨(R u49 Z2524 49),Z6869,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3310,(R Z7674 u88 88),Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z173,Z3591,(R Z7831 u64 64),Z173⟩,⟨(R Z1276 u26 26),(R Z4864 u8 8),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2061,Z5768,Z2061,Z2061⟩,⟨(R u113 Z2718 113),(R Z7095 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3831,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1442 90),(R (R Z5041 u63 63) u127 127),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2240 107),Z6005,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2872,(R Z7380 u16 16),Z2872,Z2872⟩⟩,⟨⟨Z758,Z4307,Z758,Z758⟩,⟨(R (R Z1650 u16 16) u64 64),Z5355,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6784 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3089,(R Z7534 u94 94),Z3089,Z3089⟩⟩,⟨⟨Z999,Z4684,Z999,Z999⟩,⟨Z1877,(R (R (R Z5508 u22 22) u63 63) u127 127),Z1877,Z1877⟩,⟨(R u113 Z2556 113),(R (R Z6910 u70 70) u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3326,(R Z7726 u64 64),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3415,(R Z7758 u64 64),(R u65 Z30 65)⟩,⟨Z1035,(R (R (R Z4750 u8 8) u63 63) u127 127),Z1035,Z1035⟩,⟨Z1939,(R (R Z5679 u63 63) u127 127),Z1939,Z1939⟩,⟨Z2639,(R (R Z6976 u70 70) u88 88),Z2639,Z2639⟩⟩,⟨⟨Z194,Z3653,Z194,Z194⟩,⟨(R (R u90 (R Z1359 u74 74) 90) u94 94),(R (R (R Z4900 u8 8) u63 63) u127 127),(R (R u90 (R Z1359 u74 74) 90) u94 94),(R (R u90 (R Z1359 u74 74) 90) u94 94)⟩,⟨Z2093,(R (R Z5801 u63 63) u127 127),Z2093,Z2093⟩,⟨Z2774,Z7161,Z2774,Z2774⟩⟩,⟨⟨Z565,Z3881,Z565,Z565⟩,⟨Z1472,(R (R (R Z5221 u22 22) u63 63) u127 127),Z1472,Z1472⟩,⟨(R u107 Z2276 107),(R (R Z6492 u64 64) u88 88),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2949,(R Z7427 u88 88),Z2949,Z2949⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4544,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1756,Z5399,Z1756,Z1756⟩,⟨Z2485,(R Z6823 u88 88),Z2485,Z2485⟩,⟨(R u109 Z3141 109),(R Z7611 u64 64),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3493,(R Z7783 u94 94),(R u65 Z65 65)⟩,⟨Z1093,(R Z4791 u8 8),Z1093,Z1093⟩,⟨Z1975,(R (R Z5716 u63 63) u127 127),Z1975,Z1975⟩,⟨Z2664,(R (R Z7006 u70 70) u94 94),Z2664,Z2664⟩⟩,⟨⟨Z318,Z3756,Z318,Z318⟩,⟨Z1392,Z4950,Z1392,Z1392⟩,⟨Z2174,(R (R Z5837 u63 63) u127 127),Z2174,Z2174⟩,⟨(R Z2810 u23 23),(R (R Z7286 u64 64) u74 74),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z615 u74 74),(R (R (R Z4045 u8 8) u63 63) u127 127),(R Z615 u74 74),(R Z615 u74 74)⟩,⟨(R Z1517 u94 94),(R (R Z5276 u63 63) u127 127),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2315 109),(R Z6708 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2984,(R Z7457 u94 94),Z2984,Z2984⟩⟩,⟨⟨(R u90 Z926 90),(R (R Z4585 u63 63) u127 127),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u107 Z1815 107),(R Z5451 u22 22),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2512 113),(R Z6850 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3208 u94 94),(R (R Z7657 u88 88) u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3550,Z7808,(R u65 Z130 65)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z4839 u8 8),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2044,(R (R Z5751 u63 63) u127 127),Z2044,Z2044⟩,⟨Z2680,(R (R Z7041 u74 74) u88 88),Z2680,Z2680⟩⟩,⟨⟨Z388,Z3811,Z388,Z388⟩,⟨Z1419,Z5015,Z1419,Z1419⟩,⟨(R u43 Z2224 43),(R (R Z5870 u63 63) u127 127),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2847,(R Z7356 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R (R u78 (R (R Z718 u70 70) u74 74) 78) u94 94),Z4222,(R (R u78 (R (R Z718 u70 70) u74 74) 78) u94 94),(R (R u78 (R (R Z718 u70 70) u74 74) 78) u94 94)⟩,⟨(R u87 Z1609 87),(R (R Z5309 u63 63) u127 127),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2335 45),Z6745,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u107 Z3045 107),(R Z7506 u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z982,Z4626,Z982,Z982⟩,⟨Z1858,(R Z5484 u22 22),Z1858,Z1858⟩,⟨(R u49 Z2528 49),(R Z6873 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3314 u127 127),(R Z7678 u88 88),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨Z177,Z3601,(R Z7836 u64 64),Z177⟩,⟨(R u90 Z1283 90),(R Z4868 u8 8),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2077,Z5774,Z2077,Z2077⟩,⟨Z2736,(R Z7113 u88 88),Z2736,Z2736⟩⟩,⟨⟨Z512,Z3847,Z512,Z512⟩,⟨Z1447,(R (R Z5046 u63 63) u127 127),Z1447,Z1447⟩,⟨(R u43 Z2244 43),Z6010,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2880,(R (R Z7391 u16 16) u64 64),Z2880,Z2880⟩⟩,⟨⟨Z776,(R Z4338 u22 22),Z776,Z776⟩,⟨Z1661,Z5363,Z1661,Z1661⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6790,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3096,Z7541,Z3096,Z3096⟩⟩,⟨⟨Z1003,Z4700,Z1003,Z1003⟩,⟨Z1883,Z5656,Z1883,Z1883⟩,⟨(R u49 Z2576 49),(R Z6932 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3351,(R Z7735 u94 94),Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30296 ok30296)
